import Langlands.Covering.KazhdanPatterson.KPTemperedDiscreteFactors

/-! # Scalar characters in the tempered product argument -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape scalar)
open NormalizedTwoCocycle.Extension (projection inl projection_inl)
open MeasureTheory Classification JacquetLanglands

attribute [local instance] trivialCoefficientAction

open scoped NNReal

theorem kp_scalarCharacter_realTwist {G C V : Type} [Group G] [Group C]
    [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
    {z : C →* G} {ω : C →* ℂˣ} (h : HasScalarCharacter π z ω)
    (ν : G →* ℝ≥0ˣ) (s : ℝ) :
    HasScalarCharacter (realPowerTwist ν s π) z ((realPowerCharacter ν s).comp z * ω) := by
  intro a v
  change (realPowerCharacter ν s (z a) : ℂ) • π (z a) v = _
  rw [h a v, smul_smul]
  rfl

theorem kp_scalarCharacter_unique {G C V : Type} [Group G] [Group C]
    [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
    {z : C →* G} {ω ω' : C →* ℂˣ} (hi : π.IsIrreducible)
    (h : HasScalarCharacter π z ω) (h' : HasScalarCharacter π z ω') : ω = ω' := by
  let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) π.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact MonoidHom.ext fun a => Units.ext (smul_left_injective ℂ hv ((h a v).symm.trans (h' a v)))

theorem kp_scalarCharacter_untwist {G C V : Type} [Group G] [Group C]
    [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
    {z : C →* G} {ω : C →* ℂˣ} (ν : G →* ℝ≥0ˣ) (s : ℝ)
    (h : HasScalarCharacter π z ((realPowerCharacter ν (-s)).comp z * ω)) :
    HasScalarCharacter (realPowerTwist ν s π) z ω := by
  have he := kp_scalarCharacter_realTwist h ν s
  have heq : (realPowerCharacter ν s).comp z * ((realPowerCharacter ν (-s)).comp z * ω) = ω := by
    apply MonoidHom.ext
    intro a
    simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, realPowerCharacter_neg,
      MonoidHom.inv_apply, mul_inv_cancel_left]
  rwa [heq] at he

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n r : ℕ} [NeZero n]

omit [NeZero n] in
theorem kp_twisted_scalar_roots (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    {ω : Fˣ →* ℂˣ} (hm : ∀ a : rootsOfUnity n F, ω a = 1) (s : ℝ) (a : rootsOfUnity n F) :
    ((realPowerCharacter (determinantNorm F r) (n * s)).comp scalar * ω) a = 1 := by
  rw [MonoidHom.mul_apply, hm, mul_one, MonoidHom.comp_apply,
    ← kp_realPowerCharacter_scalarPowerLift G s]
  have he : scalarPowerLift G n a = 1 := by
    unfold scalarPowerLift
    rw [show (a : Fˣ) ^ n = 1 from a.property, map_one]
    rfl
  rw [he, map_one]

variable {K : ∀ i, CentralTwoCocycle (GeneralLinear i F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "Gₕ" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))

theorem kp_tempered_block_scalars (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (B : BlockShape r)
    (P : ∀ i, KPGenuineSmoothRep.{0,0} (Gₕ (B.size i)) (D (B.size i)).topology ε)
    (hi : ∀ i, letI := (D (B.size i)).topology; (P i).obj.IsIrreducible)
    (ω : Fin B.length → Fˣ →* ℂˣ)
    (ha : ∀ i, letI := (D (B.size i)).topology
      ∀ a : Fˣ, ∀ v : (P i).obj, (P i).obj.representation
        (scalarPowerLift (Gₕ (B.size i)) n a) v = (ω i a : ℂ) • v) (a : Fˣ) :
    ((∏ i, ω i) a : ℂ) = ∏ i, kpBlockScalar B P a i := by
  rw [MonoidHom.finsetProd_apply]
  change Units.coeHom ℂ _ = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  let := (D (B.size i)).topology
  have := hi i
  let : Nontrivial (P i).obj := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (Gₕ (B.size i)).Extension) (P i).obj.representation.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : (P i).obj)
  exact smul_left_injective ℂ hv ((ha i a v).symm.trans (kpBlockScalar_acts (hA := hA) B P hi a i v))

end Langlands.KazhdanPatterson
