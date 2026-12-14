import Langlands.Covering.KazhdanPatterson.SphericalCosetOperator
import Langlands.Covering.KazhdanPatterson.KPSphericalPositiveTransfer
import Langlands.Covering.KazhdanPatterson.KPTemperedScalarExtension
import Langlands.Covering.KazhdanPatterson.KPIntegralIwasawa
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Character.CornerTrace
import Langlands.TraceFormula.RestrictedTensor.LocalOperator

/-! # The unramified character of the tame KP spherical corner -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (hζ : (primitiveRoots n F).Nonempty) (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hσ : ∀ a b : Fin (m + 1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  {V : Type*} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ σ.Extension V)

omit [NeZero n] in
include hD in
theorem isCompact_kpLiftOpenSubgroup : letI := D.topology
    IsCompact (kpLiftOpenSubgroup σ D : Set σ.Extension) := by
  let := D.topology
  have hb : IsCompact (D.base.toSubgroup : Set (GeneralLinear (m+1) F)) := by
    rw [hD.1]
    exact GeneralLinearGroup.isCompact_integralSubgroup _ _
      (IsNonarchimedeanLocalField.isCompact_closedBall F 1)
  have : CompactSpace D.base := isCompact_iff_compactSpace.mp hb
  exact isCompact_range D.isOpenEmbedding_lift.continuous

include hD hζ hn1 hA hH hσ in
/-- The nonzero space of integral fixed vectors of a genuine irreducible
admissible representation of the normalized tame cover is a line. -/
theorem kpTameSphericalFixedLine :
    letI := D.topology
    IsAdmissible τ → τ.IsIrreducible →
    (∀ a v, τ (inl σ a) v = (ε.val a : ℂ) • v) →
    fixedVectors τ D.lift.range ≠ ⊥ → Module.finrank ℂ (fixedVectors τ D.lift.range) = 1 := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (m+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  intro ha hi hg hne
  obtain ⟨χt, _, hχ⟩ := (admissibleSchur_centralCharacter τ ha hi).exists
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hε (a) : χt ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a := by
    apply Units.ext
    apply smul_left_injective ℂ hv0
    exact (hχ _ v).symm.trans (hg a v)
  have hu (z : Subgroup.center σ.Extension) (hz : z.val ∈ D.lift.range) : χt z = 1 := by
    apply Units.ext
    apply smul_left_injective ℂ hv0
    exact (hχ z v).symm.trans ((show τ z.val v = v from hv ⟨_, hz⟩).trans (one_smul ℂ v).symm)
  have ht := kpSphericalPositiveTransfer hD hζ hn1 hA H c hH hσ ε χt
    (kpScalarPowerCharacter σ hA hσ χt) hε hu (fun _ => rfl)
  have := TraceFormula.RestrictedTensor.nonarchimedeanGroup_of_locallyProfinite (Gv := σ.Extension)
  exact finrank_fixedVectors_of_sphericalConvolution_comm_of_admissible
    (ζ := (Subgroup.center σ.Extension).subtype)
    (fun z g => (Subgroup.mem_center_iff.mp z.property g).symm) τ hχ Measure.haar
    (kpLiftOpenSubgroup σ D) (isCompact_kpLiftOpenSubgroup hD) hi ha ht.2.2.2.1 hne

section Character

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  (ρ : Representation ℂ G V) (ha : IsAdmissible ρ)
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  (hd : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1)

local notation "C" => Hecke.HeckeAlgebra.Corner μ K hK
local notation "M" => fixedVectors ρ K.toSubgroup
local notation "Y" => Hecke.cornerAction μ ρ (And.left ha) K hK
local notation "d" => fun f : C => Character.distribution μ ρ ha (Character.cornerTestFunction μ K hK f)

include hd in
/-- On a fixed line the scalar for each compactly supported corner test is its
value under the distribution character. -/
theorem cornerAction_eq_distribution_smul (f : C) (x : M) :
    Y f x = (d) f • x := by
  have h (g : C) : ∃ c : ℂ, Y g = c • LinearMap.id :=
    (LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd (Y g)).exists
  choose χ hχ using h
  have hs (g : C) (y : M) : Y g y = χ g • y := by rw [hχ]; rfl
  exact (hs f x).trans (congrArg (· • x)
    (Character.distribution_cornerTestFunction_of_finrank_eq_one μ ρ ha K hK hd χ hs f).symm)

/-- The character of the ordinary compact-open corner obtained from the
distribution character when the fixed space is a line. -/
def kpSphericalCornerCharacter : C →ₐ[ℂ] ℂ := by
  have : Nontrivial M := Module.nontrivial_of_finrank_eq_succ hd
  let x := (exists_ne (0 : M)).choose
  have hx : x ≠ 0 := (exists_ne (0 : M)).choose_spec
  have hs := cornerAction_eq_distribution_smul μ ρ ha K hK hd
  dsimp only at hs
  refine { toFun := d
           map_one' := ?_
           map_zero' := ?_
           map_mul' := ?_
           map_add' := ?_
           commutes' := ?_ }
  · apply smul_left_injective ℂ hx
    dsimp only
    rw [← hs, map_one, Module.End.one_apply, one_smul]
  · intro f g
    apply smul_left_injective ℂ hx
    dsimp only
    rw [← hs, map_mul, Module.End.mul_apply, hs, hs, mul_smul]
  · apply smul_left_injective ℂ hx
    dsimp only
    rw [← hs, map_zero, LinearMap.zero_apply, zero_smul]
  · intro f g
    apply smul_left_injective ℂ hx
    dsimp only
    rw [← hs, map_add, LinearMap.add_apply, hs, hs, add_smul]
  · intro a
    apply smul_left_injective ℂ hx
    dsimp only
    rw [← hs, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply]
    rfl

theorem kpSphericalCornerCharacter_apply (f : C) :
    kpSphericalCornerCharacter μ ρ ha K hK hd f =
      Character.distribution μ ρ ha (Character.cornerTestFunction μ K hK f) := rfl

end Character

end Langlands.KazhdanPatterson
