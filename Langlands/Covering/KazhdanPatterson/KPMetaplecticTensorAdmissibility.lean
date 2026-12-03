import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Group.LeftQuotientInversion
import Langlands.Representation.Aubert.General.RationalInductionDualityReduction
import Langlands.Representation.Compact.AdmissibleFiniteMultiplicityProof
import Langlands.Representation.Induction.OpenAdjunction
import Langlands.Representation.Parabolic.LeviInflationAdmissibilityProof
import Langlands.Representation.Smooth.Admissibility.CoefficientQuotient
import Langlands.Representation.Tensor.FiniteProperties

/-! # Admissibility of metaplectic tensor products -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe uF uA v

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)

local notation "σᵢ" => twistedBlockCocycle B κ H c

/-- The determinant-power preimage in a block is open. -/
def blockPowerOpenSubgroup (i : Fin B.length) :
    letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
    OpenSubgroup (σᵢ i).Extension :=
  letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
  (determinantPowerOpenSubgroup e he (B.size i)).comap (projection (σᵢ i))
    (Dᵢ i).continuous_projection

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The restricted block tensor of admissible factors is admissible on the covered
Levi's determinant-power subgroup. -/
theorem coveredLeviBlockPowerTensor_isAdmissible
    (π : ∀ i : Fin B.length,
      letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max uF uA, v} (inl (σᵢ i)) ε) :
    letI : TopologicalSpace σ.Extension := D.topology
    (∀ i : Fin B.length, letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
      (π i).obj.IsAdmissible) →
      (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj.IsAdmissible := by
  let _ : TopologicalSpace σ.Extension := D.topology
  intro hπ
  let _ : ∀ i : Fin B.length, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  let V := fun i => (blockPowerRestriction B e ε κ H c Dᵢ i).obj (π i)
  have hV (i : Fin B.length) : (V i).obj.IsAdmissible := by
    let _ : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
    exact Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup (π i).obj (hπ i)
      (blockPowerOpenSubgroup B e he κ H c Dᵢ i)
  let p := localAmbientPowerPresentation B e κ H c σ m hexp hB
  let j := coveredLeviPowerEquivContinuous B e σ D
  let q := j.toMonoidHom.comp p.projection
  have hp := localAmbientPowerPresentation_isOpenQuotientMap B e κ H c σ m hexp he D Dᵢ hB
  let T := coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π
  apply (isAdmissible_comp_iff_of_open_surjective T.obj.representation q
    (j.continuous.comp hp.continuous) (j.isOpenMap.comp hp.isOpenMap)
    (j.surjective.comp p.surjective)).mp
  have hq : T.obj.representation.comp q =
      FiniteTensor.external (fun i => (V i).obj.representation) :=
    MonoidHom.ext (coveredLeviPowerTensor_projection B e σ he D ε κ H c m hexp Dᵢ hB V)
  rw [hq]
  exact FiniteTensor.isAdmissible_external _ hV

private theorem isAdmissible_of_isIrreducible_of_nonzero_restriction_map
    {G V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (N : OpenSubgroup G) [N.toSubgroup.FiniteIndex] (hG : CompactOpenCofinal G)
    (ρ : Representation ℂ N V) (τ : Representation ℂ G W)
    (hρ : IsAdmissible ρ) (hτ : τ.IsIrreducible)
    (f : ρ.IntertwiningMap (τ.comp N.toSubgroup.subtype)) (x : V) (hf : f x ≠ 0) :
    IsAdmissible τ := by
  have : CompactSpace (G ⧸ N.toSubgroup) := Finite.compactSpace
  have : CompactSpace (Induction.LeftQuotient N.toSubgroup) :=
    (Induction.compactSpace_leftQuotient_iff _).mpr inferInstance
  let I := Induction.compactInclusion N.toSubgroup ρ
  have ha := Induction.smoothInduced_isAdmissible_of_compactSpace N.toSubgroup ρ hρ
  have hI : IsAdmissible (Induction.compactInduced N.toSubgroup ρ) := by
    refine ⟨Induction.compactInduced_smooth _ _, fun K => ?_⟩
    let _ := ha.2 K
    let j := fixedVectorsMap I K.toSubgroup
    exact Module.Finite.of_injective j (fun y z h => Subtype.ext (Subtype.ext
      (congrArg (fun w => w.val) h)))
  let g := Induction.cosetSum N.toSubgroup N.isOpen τ ρ f
  have hg (y : V) := Induction.cosetSum_comp_unitMap N.toSubgroup N.isOpen τ ρ hρ.1 f y
  let _ := hτ
  have hgs : Function.Surjective g :=
    (Representation.IsIrreducible.surjective_or_eq_zero g).resolve_right (by
      intro h
      have hx := hg x
      change g _ = f x at hx
      rw [h] at hx
      exact hf hx.symm)
  exact isAdmissible_of_surjective_coefficients hG g hgs hI

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A metaplectic tensor witness for admissible blocks is admissible. It is an irreducible
quotient of compact induction from the open subgroup of finite index. -/
theorem IsGenuineMetaplecticTensorProduct.isAdmissible
    (π : ∀ i : Fin B.length,
      letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max uF uA, v} (inl (σᵢ i)) ε)
    {ω : Subgroup.center σ.Extension →* ℂˣ}
    {τ : letI : TopologicalSpace σ.Extension := D.topology
      GenuineSmoothRep.{uA, max uF uA, v} (leviPreimageCoefficientInclusion B σ) ε} :
    letI : TopologicalSpace σ.Extension := D.topology
    (∀ i : Fin B.length, letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
      (π i).obj.IsAdmissible) →
    IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π ω τ →
      τ.obj.IsAdmissible := by
  let _ : TopologicalSpace σ.Extension := D.topology
  intro hπ hτ
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let _ : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let _ : T2Space F := LocalFieldTopology.t2Space F
  let N := coveredLeviPowerOpenSubgroup B e σ he D
  have : N.toSubgroup.FiniteIndex := coveredLeviPowerSubgroup_finiteIndex B e σ he
  have hG : CompactOpenCofinal (leviPreimage B σ) :=
    Aubert.General.compactOpenCofinal_of_isClosed
      ((B.isClosed_leviSubgroup F).preimage D.continuous_projection)
  obtain ⟨hirr, _, f, x, hx⟩ := hτ
  exact isAdmissible_of_isIrreducible_of_nonzero_restriction_map N hG
    (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj.representation
    τ.obj.representation
    (coveredLeviBlockPowerTensor_isAdmissible B e σ he D ε κ H c m hexp Dᵢ hB π hπ)
    hirr (SmoothRep.hom f) x hx

end Langlands.KazhdanPatterson
