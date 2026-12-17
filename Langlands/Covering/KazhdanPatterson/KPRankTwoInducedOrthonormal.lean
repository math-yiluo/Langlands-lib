import Langlands.Covering.KazhdanPatterson.KPRankTwoLocalBessel
import Langlands.Global.AdelicInducedPairingCompactChange
import Langlands.Global.AdelicInducedL2Inner

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj Classical InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.Global
  Langlands.Global.AdelicGroupPoints InducedInnerProductIntegrable InducedPairingCompactChange

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  (p : P ⟶ G) (l : M ⟶ P) {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  (μM : Measure (AdelicGroupPoints F M)) {n : ℕ}
  (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (β : (Fin n → ℝ) → ℝ)
  {I : Type*}
local notation "H" => AdelicGroupPoints F G

/-- Orthogonality and unit norms for the induced inner product, linear in its first variable. -/
def InducedOrthonormal (φ : I → H → ℂ) : Prop :=
  ∀ i j, inducedInnerProduct K hK.isCompact p l μM e β (φ i) (φ j) =
    if i = j then 1 else 0

variable [μM.IsHaarMeasure] {φ : I → AdelicGroupPoints F G → ℂ}
local notation "dV" => inducedL2Measure K hK.isCompact l μM e β

omit [LocallyOfFiniteType G.X.hom] in
theorem inducedOrthonormal_of_basis (hβ : Continuous β) (hβ₀ : ∀ y, 0 ≤ β y)
    {J : Type*} {V : Submodule ℂ (Lp ℂ 2 dV)} (b : HilbertBasis J ℂ V)
    (idx : I → J) (hidx : Function.Injective idx)
    (hv : ∀ i, ⇑(b (idx i) : Lp ℂ 2 dV) =ᵐ[dV] inducedRestriction K p l (φ i)) :
    InducedOrthonormal p l hK μM e β φ := by
  intro i j
  rw [← inner_eq_inducedInnerProduct K hK.isCompact p l μM e β hβ hβ₀ _ _ _ _ (hv j) (hv i)]
  change ⟪b (idx j), b (idx i)⟫_ℂ = _
  rw [orthonormal_iff_ite.mp b.orthonormal, hidx.eq_iff, eq_comm (a := j)]

variable [IsAffine U.X.left] [IsAffineHom G.X.hom] [IsClosedImmersion p.hom.hom.left]
  {iU : U ⟶ P} [IsClosedImmersion (iU ≫ p).hom.hom.left] [IsIso (subgroupMultiplication l iU)]
  {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {π₀ : P ⟶ M}
  {N d : ℕ} {rho : MatrixRepresentation G (Fin N)} {hs : SmoothOfRelativeDimension d G.X.hom}
  {hc : AdelicDifferentialCommutator F G hs}
local notation "Sq" => IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p iU l
local notation "Γ" => principalParabolic p

/-- A common change of the height weight realizes the induced Gram matrix on the
principal parabolic quotient, with the weight positive near any prescribed point. -/
theorem InducedOrthonormal.localBessel (ho : InducedOrthonormal p l hK μM e β φ)
    (hl : IsRationalLeviSubgroup l) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (ha : IsSplitComponent a) (hA : IsSplitTorus A.toGrp) (hlπ : l ≫ π₀ = 𝟙 M)
    (hμM : IsIwasawaCompatibleMeasure K hK.isCompact p iU l μM)
    (hβc : Continuous β) (hβs : HasCompactSupport β) (hβ₀ : ∀ y, 0 ≤ β y)
    (hβi : ∫ y, β y = 1) (hφ : ∀ i, Sq (φ i)) :
    LocalBessel (Measure.haar : Measure H) φ := by
  have hpos : ∃ y, 0 < β y := by
    by_contra! he
    have hz : β = fun _ => 0 := funext fun y => le_antisymm (he y) (hβ₀ y)
    simp [hz] at hβi
  obtain ⟨z,hz⟩ := hpos
  have hsub : Γ ≤ parabolicQuotientSubgroup F p iU l := fun _ ht =>
    mem_parabolicQuotientSubgroup_of_rational_range (p := p) iU l hU ht.1 ht.2
  apply localBessel_of_weightedGram Γ (principalParabolic_discrete p) Measure.haar
    (fun i => (hφ i).1.2.1.1) (fun i t ht => (hφ i).1.1 t (hsub ht))
  intro x
  let y := z - hK.heightCoordinates e x
  let b (u : Fin n → ℝ) := β (u + y)
  have hbc : Continuous b := hβc.comp (continuous_id.add_const _)
  have hbs : HasCompactSupport b := hβs.comp_homeomorph (Homeomorph.addRight _)
  refine ⟨fun g => b (hK.heightCoordinates e g), hbc.comp (hK.continuous_heightCoordinates e),
    fun _ => hβ₀ _, ?_, ?_, ?_⟩
  · simpa only [b, y, add_sub_cancel] using hz
  · intro t ht g
    simp only [IsIwasawaCompact.heightCoordinates,
      hK.height_leftInvariant_parabolic iU l hU.1.isUnipotent t (hsub ht)]
  · intro i j
    have hi := integrable_inducedInnerProduct_integrand e hl.isConnectedReductive ha hA hlπ
      μM hbc hbs (hφ i) (hφ j)
    have hq := quotient_weightedProduct p iU l μM hK e b hU hμM hbc
      (hφ i).1.2.1.1 (hφ j).1.2.1.1 (hφ i).1.1 (hφ j).1.1
    refine ⟨hq.1.mpr hi, (hq.2 hi).symm.trans ?_⟩
    exact (inducedInnerProduct_shift p iU l hK.isCompact μM e hl β y (hφ i).1.1 (hφ j).1.1
      (hφ i).2.1 (hφ j).2.1).trans (ho i j)

end Langlands.KazhdanPatterson.RankTwoMoments
