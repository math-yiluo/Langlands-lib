import Langlands.Endoscopy.Weighted.DiagonalBranchClass
import Langlands.Endoscopy.Weighted.OrdinaryKernelProof

/-! # Original coroot support and the character of a refined twist -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.AlgebraicGeometry GroupScheme Nonstandard Langlands.Ngo.Nonstandard
open CentralProjection ToralMonodromy Multiplicative
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 16000

variable {D : BasedDatum}

namespace RootInduction.DiagonalModel.FiniteLift
universe u v
variable {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)

local notation "δ" => U.lift.descent.datumAction
open GeometricLie

section Local
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {Δ : Type*} [Group Δ] [Finite Δ]
    {π' : UnramifiedQuotient K Δ} {r : Δ →* D.datum.Aut}
    {C : LocalLevi π' r M} {H : LocalLieFamily C e}
    {b : RegularParameter π' r M} {X : ToralPoint D (SeparableClosure K)}
    (A : H.OrdinaryChart b X)

/-- The transported class has a lift in the integral span of the original Levi coroots. -/
theorem localClass_lift (h : A.ActsThrough (δ)) (hM : IsQuasiSplit C.M)
    (c : (H.family.data b).C) :
    ∃ y ∈ Submodule.span ℤ (D.datum.coroot '' M), project (δ) y = (U.localClass A h c).val := by
  have hi := isOrdinaryIndex (K := SeparableClosure K) (D := D) ordinaryKernel C.M hM
    (H.y b) A.T A.hm.1 A.j A.hj A.hm A.datum A.geometric A.d A.hd (H.orbit b).A M
    A.cocharacters A.coroots
  obtain ⟨y, hy, he⟩ := hi.exists_lift c
  exact ⟨y, hy, (A.fineClass_of_lift (δ) h U.globalDegree_kernel c y he).symm⟩

theorem localClass_mem (h : A.ActsThrough (δ)) (hM : IsQuasiSplit C.M)
    (c : (H.family.data b).C) : U.localClass A h c ∈ U.fineRelations M := by
  obtain ⟨y, hy, he⟩ := U.localClass_lift A h hM c
  change (U.localClass A h c).val ∈ corootRelations (δ) M
  rw [← he]
  have hmap : (Submodule.span ℤ (D.datum.coroot '' M)).map (project (δ)) =
      corootRelations (δ) M := by
    rw [Submodule.map_span, Set.image_image]
    rfl
  exact hmap ▸ (Submodule.mem_map.mpr ⟨y, hy, rfl⟩ : project (δ) y ∈
    (Submodule.span ℤ (D.datum.coroot '' M)).map (project (δ)))

end Local

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {G : LeviSpaces ι V} {C : R.Cuts ι} (H : C.Centers G) (L : ι)
    (A : (H.coset.lifts L).Refinement) (s : A.Fine)

/-- The inverse character of the inducing point times the inverse twist. -/
def refinedCharacter : AddChar (LinearMap.ker U.globalDegree) ℂ :=
  asAddChar (U.fineCenter (inverseCenter R) * (U.twistCharacter H L A s)⁻¹)

theorem refinedCharacter_zeroProject (hA : A.U ≤ U.neutral) (t : DualTorus D)
    (ht : QuotientGroup.mk t = s.2.val.val) (y : LinearMap.ker (leviDegree σ M)) :
    U.refinedCharacter H L A s (U.zeroProject y) = (t⁻¹ (ofAdd y.val) : ℂ) := by
  change ((U.fineCenter (inverseCenter R) * (U.twistCharacter H L A s)⁻¹)
    (ofAdd (U.zeroProject y)) : ℂ) = _
  rw [MonoidHom.mul_apply, MonoidHom.inv_apply, U.fineCenter_zeroProject,
    MonoidHom.inv_apply, ← U.twistCharacter_apply H L A hA s t ht y]
  simp [inverseCenter, mul_comm]

theorem twistCharacter_trivial {z : LinearMap.ker U.globalDegree} (hz : z ∈ U.fineRelations M) :
    U.twistCharacter H L A s (ofAdd z) = 1 :=
  (U.mem_originalFine_range _).mp
    (U.twistEquiv H L ((U.traceCenters H L).twist A s)).property z hz

theorem refinedCharacter_eq {z : LinearMap.ker U.globalDegree} (hz : z ∈ U.fineRelations M) :
    U.refinedCharacter H L A s z = U.classCharacter z := by
  change ((U.fineCenter (inverseCenter R) * (U.twistCharacter H L A s)⁻¹) (ofAdd z) : ℂ) = _
  rw [MonoidHom.mul_apply, MonoidHom.inv_apply, U.twistCharacter_trivial H L A s hz,
    inv_one, mul_one]
  rfl

end RootInduction.DiagonalModel.FiniteLift
end Langlands.Endoscopy.Weighted
