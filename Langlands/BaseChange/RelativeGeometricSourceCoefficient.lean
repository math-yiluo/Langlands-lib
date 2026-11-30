import Langlands.BaseChange.RelativeGeometricPieceOperator
import Langlands.BaseChange.RelativeInductionStageTrace
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.Parabolic.RefinedFiniteLengthFunctorProof
import Langlands.Representation.Parabolic.UpperRefinedJacquetAdmissibilityProof

/-! # Source coordinates for a relative geometric piece -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric CuspidalSupport
open NestedInductionProof (leviCast leviEmbedding_cast)
open scoped MonoidAlgebra

universe u v z

section Geometry

variable {E : Type v} [Field E] {n : ℕ} (B : BlockShape n)
  (Q S : BlockRefinement B) (L : BlockRefinement (B.flatten Q))
  (R : BlockRefinement (B.flatten S)) (w : Equiv.Perm (Fin n))
  (hL : sourceLevi E (B.flatten Q) (B.flatten S) w = refinedLevi E (B.flatten Q) L)
  (hR : sourceLevi E (B.flatten S) (B.flatten Q) w⁻¹ = refinedLevi E (B.flatten S) R)

local notation "H" => B.flatten Q
local notation "K" => B.flatten S
set_option quotPrecheck false in
local notation "M" => (B.flatten Q).flatten L
set_option quotPrecheck false in
local notation "N" => (B.flatten S).flatten R
local notation "M'" => B.flatten (B.composeRefinement Q L)
local notation "N'" => B.flatten (B.composeRefinement S R)
local notation "eM" => leviCast E (B.flatten_composeRefinement Q L)
local notation "eN" => leviCast E (B.flatten_composeRefinement S R)

include hL hR in
/-- The source and target refinements composed inside the ambient Levi have
conjugate Levi factors. -/
theorem conjugatesLevi_geometricComposed : ConjugatesLevi (F := E) M' N' w := by
  rw [← B.flatten_composeRefinement Q L, ← B.flatten_composeRefinement S R]
  exact conjugatesLevi_flattened_intersections E H K w L R hL hR

/-- Inverse Weyl transport of the composed target Levi reads as inverse
intersection conjugation in the nested source coordinates. -/
theorem geometricComposed_conjugation_symm (x : (N).Levi E) :
    (eM).symm ((leviConjugation M' N' w
      (conjugatesLevi_geometricComposed B Q S L R w hL hR)).symm (eN x)) =
      (flattenedIntersectionConjugation E H K w L R hL hR).symm x := by
  have hW := conjugatesLevi_flattened_intersections E H K w L R hL hR
  rw [flattenedIntersectionConjugation_eq_leviConjugation E H K w L R hL hR hW]
  apply (eM).injective
  rw [MulEquiv.apply_symm_apply]
  apply (M').leviEmbedding_injective E
  rw [leviConjugation_symm_embedding, leviEmbedding_cast, leviEmbedding_cast,
    leviConjugation_symm_embedding]

private def leviCastContinuous [TopologicalSpace E] {X Y : BlockShape n} (h : X = Y) :
    X.Levi E ≃ₜ* Y.Levi E := by
  subst Y
  exact ContinuousMulEquiv.refl _

private theorem leviCastContinuous_toMulEquiv [TopologicalSpace E]
    {X Y : BlockShape n} (h : X = Y) :
    (leviCastContinuous (E := E) h).toMulEquiv = leviCast E h := by
  subst Y
  rfl

end Geometry

section Coefficient

variable {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} (T : D.TopologicalData)
  {n : ℕ} (B : BlockShape n) (Q : BlockRefinement B) (L : BlockRefinement (B.flatten Q))
  {V : Type z} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ ((B.flatten Q).Levi D.Carrier) V)

local notation "E" => D.Carrier
local notation "H" => B.flatten Q
set_option quotPrecheck false in
local notation "M" => (B.flatten Q).flatten L
local notation "M'" => B.flatten (B.composeRefinement Q L)
local notation "eM" => leviCast E (B.flatten_composeRefinement Q L)

/-- The normalized source Jacquet quotient in the composed Levi coordinates. -/
def geometricSourceCoefficient :
    Representation ℂ ((M').Levi E) (RefinedJacquetModule H L ρ) :=
  ((T.normalizedRefinedJacquet H L ρ).comp (flattenedLeviEquiv E H L).toMonoidHom).comp
    (eM).symm.toMonoidHom

variable {F : Type u} [Field F] [TopologicalSpace F] [Algebra F D.Carrier]

/-- The intertwiner on the normalized source quotient acts by the descended
coefficient map in the composed Levi coordinates. -/
def geometricSourceSigmaEquiv :
    letI := T.topology
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
      (_a : ρ.Equiv (ρ.comp (leviAut σ H).toMonoidHom)),
      (geometricSourceCoefficient T B Q L ρ).Equiv
        ((geometricSourceCoefficient T B Q L ρ).comp (leviAut σ M').toMonoidHom) := by
  letI := T.topology
  intro _ σ a
  exact compLeviSigmaEquiv σ (eM).symm.toMonoidHom
    (leviCast_symm_leviAut σ (B.flatten_composeRefinement Q L))
    (flattenedJacquetSigmaEquiv T H L ρ σ a)

/-- The coordinate change retains the intertwiner on quotient classes. -/
theorem geometricSourceSigmaEquiv_apply :
    letI := T.topology
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (a : ρ.Equiv (ρ.comp (leviAut σ H).toMonoidHom))
      (x : RefinedJacquetModule H L ρ),
      geometricSourceSigmaEquiv T B Q L ρ σ a x =
        refinedJacquetEntrywiseMap σ H L a.toIntertwiningMap x := by
  let := T.topology
  intro _ σ a x
  exact flattenedJacquetSigmaEquiv_apply T H L ρ σ a x

/-- The normalized source Jacquet coefficient is admissible and of finite
length when the original coefficient is. -/
theorem geometricSourceCoefficient_admissible_finiteLength :
    letI := T.topology
    IsAdmissible ρ → IsFiniteLength ℂ[(H).Levi E] ρ.asModule →
      IsAdmissible (geometricSourceCoefficient T B Q L ρ) ∧
        IsFiniteLength ℂ[(M').Levi E] (geometricSourceCoefficient T B Q L ρ).asModule := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro hρ hfin
  let c : (M').Levi E ≃ₜ* (M).Levi E :=
    (leviCastContinuous (B.flatten_composeRefinement Q L)).symm
  let e := c.trans (flattenedLeviEquivContinuous E H L)
  let J := T.normalizedRefinedJacquet H L ρ
  have hJ := Parabolic.isAdmissible_normalizedRefinedJacquet D T H L V ρ hρ
  have hJfin : IsFiniteLength ℂ[refinedLevi E H L] J.asModule :=
    (Parabolic.normalizedRefinedFiniteLengthExactness.{v, z} D T).2.1 n H L
      (SmoothRep.of ρ hρ.1) hfin
  have hc : c.toMulEquiv = (eM).symm :=
    congrArg MulEquiv.symm (leviCastContinuous_toMulEquiv (B.flatten_composeRefinement Q L))
  have he : J.comp e.toMonoidHom = geometricSourceCoefficient T B Q L ρ := by
    apply MonoidHom.ext
    intro m
    apply LinearMap.ext
    intro x
    change J (flattenedLeviEquiv E H L (c.toMulEquiv m)) x =
      J (flattenedLeviEquiv E H L ((eM).symm m)) x
    rw [hc]
  rw [← he]
  exact ⟨isAdmissible_comp_continuousMulEquiv J e hJ,
    (FiniteLengthAssembly.finiteLength_comp_surjective_iff J _ e.surjective).mp hJfin⟩

variable (S : BlockRefinement B) (R : BlockRefinement (B.flatten S)) (w : Equiv.Perm (Fin n))

local notation "K" => B.flatten S
local notation "N'" => B.flatten (B.composeRefinement S R)
local notation "eN" => leviCast E (B.flatten_composeRefinement S R)

/-- The geometric target coefficient, read on the composed refinement, is
inverse Weyl transport of the normalized geometric source coefficient. -/
theorem geometricComposedCoefficient_eq
    (hL : sourceLevi E H K w = refinedLevi E H L)
    (hR : sourceLevi E K H w⁻¹ = refinedLevi E K R) :
    ((refinedIntersectionTransport E H K w L R hL hR (T.normalizedRefinedJacquet H L ρ)).comp
      (flattenedLeviEquiv E K R).toMonoidHom).comp (eN).symm.toMonoidHom =
    (geometricSourceCoefficient T B Q L ρ).comp
      (leviConjugation M' N' w (conjugatesLevi_geometricComposed B Q S L R w hL hR)).symm.toMonoidHom := by
  apply MonoidHom.ext
  intro m
  let y := (eN).symm m
  have hy : (eN) y = m := (eN).apply_symm_apply m
  have h := geometricComposed_conjugation_symm B Q S L R w hL hR y
  let J := T.normalizedRefinedJacquet H L ρ
  change J (MulEquiv.subgroupCongr hL ((intersectionLeviConjugation E H K w).symm
      (MulEquiv.subgroupCongr hR.symm (flattenedLeviEquiv E K R y)))) =
    J (flattenedLeviEquiv E H L ((eM).symm ((leviConjugation M' N' w
      (conjugatesLevi_geometricComposed B Q S L R w hL hR)).symm m)))
  rw [← hy, h]
  apply congrArg (fun t => J t)
  exact ((flattenedLeviEquiv E H L).apply_symm_apply _).symm

end Coefficient

end Langlands.BaseChange.TwistedLeviPaleyWiener
