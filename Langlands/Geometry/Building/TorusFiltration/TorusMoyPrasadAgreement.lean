import Langlands.Geometry.Building.TorusFiltration.InducedMoyPrasadIntegerComparison
import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedMoyPrasad
import Langlands.Geometry.Building.TorusFiltration.TorusMoyPrasadAgreementStatement
import Langlands.Geometry.Building.TorusFiltration.MoyPrasadFunctorialityProof

/-! # Agreement of the minimal congruent torus comparisons -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.IntegralModel Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffine T.X.left]

local notation "K" => inertiaFixedField F

private theorem integerComparison_natural (hT : IsTorus T.toGrp)
    (U : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffine U.X.left]
    (hU : IsTorus U.toGrp) (f : T ⟶ U) (h𝔩 : CongruenceModelLieLatticeStatement.{u})
    (hF : CongruenceLieFunctorialityStatement.{u})
    (r s : ℝ≥0) (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ r + ⌊r⌋₊)
    (q : minimalCongruentQuotient F T hT r s) :
    (minimalCongruentMoyPrasad F U hU h𝔩 hF r s hr hrs hs
      (minimalCongruentQuotientMap F hT hU f r s q)).toAdd =
    minimalCongruentLieQuotientMap F hT hU f r s
      (minimalCongruentMoyPrasad F T hT h𝔩 hF r s hr hrs hs q).toAdd := by
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun
    ((minimalCongruentMoyPrasadFunctoriality F T U hT hU f).2 h𝔩 hF r s hr hrs hs) q)

section Weil

variable {I : Type u} [Fintype I]
  (E : I → IntermediateField (inertiaFixedField F) (SeparableClosure F))
  [∀ i, FiniteDimensional (inertiaFixedField F) (E i)]

local notation "B" => (∀ i, E i)
private local instance factorAlgebra : ∀ i, Algebra K (E i) :=
  fun i => (E i).toSubalgebra.algebra
private local instance factorModule : ∀ i, Module K (E i) := fun i =>
  @Algebra.toModule _ _ _ _ (factorAlgebra F E i)
private local instance factorSMul : ∀ i, SMul K (E i) := fun i => (factorAlgebra F E i).toSMul
private local instance coefficientAlgebra : Algebra K B := Pi.algebra _ _
private local instance coefficientModule : Module K B := @Algebra.toModule _ _ _ _
  (coefficientAlgebra F E)
private local instance coefficientSMul : SMul K B := (coefficientAlgebra F E).toSMul
private local instance coefficientFinite : Module.Finite K B := Module.Finite.pi
private local instance coefficientProjective : Module.Projective K B :=
  Module.Projective.of_basis (Module.Basis.ofVectorSpace K B)

local notation "W" => WeilGm.commGroupScheme (CommRingCat.of K) B

private local instance coefficientAffine : IsAffine (W).X.left := by
  change IsAffine (Spec _)
  infer_instance

private local instance coefficientPointsComm : IsMulCommutative (rationalPoints (W).toGrp) :=
  (isCommMonObj_iff_isMulCommutative _).mp (WeilGm.isCommMonObj (CommRingCat.of K) B) _

attribute [local irreducible] minimalCongruentMoyPrasad
  InducedTorusShallow.minimalCongruentMoyPrasadOfWeil

private theorem weilIso_toAdd (hT : IsInducedTorus T) (hW : IsInducedTorus W) (e : T ≅ W)
    (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (q : minimalCongruentQuotient F T hT.isTorus r s) :
    (minimalCongruentMoyPrasadOfWeilIso F T hT E e r s hr hrs hs q).toAdd =
      (minimalCongruentLieQuotientEquiv F hT.isTorus hW.isTorus e r s).symm
        ((InducedTorusShallow.minimalCongruentMoyPrasadOfWeil F E hW r s hr hrs hs
          (minimalCongruentQuotientEquiv F hT.isTorus hW.isTorus e r s q)).toAdd) := rfl

private theorem integerComparison_eq_ofWeilIso (hT : IsInducedTorus T) (e : T ≅ W)
    (h𝔩 : CongruenceModelLieLatticeStatement.{u}) (hF : CongruenceLieFunctorialityStatement.{u})
    (r s : ℝ≥0) (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ r + ⌊r⌋₊) (h₂r : s ≤ 2 * r) :
    minimalCongruentMoyPrasad F T hT.isTorus h𝔩 hF r s hr hrs hs =
      (minimalCongruentMoyPrasadOfWeilIso F T hT E e r s (zero_lt_one.trans_le hr) hrs h₂r).toMonoidHom := by
  let hW : IsInducedTorus W := IsInducedTorus.of_iso (U := T)
    (CommGroupScheme.toGrpIso e.symm) hT
  let pt := minimalCongruentQuotientEquiv F hT.isTorus hW.isTorus e r s
  let lie := minimalCongruentLieQuotientEquiv F hT.isTorus hW.isTorus e r s
  let compare := InducedTorusShallow.minimalCongruentMoyPrasadOfWeil F E hW r s
    (zero_lt_one.trans_le hr) hrs h₂r
  apply MonoidHom.ext
  intro q
  have h₁ := (integerComparison_natural F T hT.isTorus W hW.isTorus e.hom
    h𝔩 hF r s hr hrs hs q).symm
  have hw := InducedTorusShallow.minimalCongruentMoyPrasad_eq_ofWeil F E hW h𝔩 hF r s hr hrs hs h₂r
  have h₂ := congrArg (fun (φ : minimalCongruentQuotient F W hW.isTorus r s →*
      Multiplicative (minimalCongruentLieQuotient F W hW.isTorus r s)) => (φ (pt q)).toAdd) hw
  let X : minimalCongruentLieQuotient F T hT.isTorus r s :=
    (minimalCongruentMoyPrasad F T hT.isTorus h𝔩 hF r s hr hrs hs q).toAdd
  have ht : lie X = (compare (pt q)).toAdd := by
    change minimalCongruentLieQuotientMap F hT.isTorus hW.isTorus e.hom r s X = _
    rw [h₁]
    exact h₂
  have hval : X = lie.symm (compare (pt q)).toAdd :=
    (lie.symm_apply_apply X).symm.trans (congrArg lie.symm ht)
  have heq := weilIso_toAdd F T E hT hW e r s (zero_lt_one.trans_le hr) hrs h₂r q
  have he := hval.trans heq.symm
  exact Multiplicative.toAdd.injective he

end Weil

/-- The two minimal congruent comparisons agree for an induced torus. -/
theorem minimalCongruentMoyPrasad_eq_ofInduced (hT : IsInducedTorus T)
    (h𝔩 : CongruenceModelLieLatticeStatement.{u}) (hF : CongruenceLieFunctorialityStatement.{u})
    (r s : ℝ≥0) (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ r + ⌊r⌋₊) (h₂r : s ≤ 2 * r) :
    minimalCongruentMoyPrasad F T hT.isTorus h𝔩 hF r s hr hrs hs =
      (minimalCongruentMoyPrasadOfInduced F T hT r s
        (zero_lt_one.trans_le hr) hrs h₂r).toMonoidHom := by
  unfold minimalCongruentMoyPrasadOfInduced
  let p := Classical.choice (nonemptyInducedWeilPresentation F T hT)
  exact integerComparison_eq_ofWeilIso F T p.E hT p.iso h𝔩 hF r s hr hrs hs h₂r

attribute [local irreducible] minimalCongruentMoyPrasad
  minimalCongruentMoyPrasadOfInduced minimalCongruentMoyPrasadOfWeaklyInduced

/-- On a weakly induced torus, the integer-depth comparison of KP Proposition
B.10.16 equals the functorial comparison of Proposition B.6.9. -/
theorem minimalCongruentMoyPrasad_eq_ofWeaklyInduced (hT : IsTorus T.toGrp)
    (hWeak : IsWeaklyInducedTorus F T)
    (h𝔩 : CongruenceModelLieLatticeStatement.{u}) (hF : CongruenceLieFunctorialityStatement.{u})
    (r s : ℝ≥0) (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ r + ⌊r⌋₊) (h₂r : s ≤ 2 * r) :
    minimalCongruentMoyPrasad F T hT h𝔩 hF r s hr hrs hs =
      (minimalCongruentMoyPrasadOfWeaklyInduced F T hT r s
        (zero_lt_one.trans_le hr) hrs h₂r hWeak).toMonoidHom := by
  obtain ⟨a⟩ := nonemptyWeaklyInducedFactorization F T hT hWeak
  let U := a.induced
  let hU := a.isInduced.isTorus
  let : IsAffine U.X.left := SplittingAssembly.isAffine_of_isTorus U.toGrp hU
  let fP := minimalCongruentQuotientMap F hT hU a.inclusion r s
  let fL := minimalCongruentLieQuotientMap F hT hU a.inclusion r s
  let hpos : 0 < r := zero_lt_one.trans_le hr
  apply MonoidHom.ext
  intro q
  have hnat : fL (minimalCongruentMoyPrasad F T hT h𝔩 hF r s hr hrs hs q).toAdd =
      (minimalCongruentMoyPrasad F U hU h𝔩 hF r s hr hrs hs (fP q)).toAdd :=
    (integerComparison_natural F T hT U hU a.inclusion h𝔩 hF r s hr hrs hs q).symm
  have hind := minimalCongruentMoyPrasad_eq_ofInduced F U a.isInduced h𝔩 hF r s hr hrs hs h₂r
  have hl := congrArg (fun (φ : minimalCongruentQuotient F U hU r s →*
      Multiplicative (minimalCongruentLieQuotient F U hU r s)) => (φ (fP q)).toAdd) hind
  have hsq : fL (a.moyPrasadAddEquiv F T hT r s hpos hrs h₂r (Additive.ofMul q)) =
      (minimalCongruentMoyPrasadOfInduced F U a.isInduced r s hpos hrs h₂r (fP q)).toAdd :=
    a.moyPrasadAddEquiv_square F T hT r s hpos hrs h₂r (Additive.ofMul q)
  have hchosen := congrArg (fun (φ : minimalCongruentQuotient F T hT r s ≃*
      Multiplicative (minimalCongruentLieQuotient F T hT r s)) => fL (φ q).toAdd)
    (minimalCongruentMoyPrasadOfWeaklyInduced_eq_factorization F T hT r s hpos hrs h₂r hWeak a)
  have h := hnat.trans (hl.trans (hsq.symm.trans hchosen.symm))
  apply Multiplicative.toAdd.injective
  exact a.inclusion_lieQuotient_injective F T hT r s h

/-- The agreement of KP Propositions B.10.16 and B.6.9 on weakly induced tori. -/
theorem minimalCongruentMoyPrasadAgreement : MinimalCongruentMoyPrasadAgreementStatement.{u} := by
  intro F _ _ _ _ T _ hT hWeak h𝔩 hF r s hr hrs hs hs₂
  exact minimalCongruentMoyPrasad_eq_ofWeaklyInduced F T hT hWeak h𝔩 hF r s hr hrs hs hs₂

end Langlands.Geometry.Building
