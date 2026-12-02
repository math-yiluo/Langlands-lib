import Langlands.Geometry.Building.TorusFiltration.InducedMoyPrasadNaturality
import Langlands.Geometry.Building.TorusFiltration.QuotientDegreePower
import Langlands.Geometry.Building.TorusFiltration.TameTransfer
import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedFactorization

/-! # The minimal congruent comparison for weakly induced tori -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.KPTorusTransfer
open scoped CategoryTheory.MonObj NNReal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000
set_option quotPrecheck false

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

variable (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
  [IsAffine T.X.left] (hT : IsTorus T.toGrp)
  (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)

namespace WeaklyInducedFactorization

variable (a : WeaklyInducedFactorization F T)

local instance factorAffine : IsAffine a.induced.X.left :=
  SplittingAssembly.isAffine_of_isTorus a.induced.toGrp a.isInduced.isTorus

local notation "U" => a.induced
local notation "hU" => a.isInduced.isTorus
local notation "PT" => minimalCongruentQuotient F T hT r s
local notation "PU" => minimalCongruentQuotient F U hU r s
local notation "LT" => minimalCongruentLieQuotient F T hT r s

private def degreeUnit : Oˣ :=
  (isUnit_natCast_fixedFieldIntegers_of_coprime F a.degree a.coprime).unit

omit [IsAffine T.X.left] in
private theorem degreeUnit_val :
    (degreeUnit F T a : O) = a.degree :=
  IsUnit.unit_spec _

local notation "iP" => (minimalCongruentQuotientMap F hT hU a.inclusion r s).toAdditive
local notation "jP" => (minimalCongruentQuotientMap F hU hT a.transfer r s).toAdditive
local notation "iL" => minimalCongruentLieQuotientMap F hT hU a.inclusion r s
local notation "jL" => minimalCongruentLieQuotientMap F hU hT a.transfer r s
local notation "comparison" =>
  (minimalCongruentMoyPrasadOfInduced F U a.isInduced r s hr hrs hs).toAdditiveLeft

private theorem point_composite (x : Additive PT) :
    jP (iP x) = a.degree • x := by
  apply Additive.toMul.injective
  change ((minimalCongruentQuotientMap F hU hT a.transfer r s).comp
    (minimalCongruentQuotientMap F hT hU a.inclusion r s)) x.toMul = x.toMul ^ a.degree
  rw [← minimalCongruentQuotientMap_comp, a.composite, minimalCongruentQuotientMap_degree]

private theorem lie_composite (X : LT) :
    jL (iL X) = a.degree • X := by
  change (LinearMap.comp jL iL) X = a.degree • X
  rw [← minimalCongruentLieQuotientMap_comp, a.composite, minimalCongruentLieQuotientMap_degree]

private theorem square_on_induced (q : Additive PU) :
    comparison (iP (jP q)) = iL (jL (comparison q)) := by
  have h := (inducedMoyPrasadNaturality F U a.isInduced r s hr hrs hs).2
    U a.isInduced (a.transfer ≫ a.inclusion) q.toMul
  rw [minimalCongruentQuotientMap_comp F hU hT hU,
    minimalCongruentLieQuotientMap_comp F hU hT hU] at h
  exact congrArg Multiplicative.toAdd h

include hr in
private theorem point_nsmul_injective :
    Function.Injective (fun x : Additive PT => a.degree • x) := by
  intro x y h
  apply Additive.toMul.injective
  exact minimalCongruentQuotient_pow_injective_of_coprime F T hT r s hr a.degree
    a.coprime (congrArg Additive.toMul h)

/-- Compare the quotients by applying the induced isomorphism and transferring
back with the inverse of the degree. -/
def moyPrasadAddEquiv : Additive PT ≃+ LT := by
  let u := degreeUnit F T a
  exact AddEquiv.ofBijective (KPTorusTransfer.transfer iP jL comparison u)
    (transfer_bijective iP jP iL jL comparison u (degreeUnit_val F T a)
      (point_composite F T hT r s a) (lie_composite F T hT r s a)
      (square_on_induced F T hT r s hr hrs hs a)
      (point_nsmul_injective F T hT r s hr a))

private theorem moyPrasadAddEquiv_apply (q : Additive PT) :
    moyPrasadAddEquiv F T hT r s hr hrs hs a q =
      (↑(degreeUnit F T a)⁻¹ : O) • jL (comparison (iP q)) := rfl

/-- Under the inclusion into the induced torus, the comparison is the
induced one on both quotients. -/
theorem moyPrasadAddEquiv_square (x : Additive PT) :
    iL (moyPrasadAddEquiv F T hT r s hr hrs hs a x) = comparison (iP x) :=
  transfer_square iP jP iL jL comparison (degreeUnit F T a) (degreeUnit_val F T a)
    (point_composite F T hT r s a) (square_on_induced F T hT r s hr hrs hs a) x

/-- Inclusion in the induced torus is injective on the Lie quotient since
the composite with transfer acts by a unit. -/
theorem inclusion_lieQuotient_injective : Function.Injective iL :=
  linear_inclusion_injective iL jL (degreeUnit F T a) (degreeUnit_val F T a)
    (lie_composite F T hT r s a)

variable {V : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
  [IsAffine V.X.left] (hV : IsTorus V.toGrp) (b : WeaklyInducedFactorization F V)

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- The transferred comparisons commute with a homomorphism between the
original tori, for any two prime-to-residue-characteristic factorizations. -/
theorem moyPrasadAddEquiv_natural (f : T ⟶ V) (q : Additive PT) :
    moyPrasadAddEquiv F V hV r s hr hrs hs b
        ((minimalCongruentQuotientMap F hT hV f r s).toAdditive q) =
      minimalCongruentLieQuotientMap F hT hV f r s
        (moyPrasadAddEquiv F T hT r s hr hrs hs a q) := by
  let hB := b.isInduced.isTorus
  let eB := (minimalCongruentMoyPrasadOfInduced F b.induced b.isInduced r s hr hrs hs).toAdditiveLeft
  let fP := (minimalCongruentQuotientMap F hT hV f r s).toAdditive
  let fL := minimalCongruentLieQuotientMap F hT hV f r s
  let kP := (minimalCongruentQuotientMap F hV hB b.inclusion r s).toAdditive
  let kL := minimalCongruentLieQuotientMap F hV hB b.inclusion r s
  have he (x : Additive PU) : eB ((kP.comp fP) (jP x)) = (kL.comp fL) (jL (comparison x)) := by
    have hn := (inducedMoyPrasadNaturality F U a.isInduced r s hr hrs hs).2
      b.induced b.isInduced ((a.transfer ≫ f) ≫ b.inclusion) x.toMul
    rw [minimalCongruentQuotientMap_comp F hU hV hB,
      minimalCongruentQuotientMap_comp F hU hT hV,
      minimalCongruentLieQuotientMap_comp F hU hV hB,
      minimalCongruentLieQuotientMap_comp F hU hT hV] at hn
    exact congrArg Multiplicative.toAdd hn
  have hsquare : kL (moyPrasadAddEquiv F V hV r s hr hrs hs b (fP q)) =
      eB (kP (fP q)) := moyPrasadAddEquiv_square F V hV r s hr hrs hs b (fP q)
  have ht : kL (fL (moyPrasadAddEquiv F T hT r s hr hrs hs a q)) = eB (kP (fP q)) := by
    rw [moyPrasadAddEquiv_apply]
    exact KPTorusTransfer.transfer_map iP jP jL comparison (degreeUnit F T a)
      (degreeUnit_val F T a) (point_composite F T hT r s a) (kP.comp fP) (kL.comp fL) eB he q
  have h := hsquare.trans ht.symm
  exact inclusion_lieQuotient_injective F V hV r s b h

/-- The comparison is independent of the two prime-to-residue-characteristic factorizations. -/
theorem moyPrasadAddEquiv_eq (a' : WeaklyInducedFactorization F T) :
    moyPrasadAddEquiv F T hT r s hr hrs hs a = moyPrasadAddEquiv F T hT r s hr hrs hs a' := by
  apply AddEquiv.ext
  intro q
  have h := moyPrasadAddEquiv_natural F T hT r s hr hrs hs a hT a' (𝟙 T) q
  have hp : (minimalCongruentQuotientMap F hT hT (𝟙 T) r s).toAdditive q = q :=
    congrArg Additive.ofMul (DFunLike.congr_fun (minimalCongruentQuotientMap_id F hT r s) q.toMul)
  rw [hp, minimalCongruentLieQuotientMap_id] at h
  exact h.symm

end WeaklyInducedFactorization

/-- The minimal congruent point and Lie quotients of a weakly induced torus
are isomorphic at `0 < r ≤ s ≤ 2r`. -/
def minimalCongruentMoyPrasadOfWeaklyInduced (hWeak : IsWeaklyInducedTorus F T) :
    minimalCongruentQuotient F T hT r s ≃*
      Multiplicative (minimalCongruentLieQuotient F T hT r s) :=
  let a := Classical.choice (nonemptyWeaklyInducedFactorization F T hT hWeak)
  (a.moyPrasadAddEquiv F T hT r s hr hrs hs).toMultiplicativeRight

set_option maxHeartbeats 600000 in
/-- Any prime-to-residue-characteristic factorization gives the same
weakly induced comparison. -/
theorem minimalCongruentMoyPrasadOfWeaklyInduced_eq_factorization (hWeak : IsWeaklyInducedTorus F T)
    (a : WeaklyInducedFactorization F T) :
    minimalCongruentMoyPrasadOfWeaklyInduced F T hT r s hr hrs hs hWeak =
      (a.moyPrasadAddEquiv F T hT r s hr hrs hs).toMultiplicativeRight := by
  let b := Classical.choice (nonemptyWeaklyInducedFactorization F T hT hWeak)
  have h := b.moyPrasadAddEquiv_eq F T hT r s hr hrs hs a
  unfold minimalCongruentMoyPrasadOfWeaklyInduced
  exact congrArg (AddEquiv.toMultiplicativeRight :
    (Additive (minimalCongruentQuotient F T hT r s) ≃+ minimalCongruentLieQuotient F T hT r s) →
      (minimalCongruentQuotient F T hT r s ≃*
        Multiplicative (minimalCongruentLieQuotient F T hT r s))) h

variable {V : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
  [IsAffine V.X.left] (hV : IsTorus V.toGrp)

set_option maxHeartbeats 600000 in
/-- The comparison for weakly induced tori is natural for homomorphisms. -/
theorem minimalCongruentMoyPrasadOfWeaklyInduced_natural
    (hWeak : IsWeaklyInducedTorus F T) (hWeakV : IsWeaklyInducedTorus F V)
    (f : T ⟶ V) (q : minimalCongruentQuotient F T hT r s) :
    minimalCongruentMoyPrasadOfWeaklyInduced F V hV r s hr hrs hs hWeakV
        (minimalCongruentQuotientMap F hT hV f r s q) =
      Multiplicative.ofAdd (minimalCongruentLieQuotientMap F hT hV f r s
        ((minimalCongruentMoyPrasadOfWeaklyInduced F T hT r s hr hrs hs hWeak q).toAdd)) := by
  obtain ⟨a⟩ := nonemptyWeaklyInducedFactorization F T hT hWeak
  obtain ⟨b⟩ := nonemptyWeaklyInducedFactorization F V hV hWeakV
  let fP := minimalCongruentQuotientMap F hT hV f r s
  let fL := minimalCongruentLieQuotientMap F hT hV f r s
  have h : b.moyPrasadAddEquiv F V hV r s hr hrs hs (Additive.ofMul (fP q)) =
      fL (a.moyPrasadAddEquiv F T hT r s hr hrs hs (Additive.ofMul q)) :=
    a.moyPrasadAddEquiv_natural F T hT r s hr hrs hs hV b f (Additive.ofMul q)
  have hx : (minimalCongruentMoyPrasadOfWeaklyInduced F T hT r s hr hrs hs hWeak q).toAdd =
      a.moyPrasadAddEquiv F T hT r s hr hrs hs (Additive.ofMul q) :=
    congrArg (fun (e : minimalCongruentQuotient F T hT r s ≃*
      Multiplicative (minimalCongruentLieQuotient F T hT r s)) => (e q).toAdd)
      (minimalCongruentMoyPrasadOfWeaklyInduced_eq_factorization F T hT r s hr hrs hs hWeak a)
  have hy : (minimalCongruentMoyPrasadOfWeaklyInduced F V hV r s hr hrs hs hWeakV (fP q)).toAdd =
      b.moyPrasadAddEquiv F V hV r s hr hrs hs (Additive.ofMul (fP q)) :=
    congrArg (fun (e : minimalCongruentQuotient F V hV r s ≃*
      Multiplicative (minimalCongruentLieQuotient F V hV r s)) => (e (fP q)).toAdd)
      (minimalCongruentMoyPrasadOfWeaklyInduced_eq_factorization F V hV r s hr hrs hs hWeakV b)
  apply Multiplicative.toAdd.injective
  change (minimalCongruentMoyPrasadOfWeaklyInduced F V hV r s hr hrs hs hWeakV (fP q)).toAdd =
    fL (minimalCongruentMoyPrasadOfWeaklyInduced F T hT r s hr hrs hs hWeak q).toAdd
  exact hy.trans (h.trans (congrArg fL hx.symm))

end Langlands.Geometry.Building
