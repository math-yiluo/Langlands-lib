import Langlands.Geometry.Building.TorusFiltration.InducedMoyPrasad
import Langlands.Geometry.Building.TorusFiltration.QuotientFunctoriality
import Langlands.GroupScheme.Torus.AffineWeilInducedTransitivity

/-! # The minimal congruent Moy–Prasad isomorphism for induced tori -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000
set_option quotPrecheck false

namespace Langlands.Geometry.Building

section Coefficients

variable {k A : Type u} [Field k] [Field A] [Algebra k A]
  {I : Type u} (E : I → IntermediateField k A)

private local instance factorAlgebra : ∀ i, Algebra k (E i) :=
  fun i => (E i).toSubalgebra.algebra
private local instance factorModule : ∀ i, Module k (E i) :=
  fun i => @Algebra.toModule _ _ _ _ (factorAlgebra E i)
private local instance factorSMul : ∀ i, SMul k (E i) :=
  fun i => (factorAlgebra E i).toSMul
private local instance coefficientAlgebra : Algebra k (∀ i, E i) := Pi.algebra _ _
private local instance coefficientModule : Module k (∀ i, E i) :=
  @Algebra.toModule _ _ _ _ (coefficientAlgebra E)
private local instance coefficientSMul : SMul k (∀ i, E i) :=
  (coefficientAlgebra E).toSMul
private local instance coefficientFinite [Fintype I] [∀ i, FiniteDimensional k (E i)] :
    Module.Finite k (∀ i, E i) :=
  Module.Finite.pi
private local instance coefficientProjective : Module.Projective k (∀ i, E i) :=
  Module.Projective.of_basis (Module.Basis.ofVectorSpace k _)

end Coefficients

attribute [local instance] factorAlgebra factorModule factorSMul coefficientAlgebra
  coefficientModule coefficientSMul coefficientFinite coefficientProjective

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "Ω" => SeparableClosure F

/-- A presentation of a torus by multiplicative Weil restriction from a finite product of
finite separable subextensions of `Ω/K`. The index type may be empty. -/
structure InducedWeilPresentation (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) where
  I : Type u
  [fintype : Fintype I]
  E : I → IntermediateField K Ω
  [finiteDimensional : ∀ i, FiniteDimensional K (E i)]
  iso : T ≅ WeilGm.commGroupScheme (CommRingCat.of K) (∀ i, E i)

attribute [instance] InducedWeilPresentation.fintype InducedWeilPresentation.finiteDimensional

variable (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))

/-- An induced torus admits an embedded Weil presentation. Apply the induced Weil decomposition
in a finite Galois splitting field and include its coefficient fields in `Ω`. -/
theorem nonemptyInducedWeilPresentation (hT : IsInducedTorus T) :
    Nonempty (InducedWeilPresentation F T) := by
  classical
  let S := localTorusSplittingData F T hT.isTorus
  obtain ⟨n, E, ⟨e⟩⟩ := inducedTorusWeilDecomposition K S.L T S.splits hT
  let I := ULift.{u} (Fin n)
  let q : I ≃ Fin n := Equiv.ulift
  let toClosure : S.L →ₐ[K] Ω := IsScalarTower.toAlgHom K S.L Ω
  let reindexed (i : I) := E (q i)
  let fields (i : I) := (reindexed i).map toClosure
  let : ∀ i, Algebra K (E i) := fun i => (E i).toSubalgebra.algebra
  let : ∀ i, Module K (E i) := fun i =>
    @Algebra.toModule _ _ _ _ (E i).toSubalgebra.algebra
  let : ∀ i, SMul K (E i) := fun i => (E i).toSubalgebra.algebra.toSMul
  let : ∀ i, Algebra K (reindexed i) := fun i => (reindexed i).toSubalgebra.algebra
  let : ∀ i, Module K (reindexed i) := fun i =>
    @Algebra.toModule _ _ _ _ (reindexed i).toSubalgebra.algebra
  let : ∀ i, SMul K (reindexed i) := fun i => (reindexed i).toSubalgebra.algebra.toSMul
  let : ∀ i, Algebra K (fields i) := fun i => (fields i).toSubalgebra.algebra
  let : ∀ i, Module K (fields i) := fun i =>
    @Algebra.toModule _ _ _ _ (fields i).toSubalgebra.algebra
  let : ∀ i, SMul K (fields i) := fun i => (fields i).toSubalgebra.algebra.toSMul
  let fieldEquiv (i : I) : reindexed i ≃ₐ[K] fields i :=
    @IntermediateField.equivMap K _ S.L _ _ Ω _ _ (reindexed i) toClosure
  let A₀ : Algebra K (∀ i : Fin n, E i) := Pi.algebra _ _
  let A₁ : Algebra K (∀ i : I, reindexed i) := Pi.algebra _ _
  let A₂ : Algebra K (∀ i : I, fields i) := Pi.algebra _ _
  let : Module K (∀ i : Fin n, E i) := @Algebra.toModule _ _ _ _ A₀
  let : Module K (∀ i : I, fields i) := @Algebra.toModule _ _ _ _ A₂
  let : SMul K (∀ i : Fin n, E i) := A₀.toSMul
  let : SMul K (∀ i : I, fields i) := A₂.toSMul
  let : ∀ i, FiniteDimensional K (E i) := fun i => IntermediateField.finiteDimensional_left (E i)
  let : ∀ i, FiniteDimensional K (fields i) := fun i =>
    Module.Finite.equiv (fieldEquiv i).toLinearEquiv
  let : Module.Finite K (∀ i : Fin n, E i) := Module.Finite.pi
  let : Module.Finite K (∀ i : I, fields i) := Module.Finite.pi
  let : Module.Projective K (∀ i : Fin n, E i) :=
    Module.Projective.of_basis (Module.Basis.ofVectorSpace K _)
  let : Module.Projective K (∀ i : I, fields i) :=
    Module.Projective.of_basis (Module.Basis.ofVectorSpace K _)
  let : Algebra K (∀ i : I, reindexed i) := A₁
  let reindex : (∀ i : Fin n, E i) ≃ₐ[K] (∀ i : I, reindexed i) :=
    (AlgEquiv.piCongrLeft K (fun i : Fin n => E i) q).symm
  let coefficientEquiv : (∀ i : Fin n, E i) ≃ₐ[K] (∀ i : I, fields i) :=
    reindex.trans (AlgEquiv.piCongrRight fieldEquiv)
  exact ⟨{ I := I, E := fields, iso := e ≪≫ WeilGm.commCongrIso coefficientEquiv }⟩

section Transport

variable {T U : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
  [IsAffine T.X.left] [IsAffine U.X.left] (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)

private def transportMoyPrasad (e : T ≅ U) (r s : ℝ≥0)
    (comparison : minimalCongruentQuotient F U hU r s ≃*
      Multiplicative (minimalCongruentLieQuotient F U hU r s)) :
    minimalCongruentQuotient F T hT r s ≃*
      Multiplicative (minimalCongruentLieQuotient F T hT r s) :=
  ((minimalCongruentQuotientEquiv F hT hU e r s).trans comparison).trans
    (minimalCongruentLieQuotientEquiv F hU hT e.symm r s).toAddEquiv.toMultiplicative

end Transport

variable (hT : IsInducedTorus T)

section WeilIso

variable {I : Type u} [Fintype I]
  (E : I → IntermediateField (inertiaFixedField F) (SeparableClosure F))
  [∀ i, FiniteDimensional (inertiaFixedField F) (E i)]

local notation "W" => WeilGm.commGroupScheme (CommRingCat.of K) (∀ i, E i)

attribute [local irreducible] minimalCongruentPoints minimalCongruentLie

/-- Transport the induced Weil comparison along a supplied torus isomorphism. Use the forward
map on point quotients and the differential of the inverse on Lie quotients. -/
def minimalCongruentMoyPrasadOfWeilIso (e : T ≅ W)
    (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r) :
    letI : IsAffine T.X.left := hT.isAffine
    minimalCongruentQuotient F T hT.isTorus r s ≃*
      Multiplicative (minimalCongruentLieQuotient F T hT.isTorus r s) := by
  letI : IsAffine T.X.left := hT.isAffine
  let W₀ : CommGroupScheme (Spec (CommRingCat.of K)) := W
  let e₀ : T ≅ W₀ := e
  let hW : IsInducedTorus W₀ := IsInducedTorus.of_iso (k := K) (T := W₀) (U := T)
    (CommGroupScheme.toGrpIso (G := W₀) (H := T) e₀.symm) hT
  letI : IsAffine W₀.X.left := IsInducedTorus.isAffine (L := K) (U := W₀) hW
  exact transportMoyPrasad F (T := T) (U := W₀) hT.isTorus hW.isTorus e₀ r s
    (InducedTorusShallow.minimalCongruentMoyPrasadOfWeil F E hW r s hr hrs hs)

end WeilIso

/-- The minimal congruent Moy–Prasad isomorphism of an induced torus at `0 < r ≤ s ≤ 2r`,
constructed using a chosen embedded Weil presentation. -/
def minimalCongruentMoyPrasadOfInduced
    (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r) :
    letI : IsAffine T.X.left := hT.isAffine
    minimalCongruentQuotient F T hT.isTorus r s ≃*
      Multiplicative (minimalCongruentLieQuotient F T hT.isTorus r s) :=
  let P := Classical.choice (nonemptyInducedWeilPresentation F T hT)
  minimalCongruentMoyPrasadOfWeilIso F T hT P.E P.iso r s hr hrs hs

end Langlands.Geometry.Building
