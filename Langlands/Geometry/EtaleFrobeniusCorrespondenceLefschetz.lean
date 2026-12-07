import Langlands.Geometry.EtaleAbsoluteFrobeniusCohomology
import Langlands.Geometry.EtaleInverseImageSquareLaws
import Langlands.Geometry.EtaleTorsorStageTrace
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import WeilConjectures.AlgebraicGeometry.GeometricFiberFrobenius

/-! # The λ-adic Lefschetz formula for a Frobenius-twisted correspondence -/

noncomputable section

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage EtaleTorsorTrace
open Langlands.Shimura.Coefficients
open scoped BigOperators Pointwise TensorProduct

universe u wX wC wR

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {𝒪 : Type u} [CommRing 𝒪]

local notation "I[" f "]" => inverseImage f 𝒪

/-- The levels are locally finite free over the indicated quotient rings, and the
successor transition on each geometric stalk realizes reduction to the preceding level. -/
def IsLisseReductionSystem [IsLocalRing 𝒪] {X₀ : Scheme.{u}}
    (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ 𝒪) : Prop :=
  (∀ (n : ℕ) (x : X₀), ∃ (U : X₀.Etale) (r : ℕ),
    x ∈ Set.range U.hom.base ∧
      haveI : Etale U.hom := U.prop
      Nonempty ((EtalePullback.restriction U.hom (ModuleCat.{u} 𝒪)).obj (L.obj (op n)) ≅
        (constantSheaf U.left.smallEtaleTopology (ModuleCat.{u} 𝒪)).obj
          (ModuleCat.of 𝒪 (Fin r → 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ (n + 1))))) ∧
  ∀ (Ω' : Type u) [Field Ω'] [IsSepClosed Ω'] (x : Spec (.of Ω') ⟶ X₀) (n : ℕ),
    let t := ((Scheme.pointSmallEtale x).sheafFiber.map (L.map (homOfLE n.le_succ).op)).hom
    Function.Surjective t ∧ LinearMap.ker t = (IsLocalRing.maximalIdeal 𝒪 ^ (n + 1)) • ⊤

private theorem modelFrobeniusPower_eq_iterate {k : Type u} [Field k] [Finite k]
    {X₀ : Scheme.{u}} (f₀ : X₀ ⟶ Spec (.of k)) (j : ℕ) :
    End.asHom (End.of f₀.modelFrobenius ^ j) =
      X₀.iterateFrobenius (FiniteField.ringChar_prime k)
        (Scheme.isOfCharacteristic_of_hom_spec f₀) (FiniteField.frobeniusExponent k * j) := by
  induction j with
  | zero => rw [pow_zero, End.one_asHom, mul_zero, Scheme.iterateFrobenius_zero]
  | succ j ih =>
    rw [pow_succ', End.mul_asHom, ih, Nat.mul_succ, Scheme.iterateFrobenius_add]
    rfl

/-- The Frobenius structure on geometric coefficients descending from the model. -/
def frobeniusCoefficient {k : Type u} [Field k] [Finite k] {X₀ X : Scheme.{u}}
    (f₀ : X₀ ⟶ Spec (.of k)) (pr : X ⟶ X₀) (Fj : X ⟶ X) (j : ℕ)
    (hFj : Fj ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j)) :
    I[pr] ⋙ I[Fj] ⟶ I[pr] :=
  (inverseImageSquare 𝒪 pr _ Fj pr
    (hFj.trans (congrArg (fun f => pr ≫ f) (modelFrobeniusPower_eq_iterate f₀ j)))).hom ≫
    Functor.whiskerRight
      (EtaleAbsoluteFrobenius.inverseImageFrobeniusIso (FiniteField.ringChar_prime k)
        (Scheme.isOfCharacteristic_of_hom_spec f₀) (FiniteField.frobeniusExponent k * j) 𝒪).hom
      I[pr] ≫ (Functor.leftUnitor I[pr]).hom

/-- Transport the map of coefficient systems on the model correspondence to its geometric fibre. -/
def correspondenceCoefficient {X₀ C₀ X C : Scheme.{u}}
    {pr : X ⟶ X₀} {prC : C ⟶ C₀} {c₁ c₂ : C₀ ⟶ X₀} {c₁' c₂' : C ⟶ X}
    {L : ℕᵒᵖ ⥤ ModuleSheaf X₀ 𝒪}
    (hc₁ : c₁' ≫ pr = prC ≫ c₁) (hc₂ : c₂' ≫ pr = prC ≫ c₂)
    (v : L ⋙ I[c₂] ⟶ L ⋙ I[c₁]) :
    (L ⋙ I[pr]) ⋙ I[c₂'] ⟶ (L ⋙ I[pr]) ⋙ I[c₁'] :=
  Functor.whiskerLeft L (inverseImageSquare 𝒪 pr c₂ c₂' prC hc₂).hom ≫
    Functor.whiskerRight v I[prC] ≫
    Functor.whiskerLeft L (inverseImageSquare 𝒪 pr c₁ c₁' prC hc₁).inv

section Global

variable {X : Scheme.{u}} {Γ : Type u} [Group Γ] [Fintype Γ]
  (P : Action X.Etale Γ) (hP : IsFiniteGeometricTorsor X P)
  [HasDerivedCategory.{wX} (ModuleSheaf X 𝒪)]
  [HasDerivedCategory.{wC} (ModuleSheaf P.V.left 𝒪)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)]

/-- Frobenius pullback, followed by pullback along the second leg with its
coefficient map, followed by trace along the first leg. -/
def globalOperator {Fj : X ⟶ X} {c₂' : P.V.left ⟶ X}
    {S : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪} (i : ℕ)
    (φ : S ⋙ I[Fj] ⟶ S) (v : S ⋙ I[c₂'] ⟶ S ⋙ I[P.V.hom]) :
    S ⋙ cohomology X 𝒪 i ⟶ S ⋙ cohomology X 𝒪 i :=
  Functor.whiskerLeft S (cohomologyPullback Fj 𝒪 i) ≫
    Functor.whiskerRight φ (cohomology X 𝒪 i) ≫
    Functor.whiskerLeft S (cohomologyPullback c₂' 𝒪 i) ≫
    Functor.whiskerRight v (cohomology P.V.left 𝒪 i) ≫
    Functor.whiskerLeft S (inverseImageTrace P 𝒪 hP i)

/-- At each level the global operator uses the cohomological coefficient
pullbacks and the stage trace with the identity reverse coefficient map. -/
theorem globalOperator_app {Fj : X ⟶ X} {c₂' : P.V.left ⟶ X}
    {S : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪} (i : ℕ)
    (φ : S ⋙ I[Fj] ⟶ S) (v : S ⋙ I[c₂'] ⟶ S ⋙ I[P.V.hom]) (n : ℕᵒᵖ) :
    (globalOperator P hP i φ v).app n =
      cohomologyPullbackWithCoefficients Fj 𝒪 i (φ.app n) ≫
        cohomologyPullbackWithCoefficients c₂' 𝒪 i (v.app n) ≫
        stageTrace P 𝒪 hP i rfl (S.obj n) (𝟙 _) := by
  simp only [globalOperator, cohomologyPullbackWithCoefficients, stageTrace,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_obj,
    inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp,
    Category.comp_id, CategoryTheory.Functor.map_id, Category.assoc]

end Global

/-- Scalar extension of the inverse limit of a diagram of coefficient modules. -/
abbrev lambdaSpace (K : Type u) [Field K] [Algebra 𝒪 K]
    (D : ℕᵒᵖ ⥤ ModuleCat.{u} 𝒪) := K ⊗[𝒪] ↑(limit D)

/-- Trace of the endomorphism induced on the scalar extension of the inverse limit. -/
def lambdaTrace (K : Type u) [Field K] [Algebra 𝒪 K]
    {D : ℕᵒᵖ ⥤ ModuleCat.{u} 𝒪} (T : D ⟶ D) : K :=
  LinearMap.trace K (lambdaSpace K D) ((limMap T).hom.baseChange K)

/-- Geometric points of the twisted correspondence where the two legs agree. -/
def fixedPoints {Ω : Type u} [Field Ω] {X C : Scheme.{u}}
    (s : X ⟶ Spec (.of Ω)) (c₁' c₂' : C ⟶ X) (Fj : X ⟶ X) : Type u :=
  {y : Spec (.of Ω) ⟶ C // y ≫ c₁' ≫ s = 𝟙 _ ∧ y ≫ c₁' = (y ≫ c₂') ≫ Fj}

/-- On the pullback to a fixed geometric point, identify the two routes to `X`,
then apply the Frobenius structure and the correspondence coefficient map. -/
def localOperator {Ω : Type u} [Field Ω] {X C : Scheme.{u}}
    {Fj : X ⟶ X} {c₁' c₂' : C ⟶ X} {S : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪}
    (φ : S ⋙ I[Fj] ⟶ S) (v : S ⋙ I[c₂'] ⟶ S ⋙ I[c₁'])
    (y : Spec (.of Ω) ⟶ C) (hy : y ≫ c₁' = (y ≫ c₂') ≫ Fj) :
    ((S ⋙ I[c₁']) ⋙ I[y]) ⋙ sections (Spec (.of Ω)) 𝒪 ⟶
      ((S ⋙ I[c₁']) ⋙ I[y]) ⋙ sections (Spec (.of Ω)) 𝒪 :=
  Functor.whiskerRight
    (Functor.whiskerLeft S (inverseImageSquare 𝒪 c₁' Fj y (y ≫ c₂') hy).hom ≫
      Functor.whiskerRight φ I[y ≫ c₂'] ≫
      Functor.whiskerLeft S (inverseImageComp 𝒪 c₂' y).inv ≫
      Functor.whiskerRight v I[y])
    (sections (Spec (.of Ω)) 𝒪)

/-- The sum of the naive traces at the fixed geometric points. -/
def fixedPointSum (K : Type u) [Field K] [Algebra 𝒪 K]
    {Ω : Type u} [Field Ω] {X C : Scheme.{u}} (s : X ⟶ Spec (.of Ω))
    {Fj : X ⟶ X} {c₁' c₂' : C ⟶ X} {S : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪}
    (φ : S ⋙ I[Fj] ⟶ S) (v : S ⋙ I[c₂'] ⟶ S ⋙ I[c₁']) : K :=
  ∑ᶠ y : fixedPoints s c₁' c₂' Fj, lambdaTrace K (localOperator φ v y.1 y.2.2)

/-- The Lefschetz trace formula for every positive Frobenius power with a
finite geometric torsor as the first leg of the geometric correspondence. -/
def FrobeniusCorrespondenceLefschetzStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    (X₀ X C₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of k)) [Smooth f₀] [IsProper f₀]
    (pr : X ⟶ X₀) (s : X ⟶ Spec (.of Ω)),
    IsPullback pr s f₀ (Spec.algebraMap k Ω) →
  ∀ (c₁ c₂ : C₀ ⟶ X₀) [IsFinite c₁] [Etale c₁] [IsProper c₂],
    c₁ ≫ f₀ = c₂ ≫ f₀ →
  ∀ (Γ : Type u) [Group Γ] [Fintype Γ] (P : Action X.Etale Γ)
    (hP : IsFiniteGeometricTorsor X P) (prC : P.V.left ⟶ C₀)
    (hC : IsPullback prC P.V.hom c₁ pr) (c₂' : P.V.left ⟶ X)
    (hc₂ : c₂' ≫ pr = prC ≫ c₂),
    c₂' ≫ s = P.V.hom ≫ s →
  ∀ (𝒪 : Type u) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [CharZero 𝒪] [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
    [Finite (IsLocalRing.ResidueField 𝒪)] (K : Type u) [Field K] [Algebra 𝒪 K]
    [IsFractionRing 𝒪 K],
    ringChar (IsLocalRing.ResidueField 𝒪) ≠ ringChar k →
  ∀ [HasDerivedCategory.{wX} (ModuleSheaf X 𝒪)]
    [HasDerivedCategory.{wC} (ModuleSheaf P.V.left 𝒪)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)]
    (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ 𝒪) (v : L ⋙ inverseImage c₂ 𝒪 ⟶ L ⋙ inverseImage c₁ 𝒪),
    IsLisseReductionSystem L →
  ∀ (j : ℕ), 0 < j → ∀ (Fj : X ⟶ X)
    (hFj : Fj ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j)), Fj ≫ s = s →
    let S := L ⋙ inverseImage pr 𝒪
    let φ : S ⋙ inverseImage Fj 𝒪 ⟶ S :=
      (Functor.associator L (inverseImage pr 𝒪) (inverseImage Fj 𝒪)).hom ≫
      Functor.whiskerLeft L (frobeniusCoefficient (𝒪 := 𝒪) f₀ pr Fj j hFj)
    let v' : S ⋙ inverseImage c₂' 𝒪 ⟶ S ⋙ inverseImage P.V.hom 𝒪 :=
      correspondenceCoefficient (pr := pr) (prC := prC) (L := L) hC.w.symm hc₂ v
    (∀ i : ℕ, FiniteDimensional K (lambdaSpace K (S ⋙ cohomology X 𝒪 i))) ∧
      Finite (fixedPoints s P.V.hom c₂' Fj) ∧
      ∃ N : ℕ,
        (∀ i : ℕ, N ≤ i → Subsingleton (lambdaSpace K (S ⋙ cohomology X 𝒪 i))) ∧
        (∑ i ∈ Finset.range N, (-1 : K) ^ i *
          lambdaTrace K (globalOperator P hP (S := S) i φ v')) =
          fixedPointSum K s (S := S) (c₁' := P.V.hom) (c₂' := c₂') (Fj := Fj) φ v'

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
