import Langlands.MathlibBase
import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
import Langlands.Cohomology.Weights.Polynomial

noncomputable section

namespace Langlands.Geometry.EtaleSmoothProperPurity

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage
open EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Shimura.Coefficients Langlands.Cohomology.Weights
open scoped BigOperators Pointwise TensorProduct

universe u wX wR

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {𝒪 : Type u} [CommRing 𝒪]

local notation "I[" f "]" => inverseImage f 𝒪

/-- **The Frobenius operator on the cohomology of a system.** Pullback along `Fj` followed
by the coefficient map `φ : Fj^* S → S`, on the system `n ↦ H^i(X, S_n)`. It is the operator
`globalOperator` of `EtaleFrobeniusCorrespondenceLefschetz` for the trivial correspondence. -/
def frobeniusOperator {X : Scheme.{u}} [HasDerivedCategory.{wX} (ModuleSheaf X 𝒪)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)] {Fj : X ⟶ X}
    {S : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪} (i : ℕ) (φ : S ⋙ I[Fj] ⟶ S) :
    S ⋙ cohomology X 𝒪 i ⟶ S ⋙ cohomology X 𝒪 i :=
  Functor.whiskerLeft S (cohomologyPullback Fj 𝒪 i) ≫
    Functor.whiskerRight φ (cohomology X 𝒪 i)

/-- **Pointwise purity of a reduction system.** Let `X₀` be a scheme over the finite field
`k`, `X` its base change to an algebraic closure `Ω` and `L` a system of sheaves of
`𝒪`-modules on `X₀`. The system is pointwise pure of weight `w` if for every `j > 0`, every
lift `Fj` to `X` of the `j`-th power of the Frobenius of `X₀` over `k`, every geometric point
`y` of `X` fixed by `Fj` and every embedding `ι : K → ℂ`, the eigenvalues of the Frobenius
structure on the stalk at `y`, on `K ⊗ lim_n (L_n)_y` extended to `ℂ` by `ι`, are Weil
numbers of weight `w` for `|k|^j`. A point fixed by `Fj` is a point of `X₀` with values in
the extension of degree `j` of `k`, and the operator is the geometric Frobenius of that
point. -/
def IsPointwisePure {k : Type u} [Field k] [Finite k] {Ω : Type u} [Field Ω]
    {X₀ X : Scheme.{u}} (f₀ : X₀ ⟶ Spec (.of k)) (pr : X ⟶ X₀) (s : X ⟶ Spec (.of Ω))
    (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ 𝒪) (K : Type u) [Field K] [Algebra 𝒪 K] (w : ℤ) : Prop :=
  ∀ (j : ℕ), 0 < j → ∀ (Fj : X ⟶ X)
    (hFj : Fj ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j)), Fj ≫ s = s →
    let S := L ⋙ inverseImage pr 𝒪
    let φ : S ⋙ inverseImage Fj 𝒪 ⟶ S :=
      (Functor.associator L (inverseImage pr 𝒪) (inverseImage Fj 𝒪)).hom ≫
      Functor.whiskerLeft L (frobeniusCoefficient (𝒪 := 𝒪) f₀ pr Fj j hFj)
    ∀ (y : fixedPoints s (𝟙 X) (𝟙 X) Fj) (ι : K →+* ℂ),
      letI : Algebra K ℂ := ι.toAlgebra
      ∀ z : ℂ, Module.End.HasEigenvalue
          (LinearMap.baseChange ℂ
            ((limMap (localOperator (S := S) φ (𝟙 (S ⋙ inverseImage (𝟙 X) 𝒪)) y.1 y.2.2)).hom.baseChange
              K)) z →
        IsWeilNumber (Nat.card k ^ j) w z

/-- **Purity for a lisse reduction system on a smooth proper scheme over a finite field**
(Deligne, *La conjecture de Weil. II*, Corollaire 3.3.6, printed p. 206). Let `X₀`
be smooth and proper over the finite field `k` and `X` its base change to an algebraic
closure `Ω`. Let `𝒪` be a complete discrete valuation ring of characteristic zero
with finite residue field of characteristic different from that of `k` and fraction
field `K`. Let `L` be a lisse reduction system on `X₀` that is pointwise pure of weight
`w`, and let `S` be its pullback to `X`. For every `j > 0`, every lift `Fj` of the
`j`-th power of Frobenius, every `ι : K → ℂ` and every degree `i`, the eigenvalues of
the Frobenius operator on `K ⊗ lim_n H^i(X, S_n)`, extended to `ℂ` by `ι`, are Weil
numbers of weight `i + w` for `|k|^j`. -/
def SmoothProperLisseSystemPurityStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    (X₀ X : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of k)) [Smooth f₀] [IsProper f₀]
    (pr : X ⟶ X₀) (s : X ⟶ Spec (.of Ω)),
    IsPullback pr s f₀ (Spec.algebraMap k Ω) →
  ∀ (𝒪 : Type u) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [CharZero 𝒪] [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
    [Finite (IsLocalRing.ResidueField 𝒪)] (K : Type u) [Field K] [Algebra 𝒪 K]
    [IsFractionRing 𝒪 K],
    ringChar (IsLocalRing.ResidueField 𝒪) ≠ ringChar k →
  ∀ [HasDerivedCategory.{wX} (ModuleSheaf X 𝒪)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)]
    (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ 𝒪) (w : ℤ),
    IsLisseReductionSystem L → IsPointwisePure f₀ pr s L K w →
  ∀ (j : ℕ), 0 < j → ∀ (Fj : X ⟶ X)
    (hFj : Fj ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j)), Fj ≫ s = s →
    let S := L ⋙ inverseImage pr 𝒪
    let φ : S ⋙ inverseImage Fj 𝒪 ⟶ S :=
      (Functor.associator L (inverseImage pr 𝒪) (inverseImage Fj 𝒪)).hom ≫
      Functor.whiskerLeft L (frobeniusCoefficient (𝒪 := 𝒪) f₀ pr Fj j hFj)
    ∀ (ι : K →+* ℂ) (i : ℕ),
      letI : Algebra K ℂ := ι.toAlgebra
      ∀ z : ℂ, Module.End.HasEigenvalue
          (LinearMap.baseChange ℂ
            ((limMap (frobeniusOperator (S := S) i φ)).hom.baseChange K)) z →
        IsWeilNumber (Nat.card k ^ j) ((i : ℤ) + w) z

/-- **Purity for constant coefficients** (Deligne, *La conjecture de Weil. II*,
Corollaire 3.3.9, printed p. 207). For a lisse reduction system whose level `n` is
isomorphic to the constant sheaf `𝒪 / 𝔪^{n+1}`, the eigenvalues of the Frobenius
operator on `K ⊗ lim_n H^i(X, 𝒪 / 𝔪^{n+1})`, extended along each embedding `K → ℂ`,
are Weil numbers of weight `i` for `|k|^j`. -/
def ConstantSystemPurityStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    (X₀ X : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of k)) [Smooth f₀] [IsProper f₀]
    (pr : X ⟶ X₀) (s : X ⟶ Spec (.of Ω)),
    IsPullback pr s f₀ (Spec.algebraMap k Ω) →
  ∀ (𝒪 : Type u) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [CharZero 𝒪] [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
    [Finite (IsLocalRing.ResidueField 𝒪)] (K : Type u) [Field K] [Algebra 𝒪 K]
    [IsFractionRing 𝒪 K],
    ringChar (IsLocalRing.ResidueField 𝒪) ≠ ringChar k →
  ∀ [HasDerivedCategory.{wX} (ModuleSheaf X 𝒪)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)]
    (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ 𝒪),
    IsLisseReductionSystem L →
    (∀ n : ℕ, Nonempty (L.obj (op n) ≅
      (constantSheaf X₀.smallEtaleTopology (ModuleCat.{u} 𝒪)).obj
        (ModuleCat.of 𝒪 (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ (n + 1))))) →
  ∀ (j : ℕ), 0 < j → ∀ (Fj : X ⟶ X)
    (hFj : Fj ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j)), Fj ≫ s = s →
    let S := L ⋙ inverseImage pr 𝒪
    let φ : S ⋙ inverseImage Fj 𝒪 ⟶ S :=
      (Functor.associator L (inverseImage pr 𝒪) (inverseImage Fj 𝒪)).hom ≫
      Functor.whiskerLeft L (frobeniusCoefficient (𝒪 := 𝒪) f₀ pr Fj j hFj)
    ∀ (ι : K →+* ℂ) (i : ℕ),
      letI : Algebra K ℂ := ι.toAlgebra
      ∀ z : ℂ, Module.End.HasEigenvalue
          (LinearMap.baseChange ℂ
            ((limMap (frobeniusOperator (S := S) i φ)).hom.baseChange K)) z →
        IsWeilNumber (Nat.card k ^ j) (i : ℤ) z

end Langlands.Geometry.EtaleSmoothProperPurity
