import Langlands.Endoscopy.Weighted.RadicalNormalization
import Langlands.Endoscopy.Weighted.UnitRealization

/-! # Compact logarithmic integrals from radical orbits -/

noncomputable section
open Classical Filter Topology CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified

universe t m

attribute [local instance] radicalTop radicalMeasurable

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)}

/-- A split central parameter and its action on the two opposite radicals.
The basis lists the weights with multiplicities. -/
structure RadicalOrbit (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (S : Finset (I → ℤ)) where
  G : GroupScheme (Spec (CommRingCat.of F))
  [aff : IsAffine G.X.left]
  [affine : IsAffineHom G.X.hom]
  [smooth : Smooth G.X.hom]
  χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G
  [affN : IsAffineHom (Dynamic.Affine.unipotentScheme χ).X.hom]
  a : Torus F I →* RationalPoint.levi χ
  T : Torus F I → radicalSpace χ ≃ₗ[F] radicalSpace χ
  inverse : ∀ b v, (T b v : RationalLie.Space G) =
    (a b : rationalPoints G)⁻¹ • (v : RationalLie.Space G)
  n : ℕ
  basis : Module.Basis (Fin n) F (radicalSpace χ)
  root : Fin n → I → ℤ
  allowed : ∀ j, root j ∈ S ∨ -root j ∈ S
  action : ∀ b j, T b (basis j) = (eval (root j) b : F) • basis j
  L : Submodule F (RationalLie.Space G)
  e : (L × (radicalSpace χ × Module.Dual F (radicalSpace χ))) ≃ₗ[F] RationalLie.Space G
  split : ∀ b l x y, (a b : rationalPoints G) • e (l, x, y) =
    e (l, (T b).symm x, (T b).dualMap y)

attribute [instance] RadicalOrbit.aff RadicalOrbit.affine RadicalOrbit.smooth RadicalOrbit.affN

/-- Generic invertibility and the local triviality of the half modulus. -/
def RadicalRootsStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I : Type) [Fintype I] (S : Finset (I → ℤ))
    (R : RadicalOrbit F S), ∀ᶠ b in 𝓝 (1 : Torus F I),
    Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
      (LinearMap.det (R.T b).symm.toLinearMap)) = 1 ∧
    (b ∈ positions F S → LinearMap.det
      ((1 : Module.End F (radicalSpace R.χ)) - (R.T b).toLinearMap) ≠ 0)

namespace RadicalOrbit

variable (R : RadicalOrbit F S)

/-- Conditions at a point of the unipotent class in the Levi. -/
def Compatible (ξ : RationalPoint.levi R.χ) : Prop :=
  (∀ b, Commute (R.a b) ξ) ∧ ∃ U : Module.End F (radicalSpace R.χ),
    IsNilpotent (U - 1) ∧ ∀ v, (U v : RationalLie.Space R.G) =
      (ξ : rationalPoints R.G)⁻¹ • (v : RationalLie.Space R.G)

/-- The discriminant belongs to the semisimple action. -/
def factor (b : Torus F I) : ℂ :=
  twistedDiscriminantFactor F (RationalLie.conjugation R.G (R.a b)).toLinearEquiv

/-- The term before changing variables in the unipotent radical. -/
def term {X : Type t} [MeasurableSpace X] (dx : Measure X)
    (ξ : X → RationalPoint.levi R.χ) (du : Measure (RationalPoint.unipotent R.χ))
    {Y : Type m} [MeasurableSpace Y] (dy : Measure Y)
    (test : Torus F I → Y → X → rationalPoints R.G → ℂ)
    (weight : Torus F I → X → RationalPoint.unipotent R.χ → ℂ) (b : Torus F I) : ℂ :=
  R.factor b * ∫ y, ∫ x, ∫ n, test b y x
    ((n : rationalPoints R.G)⁻¹ * (R.a b * ξ x : RationalPoint.levi R.χ) * (n : rationalPoints R.G)) *
    weight b x n ∂du ∂dx ∂dy

end RadicalOrbit

/-- An orbit integral with a polynomial expression for the modified weight
and a locally constant test after the substitution. -/
def radicalTerms (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I : Type) [Fintype I] (S : Finset (I → ℤ)) (D : ℕ) :
    Set (Torus F I → ℂ) :=
  letI := LocalGalois.localNormedField F
  letI := borel F
  {f | ∃ (R : RadicalOrbit F S)
      (X : Type t) (_ : MeasurableSpace X) (dx : Measure X) (_ : SigmaFinite dx)
      (ξ : X → RationalPoint.levi R.χ)
      (du : Measure (RationalPoint.unipotent R.χ)) (_ : du.IsHaarMeasure) (_ : SigmaFinite du)
      (Y : Type m) (_ : TopologicalSpace Y) (_ : CompactSpace Y)
      (_ : MeasurableSpace Y) (_ : OpensMeasurableSpace Y) (dy : Measure Y) (_ : IsFiniteMeasure dy)
      (test : Torus F I → Y → X → rationalPoints R.G → ℂ)
      (weight : Torus F I → X → RationalPoint.unipotent R.χ → ℂ)
      (L : LogChart F D) (j : L.J → I ⊕ I)
      (θ : X × RationalPoint.unipotent R.χ → L.ι → F)
      (u : Torus F I → Y → (L.ι → F) → ℂ),
    (∀ᵐ x ∂dx, R.Compatible (ξ x)) ∧ MeasurePreserving θ (dx.prod du) L.μ ∧
    L.Nonvanishing (splitParameters 1 ∘ j) ∧
    (∀ y, ∀ z ∈ L.K, ∀ᶠ w in 𝓝 ((1 : Torus F I), y, z), u w.1 w.2.1 w.2.2 = u 1 y z) ∧
    (∀ᶠ b in 𝓝[positions F S] 1, ∀ y, ∀ᵐ x ∂dx, ∀ᵐ n : RationalPoint.unipotent R.χ ∂du,
      test b y x ((R.a b * ξ x : RationalPoint.levi R.χ) * (n : rationalPoints R.G)) =
        L.K.indicator (fun z => L.φ z * u b y z) (θ (x, n))) ∧
    (∀ᶠ b in 𝓝[positions F S] 1, ∀ᵐ x ∂dx, ∀ᵐ n ∂du,
      let z := θ (x, radicalChange R.χ (R.a b * ξ x) n)
      z ∈ L.K → weight b x n =
        (logWeight L.absolute (fun ω => L.norms (splitParameters b ∘ j) ω z) : ℂ)) ∧
    f = R.term dx ξ du dy test weight}

/-- Carry out the substitution before passing to the generic limit. -/
def RadicalCompactStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (D : ℕ),
    letI := LocalGalois.localNormedField F
    letI := borel F
    ∀ f ∈ radicalTerms.{t,m} F I S D, ∃ g ∈ compactTerms.{t,m} F I D, GenericEq S f g

/-- A generic linear combination determines the unshifted value by the
limit convention, even if the displayed orbital expressions are singular at one. -/
def RadicalLimitStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)), SeparatesConstants F S → ∀ (D : ℕ) (f : Torus F I → ℂ),
    (∃ h ∈ Submodule.span ℂ (radicalTerms.{t,m} F I S D), GenericEq S f h) →
    let z := limUnder (𝓝[positions F S] 1) f
    CompactValue.{t,m} S f z ∧ Tendsto f (𝓝[positions F S] 1) (𝓝 z)

def RadicalTermsStatement : Prop :=
  RadicalRootsStatement.{t} ∧ RadicalCompactStatement.{t,m} ∧ RadicalLimitStatement.{t,m}

end Langlands.Endoscopy.Weighted.Unramified
