import Langlands.Shimura.Unitary.KottwitzLocalTestDatum
import Langlands.Shimura.Unitary.KottwitzFramePolynomial

/-! # Spherical base change on a unitary similitude chart -/

noncomputable section

open NumberField
open scoped Classical

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)

/-- Cocharacters of the diagonal torus over the closure, in its free coordinates. -/
abbrev Cocharacter (E : Type u) [Field E] (n : ℕ) := ℤ × ((E →+* ℝ) → Fin n → ℤ)

section Iwasawa

variable {S : Type*} [Field S] [Algebra ℚ S]
variable (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p)

/-- The diagonal point with cocharacter `a` evaluated at `p`. -/
def IsCocharacterPoint (a : Cocharacter E n) (t : σ.rationalInvolution.Points S) : Prop :=
  e (AlgebraInvolution.Points.multiplier σ.rationalInvolution S t : S) =
      (p : PadicAlgCl p) ^ a.1 ∧
    ∀ x, pointMatrices C e t (cmFactorEmbeddingEquiv Φ hΦ x) =
      Matrix.diagonal fun k => (p : PadicAlgCl p) ^ cocharExtend a x k

/-- Membership in the unipotent radical of the chart's upper triangular Borel. -/
def IsUpperUnipotent (u : σ.rationalInvolution.Points S) : Prop :=
  AlgebraInvolution.Points.multiplier σ.rationalInvolution S u = 1 ∧
    (∀ i k, pointMatrices C e u i k k = 1) ∧
    ∀ i (k l : Fin n), l < k → pointMatrices C e u i k l = 0

/-- The cocharacter in the Iwasawa decomposition of the coset `q`. -/
def IsIwasawaExponent (J : Subgroup (σ.rationalInvolution.Points S))
    (q : σ.rationalInvolution.Points S ⧸ J) (a : Cocharacter E n) : Prop :=
  ∃ t u : σ.rationalInvolution.Points S,
    IsCocharacterPoint hΦ C e a t ∧ IsUpperUnipotent C e u ∧
      q = ((t * u : σ.rationalInvolution.Points S) : σ.rationalInvolution.Points S ⧸ J)

/-- The exponent function furnished by Iwasawa decomposition at a hyperspecial level. -/
structure IwasawaExponents (J : Subgroup (σ.rationalInvolution.Points S)) where
  exponent : (σ.rationalInvolution.Points S ⧸ J) → Cocharacter E n
  exponent_spec : ∀ q a, exponent q = a ↔ IsIwasawaExponent hΦ C e J q a

/-- The normalized Satake transform as a finite sum. Here `r` is the residue
field degree over the base, and the compact unipotent subgroup has volume one. -/
def satakeTransform (r : ℕ) {J : Subgroup (σ.rationalInvolution.Points S)}
    (I : IwasawaExponents hΦ C e J) (f : LevelHecke.LevelHeckeAlgebra ℚ J) :
    Cocharacter E n →₀ ℂ :=
  f.1.sum fun q z => Finsupp.single (I.exponent q)
    ((z : ℂ) * (Real.sqrt (p : ℝ) : ℂ) ^ (-(r : ℤ) * twoRhoPairing (I.exponent q)))

end Iwasawa

variable (θ)

/-- Evaluate a rational spherical Hecke element as a complex test function on
its group with the hyperspecial volume-one convention. -/
def complexHeckeFunction {G : Type*} [Group G] {J : Subgroup G}
    (f : LevelHecke.LevelHeckeAlgebra ℚ J) (g : G) : ℂ :=
  f.1 (g : G ⧸ J)

variable {θ} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
variable (D : TestDatum.{u, v, w, uU} c θ nfun j)

local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

/-- Spherical base change characterized by the norm pushforward of the
normalized Satake transform, for every spherical Hecke element. -/
structure SphericalBaseChange where
  baseIwasawa : IwasawaExponents hΦ D.geometric (baseEmbedding p) c.level
  extensionIwasawa : IwasawaExponents hΦ D.geometric
    (D.extension.embedding.restrictScalars ℚ) D.extensionSubgroup
  hom : LevelHecke.LevelHeckeAlgebra ℚ D.extensionSubgroup →ₐ[ℚ]
    LevelHecke.LevelHeckeAlgebra ℚ c.level
  satake_eq : ∀ f, satakeTransform hΦ D.geometric (baseEmbedding p) 1 baseIwasawa (hom f) =
    (satakeTransform hΦ D.geometric (D.extension.embedding.restrictScalars ℚ)
      (localDegree p θ nfun * j) extensionIwasawa f).mapDomain
        (normCochar n (frobeniusCMPerm hΦ θ) (localDegree p θ nfun * j))

/-- The spherical base-change image of the cocharacter double coset. -/
def SphericalBaseChange.fj [Module.Finite ℚ A] (B : SphericalBaseChange hΦ D) :
    LevelHecke.LevelHeckeAlgebra ℚ c.level :=
  B.hom D.phi

end Langlands.Shimura.KottwitzLocal
