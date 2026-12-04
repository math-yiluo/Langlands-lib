import Langlands.Global.AdelicLocalCharacterNorm
import Langlands.Shimura.Unitary.KottwitzStableOrbitalMatching
import Langlands.Shimura.Unitary.UnitaryUnramifiedBaseChange

/-! # The stable base change fundamental lemma for the unitary group at a good prime

The statement of the stable base change fundamental lemma (Clozel 1990, Theorem 1.1 and §7;
Labesse 1990; the unit case Kottwitz 1986) for the unitary group `G₀ = U(A, σ)` of a central
simple CM datum at a rational prime `p` unramified in the CM field, with the hyperspecial
subgroup `unitaryLevel c` of a standard unramified chart `c`, and the group
`∏_{w ∣ p} GL_n(K_w)` twisted by `x ↦ θ(x)⁻¹`, `θ` the involution in the charts, with the
hyperspecial subgroup `∏_{w ∣ p} GL_n(O_w)`. It is stated for the whole spherical Hecke
algebra, with its unit case and the existence of the spherical base change homomorphism.
Nothing is proved here. See
`UnitarySphericalFundamentalLemma.md`.
-/

noncomputable section

open NumberField MeasureTheory CategoryTheory AlgebraicGeometry
open scoped BigOperators ENNReal TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.UnitaryFundamentalLemma

open Langlands.Global Langlands.GroupScheme
open KottwitzUnramified KottwitzLocal BaseChange TraceFormula Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CentralSimpleUnitaryData (unitaryLevel)

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {n p : ℕ} [Fact p.Prime]

section Groups

variable (K n p)

/-- The group `∏_{w ∣ p} GL_n(K_w)`: the units of the product of the matrix algebras over the
completions of the CM field at the places above `p`. -/
abbrev LinearPoints := (MatrixProduct K (rationalPrimePlace p) n)ˣ

/-- The Borel sets of `∏_{w ∣ p} GL_n(K_w)` for its topology as a group of units. -/
scoped instance (priority := high) linearMeasurableSpace :
    MeasurableSpace (LinearPoints K n p) :=
  borel _

scoped instance linearBorelSpace : BorelSpace (LinearPoints K n p) := ⟨rfl⟩

/-- The hyperspecial subgroup `∏_{w ∣ p} GL_n(O_w)`: integral matrices with integral
inverses. -/
def linearLevel : Subgroup (LinearPoints K n p) :=
  (integralMatrices K (rationalPrimePlace p) n).toSubmonoid.units

variable {K n} (D : CentralSimpleUnitaryData E K A n)

/-- The group `G₀(ℚ_p)` of points of the unitary group over `ℚ_p`. -/
abbrev UnitaryPoints := PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr (rationalPrimePlace p))

/-- The unit of `ℚ_p ⊗ A` underlying a point of `G₀(ℚ_p)`: a unit `u` with `u σ(u) = 1`. -/
def unitaryUnit : UnitaryPoints p D →* (BaseField p ⊗[ℚ] A)ˣ :=
  (D.rationalInvolution.baseChange (BaseField p)).unitary.subtype.comp
    (D.unitaryLocalPointsEquiv (rationalPrimePlace p)).toMonoidHom

variable {p D}
variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

/-- The unit of `ℚ_p ⊗ A` with the given matrix coordinates in the charts of `c`. -/
def linearUnit : LinearPoints K n p →* (BaseField p ⊗[ℚ] A)ˣ :=
  Units.map (chartEquiv c.charts).symm.toMonoidHom

/-- The point of `∏_{w ∣ p} GL_n(K_w)` given by the matrix coordinates of a point of
`G₀(ℚ_p)`. -/
def chartUnit : UnitaryPoints p D →* LinearPoints K n p :=
  (Units.map (chartEquiv c.charts).toMonoidHom).comp (unitaryUnit p D)

/-- The automorphism `x ↦ θ(x)⁻¹` of `∏_{w ∣ p} GL_n(K_w)`, for `θ` the involution `σ ⊗ 1`
in the charts of `c`; its fixed points are the matrix coordinates of `G₀(ℚ_p)`. -/
def chartTwist : LinearPoints K n p →* LinearPoints K n p :=
  (Units.map (chartEquiv c.charts).toMonoidHom).comp
    ((D.rationalInvolution.baseChange (BaseField p)).inverseUnits.toMonoidHom.comp
      (linearUnit c))

/-- The twisted norm `δ θ(δ)⁻¹`. -/
def twistedNorm (δ : LinearPoints K n p) : LinearPoints K n p :=
  δ * chartTwist c δ

end Groups

section Geometric

variable (A p) in
/-- Units of `ℚ_p ⊗ A` as units of `ℚ̄_p ⊗ A`. -/
def geometricUnit : (BaseField p ⊗[ℚ] A)ˣ →* (PadicAlgCl p ⊗[ℚ] A)ˣ :=
  Units.map (AlgebraInvolution.changeCoefficients (A := A) (baseEmbedding p) :
    BaseField p ⊗[ℚ] A →* PadicAlgCl p ⊗[ℚ] A)

variable {D : CentralSimpleUnitaryData E K A n}

/-- A point of `G₀(ℚ_p)` is semisimple when left multiplication by its unit is a semisimple
`ℚ_p`-linear endomorphism of `ℚ_p ⊗ A`. -/
def IsUnitarySemisimple (gamma : UnitaryPoints p D) : Prop :=
  Module.End.IsSemisimple
    (LinearMap.mulLeft (BaseField p) ((unitaryUnit p D gamma : (BaseField p ⊗[ℚ] A)ˣ) :
      BaseField p ⊗[ℚ] A))

/-- Stable conjugacy in `G₀(ℚ_p)`: conjugacy of the units in `(ℚ̄_p ⊗ A)ˣ`, which for points of
`G₀` is conjugacy in `G₀(ℚ̄_p)`. -/
def IsUnitaryStablyConjugate (gamma gamma' : UnitaryPoints p D) : Prop :=
  ∃ g : (PadicAlgCl p ⊗[ℚ] A)ˣ,
    g⁻¹ * geometricUnit A p (unitaryUnit p D gamma') * g = geometricUnit A p (unitaryUnit p D gamma)

variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

/-- `γ ∈ G₀(ℚ_p)` is a norm of `δ ∈ ∏_{w ∣ p} GL_n(K_w)`: the twisted norm `δ θ(δ)⁻¹` is
conjugate to `γ` in `(ℚ̄_p ⊗ A)ˣ`. -/
def IsUnitaryNormOf (gamma : UnitaryPoints p D) (delta : LinearPoints K n p) : Prop :=
  ∃ g : (PadicAlgCl p ⊗[ℚ] A)ˣ,
    g⁻¹ * geometricUnit A p (linearUnit c (twistedNorm c delta)) * g =
      geometricUnit A p (unitaryUnit p D gamma)

end Geometric

section Tangent

variable (D : CentralSimpleUnitaryData E K A n) (p)

/-- The tangent space at the identity of the centralizer of `u` in `G₀`:
`Y + σ(Y) = 0` and `u Y = Y u`. -/
def IsUnitaryTangent (u : (BaseField p ⊗[ℚ] A)ˣ) (Y : BaseField p ⊗[ℚ] A) : Prop :=
  Y + D.rationalInvolution.baseChange (BaseField p) Y = 0 ∧
    (u : BaseField p ⊗[ℚ] A) * Y = Y * u

/-- The tangent space at the identity of the twisted centralizer `{x | x u σ(x) = u}` of `u`:
`X u + u σ(X) = 0`. -/
def IsTwistedTangent (u : (BaseField p ⊗[ℚ] A)ˣ) (X : BaseField p ⊗[ℚ] A) : Prop :=
  X * u + u * D.rationalInvolution.baseChange (BaseField p) X = 0

/-- A central idempotent `e` of `ℚ̄_p ⊗ A` with `σ(e) = 1 - e`: the idempotent of a CM type
in `ℚ̄_p ⊗ K`. Multiplication by `e` identifies `G₀` over `ℚ̄_p` with `(e (ℚ̄_p ⊗ A))ˣ`. -/
def IsTypeIdempotent (e : PadicAlgCl p ⊗[ℚ] A) : Prop :=
  IsIdempotentElem e ∧ (∀ a, Commute e a) ∧
    D.rationalInvolution.baseChange (PadicAlgCl p) e = 1 - e

variable {D p}

/-- A basis over `ℚ_p` of the tangent space cut out by `P`, specified by unique expansion. -/
def IsTangentBasis {d : ℕ} (P : BaseField p ⊗[ℚ] A → Prop) (b : Fin d → BaseField p ⊗[ℚ] A) :
    Prop :=
  (∀ i, P (b i)) ∧ ∀ z, P z → ∃! a : Fin d → BaseField p, z = ∑ i, a i • b i

/-- The Cayley transform `g = (1 + Y/2) (1 - Y/2)⁻¹`. -/
def IsCayleyUnit (Y : BaseField p ⊗[ℚ] A) (g : (BaseField p ⊗[ℚ] A)ˣ) : Prop :=
  IsUnit (1 - (2 : BaseField p)⁻¹ • Y) ∧
    (g : BaseField p ⊗[ℚ] A) * (1 - (2 : BaseField p)⁻¹ • Y) = 1 + (2 : BaseField p)⁻¹ • Y

/-- The image in a centralizer `H` of the coordinate box `(p^m ℤ_p)^d` in the tangent basis
`b`, through the Cayley transform. -/
def cayleyBox {G : Type*} [Group G] (H : Subgroup G) (unit : G →* (BaseField p ⊗[ℚ] A)ˣ)
    {d : ℕ} (b : Fin d → BaseField p ⊗[ℚ] A) (m : ℕ) : Set H :=
  {h | ∃ a : Fin d → (rationalPrimePlace p).adicCompletionIntegers ℚ,
    IsCayleyUnit (∑ i, ((p : BaseField p) ^ m * (a i : BaseField p)) • b i) (unit (h : G))}

/-- A tangent vector over `ℚ_p` carried to `ℚ̄_p`, conjugated by `g⁻¹` and projected by the
idempotent `e`. -/
def typeTransport (e : PadicAlgCl p ⊗[ℚ] A) (g : (PadicAlgCl p ⊗[ℚ] A)ˣ)
    (Y : BaseField p ⊗[ℚ] A) : PadicAlgCl p ⊗[ℚ] A :=
  e * (((g⁻¹ : (PadicAlgCl p ⊗[ℚ] A)ˣ) : PadicAlgCl p ⊗[ℚ] A) *
    AlgebraInvolution.changeCoefficients (A := A) (baseEmbedding p) Y * g)

/-- A `ℚ_p`-basis of the tangent space of the centralizer of `γ` in `G₀`, with the positive
scale of the associated system of Haar measures. -/
structure UnitaryTangentVolume (gamma : UnitaryPoints p D) where
  dimension : ℕ
  basis : Fin dimension → BaseField p ⊗[ℚ] A
  basis_spec : IsTangentBasis (IsUnitaryTangent p D (unitaryUnit p D gamma)) basis
  scale : NNReal
  scale_pos : 0 < scale

/-- The normalization of a Haar measure on an ordinary or twisted centralizer associated with
the reference volume `V` at `γ`: for a CM-type idempotent `e` and a conjugation `g` taking the
element `y` of `(ℚ̄_p ⊗ A)ˣ` attached to `x` to `γ`, a tangent basis of the centralizer of `x`,
carried to `ℚ̄_p`, conjugated by `g⁻¹` and projected by `e`, differs from the projection of
the reference basis by a matrix of determinant one; and small Cayley boxes in that basis have
the reference masses. -/
def UnitaryTangentVolume.IsAssociatedHaar {gamma : UnitaryPoints p D}
    (V : UnitaryTangentVolume gamma) {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (twist : G →* G) (unit : G →* (BaseField p ⊗[ℚ] A)ˣ)
    (tangent : BaseField p ⊗[ℚ] A → Prop) (x : G) (y : (PadicAlgCl p ⊗[ℚ] A)ˣ)
    (mH : Measure (twistedCentralizer twist x)) : Prop :=
  mH.IsHaarMeasure ∧ mH.IsMulRightInvariant ∧
    ∃ e : PadicAlgCl p ⊗[ℚ] A, IsTypeIdempotent p D e ∧
      ∃ g : (PadicAlgCl p ⊗[ℚ] A)ˣ, g⁻¹ * y * g = geometricUnit A p (unitaryUnit p D gamma) ∧
        ∃ b : Fin V.dimension → BaseField p ⊗[ℚ] A, IsTangentBasis tangent b ∧
          (∃ M : Matrix (Fin V.dimension) (Fin V.dimension) (PadicAlgCl p),
            M.det = 1 ∧ ∀ i, typeTransport e g (b i) =
              ∑ k, M k i • typeTransport e 1 (V.basis k)) ∧
          ∃ m₀ : ℕ, ∀ m ≥ m₀, mH (cayleyBox (twistedCentralizer twist x) unit b m) =
            (V.scale : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (m * V.dimension)

/-- Haar measure on the centralizer in `G₀(ℚ_p)` of a stable conjugate `x` of `γ`, normalized
by the reference volume. -/
def UnitaryTangentVolume.AssociatedUnitaryHaar {gamma : UnitaryPoints p D}
    (V : UnitaryTangentVolume gamma) (x : UnitaryPoints p D)
    (mH : Measure (twistedCentralizer (MonoidHom.id (UnitaryPoints p D)) x)) : Prop :=
  V.IsAssociatedHaar (MonoidHom.id _) (unitaryUnit p D)
    (IsUnitaryTangent p D (unitaryUnit p D x)) x (geometricUnit A p (unitaryUnit p D x)) mH

/-- Haar measure on the twisted centralizer in `∏_{w ∣ p} GL_n(K_w)` of `x`, normalized by the
reference volume through the twisted norm of `x`. -/
def UnitaryTangentVolume.AssociatedLinearHaar {gamma : UnitaryPoints p D}
    (V : UnitaryTangentVolume gamma)
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
    (x : LinearPoints K n p) (mH : Measure (twistedCentralizer (chartTwist c) x)) : Prop :=
  V.IsAssociatedHaar (chartTwist c) (linearUnit c)
    (IsTwistedTangent p D (linearUnit c x)) x
    (geometricUnit A p (linearUnit c (twistedNorm c x))) mH

end Tangent

section Centralizer

variable {D : CentralSimpleUnitaryData E K A n}

/-- A unit of `ℚ_p ⊗ A` over the affine test algebra `ℚ_p ⊗_{ℚ_p} R`. -/
def testUnit (R : CommAlgCat (CommRingCat.of (BaseField p))) :
    (BaseField p ⊗[ℚ] A)ˣ →* ((BaseField p ⊗[BaseField p] R) ⊗[ℚ] A)ˣ :=
  Units.map (AlgebraInvolution.changeCoefficients (A := A)
    ((Algebra.TensorProduct.includeLeft :
      BaseField p →ₐ[BaseField p] BaseField p ⊗[BaseField p] R).restrictScalars ℚ) :
    BaseField p ⊗[ℚ] A →* (BaseField p ⊗[BaseField p] R) ⊗[ℚ] A)

variable (D) in
/-- The centralizer of `γ` in `G₀` on the affine test algebra `R`. -/
def unitaryCentralizerOn (gamma : UnitaryPoints p D)
    (R : CommAlgCat (CommRingCat.of (BaseField p))) :
    Subgroup ((BaseField p ⊗[BaseField p] R) ⊗[ℚ] A)ˣ :=
  (D.rationalInvolution.baseChange (BaseField p ⊗[BaseField p] R)).unitary ⊓
    Subgroup.centralizer {testUnit R (unitaryUnit p D gamma)}

/-- The twisted centralizer `{x | x δ σ(x) = δ}` of `δ` on the affine test algebra `R`. -/
def linearCentralizerOn (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
    (delta : LinearPoints K n p) (R : CommAlgCat (CommRingCat.of (BaseField p))) :
    Subgroup ((BaseField p ⊗[BaseField p] R) ⊗[ℚ] A)ˣ :=
  twistedCentralizer
    (D.rationalInvolution.baseChange (BaseField p ⊗[BaseField p] R)).inverseUnits.toMonoidHom
    (testUnit R (linearUnit c delta))

/-- A connected reductive model over `ℚ_p` of a centralizer given on all affine tests, with
natural restriction. -/
structure CentralizerModelOn (C : ∀ R : CommAlgCat (CommRingCat.of (BaseField p)),
    Subgroup ((BaseField p ⊗[BaseField p] R) ⊗[ℚ] A)ˣ) where
  group : GroupScheme (Spec (CommRingCat.of (BaseField p)))
  affine : IsAffine group.X.left
  reductive : GroupScheme.IsConnectedReductive group
  points : ∀ R : CommAlgCat (CommRingCat.of (BaseField p)), group.affinePoints R ≃* C R
  naturality : ∀ {R R' : CommAlgCat (CommRingCat.of (BaseField p))} (f : R ⟶ R')
    (z : group.affinePoints R),
    ((points R' ((algSpec (CommRingCat.of (BaseField p))).map f.op ≫ z) :
        ((BaseField p ⊗[BaseField p] R') ⊗[ℚ] A)ˣ)) =
      Units.map (AlgebraInvolution.changeCoefficients (A := A)
        ((Algebra.TensorProduct.map (AlgHom.id (BaseField p) (BaseField p)) f.hom).restrictScalars
          ℚ) :
        (BaseField p ⊗[BaseField p] R) ⊗[ℚ] A →* (BaseField p ⊗[BaseField p] R') ⊗[ℚ] A)
        (points R z)

end Centralizer

section Satake

variable (K n p)

/-- Exponents `a_{w,k}` of diagonal matrices `diag(p^{a_{w,k}})` at the places `w ∣ p`. -/
abbrev Exponents := FinitePlacesAbove K (rationalPrimePlace p) → Fin n → ℤ

variable {K n p}

/-- The diagonal point `(diag(p^{a_{w,k}})_k)_w`. -/
def IsDiagonalPower (a : Exponents K n p) (t : LinearPoints K n p) : Prop :=
  ∀ w, (t : MatrixProduct K (rationalPrimePlace p) n) w =
    Matrix.diagonal fun k => (p : w.1.adicCompletion K) ^ (a w k)

/-- Upper triangular unipotent matrix coordinates at every place. -/
def IsUpperUnipotent (u : LinearPoints K n p) : Prop :=
  (∀ w k, (u : MatrixProduct K (rationalPrimePlace p) n) w k k = 1) ∧
    ∀ w (k l : Fin n), l < k → (u : MatrixProduct K (rationalPrimePlace p) n) w k l = 0

variable {D : CentralSimpleUnitaryData E K A n}
variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

/-- The exponent of the Iwasawa decomposition `q = t u K₀` of a coset of `G₀(ℚ_p)`. -/
def IsUnitaryIwasawaExponent (q : UnitaryPoints p D ⧸ unitaryLevel c) (a : Exponents K n p) :
    Prop :=
  ∃ t u : UnitaryPoints p D, IsDiagonalPower a (chartUnit c t) ∧
    IsUpperUnipotent (chartUnit c u) ∧
      q = ((t * u : UnitaryPoints p D) : UnitaryPoints p D ⧸ unitaryLevel c)

variable (K n p) in
/-- The exponent of the Iwasawa decomposition `q = t u K'` of a coset of
`∏_{w ∣ p} GL_n(K_w)`. -/
def IsLinearIwasawaExponent (q : LinearPoints K n p ⧸ linearLevel K n p)
    (b : Exponents K n p) : Prop :=
  ∃ t u : LinearPoints K n p, IsDiagonalPower b t ∧ IsUpperUnipotent u ∧
    q = ((t * u : LinearPoints K n p) : LinearPoints K n p ⧸ linearLevel K n p)

/-- The exponent function of the Iwasawa decomposition of `G₀(ℚ_p)` at `unitaryLevel c`. -/
structure UnitaryIwasawaExponents where
  exponent : UnitaryPoints p D ⧸ unitaryLevel c → Exponents K n p
  exponent_spec : ∀ q a, exponent q = a ↔ IsUnitaryIwasawaExponent c q a

variable (K n p) in
/-- The exponent function of the Iwasawa decomposition of `∏_{w ∣ p} GL_n(K_w)`. -/
structure LinearIwasawaExponents where
  exponent : LinearPoints K n p ⧸ linearLevel K n p → Exponents K n p
  exponent_spec : ∀ q b, exponent q = b ↔ IsLinearIwasawaExponent K n p q b

/-- The pairing `Σ_w f_w Σ_k a_{w,k} (n - 1 - 2k)` with twice the half sum of positive roots of
`∏_{w ∣ p} GL_n(K_w)`, `f_w` the residue degree of `w`. -/
def rhoPairing (a : Exponents K n p) : ℤ :=
  ∑ w, ∑ k : Fin n, (inertiaDegree w : ℤ) * a w k * ((n : ℤ) - 1 - 2 * (k : ℤ))

/-- The normalized Satake transform on `G₀(ℚ_p)`, for the measure giving the unipotent integral
points volume one: the coset `t u K₀` contributes at the exponent of `t` with the weight
`δ^{1/2}(t) = p^{-rhoPairing/4}`. -/
def unitarySatake (I : UnitaryIwasawaExponents c)
    (f : LevelHecke.LevelHeckeAlgebra ℚ (unitaryLevel c)) : Exponents K n p →₀ ℂ :=
  f.1.sum fun q z => Finsupp.single (I.exponent q)
    ((z : ℂ) * (Real.sqrt (Real.sqrt (p : ℝ)) : ℂ) ^ (-rhoPairing (I.exponent q)))

/-- The normalized Satake transform on `∏_{w ∣ p} GL_n(K_w)`: the coset `t u K'` contributes at
the exponent of `t` with the weight `δ^{1/2}(t) = p^{-rhoPairing/2}`. -/
def linearSatake (I : LinearIwasawaExponents K n p)
    (φ : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p)) : Exponents K n p →₀ ℂ :=
  φ.1.sum fun q z => Finsupp.single (I.exponent q)
    ((z : ℂ) * (Real.sqrt (p : ℝ) : ℂ) ^ (-rhoPairing (I.exponent q)))

variable (E) in
/-- The norm on exponents, `(N b)_{w,k} = b_{w,k} - b_{w̄, n-1-k}`: the exponent of
`d θ(d)⁻¹` for `d = diag(p^{b_{w,k}})`. -/
def normExponents (b : Exponents K n p) : Exponents K n p :=
  fun w k => b w k - b (placeConj (E := E) (rationalPrimePlace p) w) (Fin.rev k)

/-- **Spherical base change from `∏_{w ∣ p} GL_n(K_w)` to `G₀(ℚ_p)`**, characterized by the
norm pushforward of normalized Satake transforms. -/
structure UnitarySphericalBaseChange where
  unitaryIwasawa : UnitaryIwasawaExponents c
  linearIwasawa : LinearIwasawaExponents K n p
  hom : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p) →ₐ[ℚ]
    LevelHecke.LevelHeckeAlgebra ℚ (unitaryLevel c)
  satake_eq : ∀ φ, unitarySatake c unitaryIwasawa (hom φ) =
    (linearSatake linearIwasawa φ).mapDomain (normExponents E)

end Satake

section Matching

variable {D : CentralSimpleUnitaryData E K A n}
variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

/-- **Stable base change matching** of a spherical function `f` on `G₀(ℚ_p)` and a spherical
function `φ` on `∏_{w ∣ p} GL_n(K_w)`, at every semisimple `γ ∈ G₀(ℚ_p)`. For Haar measures
giving the two hyperspecial subgroups volume one and centralizer measures associated with a
common reference volume at `γ`, the stable orbital integral of `f` at `γ` (one representative
of each conjugacy class in the stable class, each with the Kottwitz sign of its centralizer)
equals the stable twisted orbital integral of `φ` (one representative of each `θ`-twisted
class whose norm is stably conjugate to `γ`, each with the Kottwitz sign of its twisted
centralizer); the integrals converge, and the stable orbital integral of `f` vanishes when
`γ` is not a norm. -/
def UnitaryStableMatching (f : LevelHecke.LevelHeckeAlgebra ℚ (unitaryLevel c))
    (φ : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p)) : Prop :=
  let G := UnitaryPoints p D
  let H := LinearPoints K n p
  let idG := MonoidHom.id G
  let fC := complexHeckeFunction f
  let phiC := complexHeckeFunction φ
  ∀ gamma : G, IsUnitarySemisimple gamma →
    let Xs : Set G := {x | IsUnitaryStablyConjugate gamma x}
    let Ys : Set H := {x | IsUnitaryNormOf c gamma x}
    Nonempty (ConjugacyRepresentatives idG Xs) ∧
    Nonempty (ConjugacyRepresentatives (chartTwist c) Ys) ∧
    ∀ (rF : ConjugacyRepresentatives idG Xs) (rU : ConjugacyRepresentatives (chartTwist c) Ys)
      (mF : Measure G) (mU : Measure H),
      mF.IsHaarMeasure → mU.IsHaarMeasure → mF.IsMulRightInvariant → mU.IsMulRightInvariant →
      mF (unitaryLevel c : Set G) = 1 → mU (linearLevel K n p : Set H) = 1 →
      ∀ (oF : RegularOrbitalMeasures idG mF Xs) (oU : RegularOrbitalMeasures (chartTwist c) mU Ys)
        (V : UnitaryTangentVolume gamma)
        (Q : QuasiSplitCentralizer p)
        (IF : ∀ i, CentralizerModelOn (unitaryCentralizerOn D (rF.rep i : G)))
        (IU : ∀ i, CentralizerModelOn (linearCentralizerOn c (rU.rep i : H)))
        (innerF : ∀ i, Q.action.IsEtaleInnerForm (IF i).group)
        (innerU : ∀ i, Q.action.IsEtaleInnerForm (IU i).group),
        (∀ i, V.AssociatedUnitaryHaar (rF.rep i : G) (oF.centralizer (rF.rep i))) →
        (∀ i, V.AssociatedLinearHaar c (rU.rep i : H) (oU.centralizer (rU.rep i))) →
        let SO := rF.signedOrbitalIntegral oF
          (fun i => centralizerSign Q (IF i).group (innerF i)) fC
        let STO := rU.signedOrbitalIntegral oU
          (fun i => centralizerSign Q (IU i).group (innerU i)) phiC
        (∀ i, Integrable (twistedOrbitFunction idG (rF.rep i : G) fC)
          (oF.quotient (rF.rep i))) ∧
        (∀ i, Integrable (twistedOrbitFunction (chartTwist c) (rU.rep i : H) phiC)
          (oU.quotient (rU.rep i))) ∧
        SO = STO ∧ ((¬ ∃ delta, IsUnitaryNormOf c gamma delta) → SO = 0)

end Matching

/-- **The stable base change fundamental lemma for the spherical Hecke algebra of the unitary
group** (Clozel 1990, Theorem 1.1 at regular elements and §7 at the others; Labesse 1990),
in the form used by Clozel's descent. For every central simple CM datum, every rational prime
`p` unramified in the CM field, every standard unramified chart `c` at `p`, every spherical
base change `B` from `∏_{w ∣ p} GL_n(K_w)` to `G₀(ℚ_p)` and every `φ` in the spherical Hecke
algebra of `∏_{w ∣ p} GL_n(K_w)`, `B.hom φ` and `φ` match at every semisimple element of
`G₀(ℚ_p)`. Not proved here. -/
def UnitarySphericalFundamentalLemma : Prop :=
  ∀ (E K A : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    (n : ℕ) (D : CentralSimpleUnitaryData E K A n) (p : ℕ) [Fact p.Prime]
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n),
    IsUnramifiedAt (rationalPrimePlace p) K →
    ∀ (B : UnitarySphericalBaseChange c)
      (φ : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p)),
      UnitaryStableMatching c (B.hom φ) φ

/-- **Existence of the spherical base change from `∏_{w ∣ p} GL_n(K_w)` to `G₀(ℚ_p)`.** For
every central simple CM datum, every rational prime `p` unramified in the CM field and every
standard unramified chart `c` at `p`, a `UnitarySphericalBaseChange c` exists. In the standard
antidiagonal chart, `p` is a uniformizer at every place `w ∣ p`, the diagonal powers of `p`
and the upper unipotent matrices of `G₀(ℚ_p)` give the Iwasawa decomposition at the
hyperspecial subgroup `unitaryLevel c`, and those of `∏_{w ∣ p} GL_n(K_w)` give it at
`∏_{w ∣ p} GL_n(O_w)`; so both exponent functions exist. The homomorphism is the composite of
the Satake isomorphism of `∏_{w ∣ p} GL_n(K_w)`, the map induced by the additive map
`normExponents`, which commutes with the relative Weyl group of `G₀`, and the inverse of the
Satake isomorphism of `G₀(ℚ_p)` (Cartier 1979, §4.2, Theorem 4.1; the base change
homomorphism of Clozel 1990, §1, and Kottwitz 1986, introduction). It maps rational functions to rational functions because the pairing with the
roots doubles under the norm (`rhoPairing (normExponents E b) = 2 * rhoPairing b`), so the
weights `p^{-rhoPairing/4}` and `p^{-rhoPairing/2}` cancel and the identity of Satake
transforms is an identity of rational sums over cosets. Not proved here. -/
def UnitarySphericalBaseChangeExistence : Prop :=
  ∀ (E K A : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    (n : ℕ) (D : CentralSimpleUnitaryData E K A n) (p : ℕ) [Fact p.Prime]
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n),
    IsUnramifiedAt (rationalPrimePlace p) K →
    Nonempty (UnitarySphericalBaseChange c)

/-- **The fundamental lemma for unit elements of the unitary group** (Kottwitz 1986). For
every central simple CM datum, every rational prime `p` unramified in the CM field and every
standard unramified chart `c` at `p`, the characteristic functions of `unitaryLevel c` and of
`∏_{w ∣ p} GL_n(O_w)` (the units of the two spherical Hecke algebras) match at every
semisimple element of `G₀(ℚ_p)`. It follows from `UnitarySphericalFundamentalLemma` together
with `UnitarySphericalBaseChangeExistence`, as the case `φ = 1`, because `B.hom` is a
homomorphism of algebras and sends `1` to `1`. Not proved here. -/
def UnitaryUnitFundamentalLemma : Prop :=
  ∀ (E K A : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    (n : ℕ) (D : CentralSimpleUnitaryData E K A n) (p : ℕ) [Fact p.Prime]
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n),
    IsUnramifiedAt (rationalPrimePlace p) K →
    UnitaryStableMatching c 1 1

end Langlands.Shimura.UnitaryFundamentalLemma
