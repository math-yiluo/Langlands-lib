import Langlands.Shimura.Unitary.KottwitzStableOrbitalMatching

/-! # The stable base change fundamental lemma on unitary similitude charts

The statement of the stable base change fundamental lemma (Clozel 1990, Theorem 1.1 and §7;
Labesse 1990; the unit case Kottwitz 1986) for the unitary similitude group of an unramified
chart at a rational prime `p` and an unramified extension of `ℚ_p` of arbitrary degree `l`,
for the whole spherical Hecke algebra of the extension, together with its unit case and the
form `KottwitzTestFunctionMatchingStatement` that Kottwitz's point counting consumes. Nothing
is proved here. See `KottwitzSphericalFundamentalLemma.md`.
-/

noncomputable section

open NumberField MeasureTheory
open scoped BigOperators ENNReal TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual BaseChange TraceFormula

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}

local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

/-- The base change of an unramified chart to an unramified extension of `ℚ_p` of degree
`l`: the extension with its arithmetic Frobenius, the identification of the chart over
`ℚ̄_p`, and the hyperspecial subgroups over `ℤ_p` and over the integers of the extension,
both cut out by integrality in the chart and compact open. -/
structure UnramifiedExtensionDatum (c : UnramifiedChart σ (rationalPrimePlace p) n)
    (θ : ℂ →+* PadicAlgCl p) (l : ℕ) where
  cmUnramified : IsUnramifiedAt (rationalPrimePlace p) K
  geometric : GeometricChart c θ
  extension : FrobeniusExtension.{uU} p l
  baseOpen : IsOpen (c.level : Set (LocalPoints σ (rationalPrimePlace p)))
  baseCompact : IsCompact (c.level : Set (LocalPoints σ (rationalPrimePlace p)))
  extensionOpen :
    letI := extension.localData.topology
    IsOpen (integralLevel geometric (extension.embedding.restrictScalars ℚ) :
      Set (σ.rationalInvolution.Points extension.field.Carrier))
  extensionCompact :
    letI := extension.localData.topology
    IsCompact (integralLevel geometric (extension.embedding.restrictScalars ℚ) :
      Set (σ.rationalInvolution.Points extension.field.Carrier))

namespace UnramifiedExtensionDatum

variable {l : ℕ} (X : UnramifiedExtensionDatum.{u, v, w, uU} c θ l)

/-- The points of the similitude group over the extension. -/
abbrev ExtensionPoints := σ.rationalInvolution.Points X.extension.field.Carrier

/-- The hyperspecial subgroup over the integers of the extension. -/
abbrev extensionSubgroup : Subgroup X.ExtensionPoints :=
  integralLevel X.geometric (X.extension.embedding.restrictScalars ℚ)

/-- Arithmetic Frobenius acting on the points through the coefficients. -/
def twist : X.ExtensionPoints →* X.ExtensionPoints :=
  σ.rationalInvolution.pointsMap (X.extension.frobenius.toAlgHom.restrictScalars ℚ)

/-- The ordered norm `δ τ(δ) ⋯ τ^(l−1)(δ)`. -/
def norm (δ : X.ExtensionPoints) : X.ExtensionPoints :=
  ((List.range l).map fun i => X.twist^[i] δ).prod

/-- The embedding of the extension points into the points over `ℚ̄_p`. -/
def extensionGeometricPoints : X.ExtensionPoints →* GeometricPoints σ p :=
  σ.rationalInvolution.pointsMap (X.extension.embedding.restrictScalars ℚ)

/-- `γ` is a norm of `δ`: the ordered norm of `δ` is conjugate to `γ` over `ℚ̄_p`. -/
def IsNormOf (gamma : LocalPoints σ (rationalPrimePlace p)) (delta : X.ExtensionPoints) :
    Prop :=
  ∃ g : GeometricPoints σ p,
    g⁻¹ * X.extensionGeometricPoints (X.norm delta) * g = baseGeometricPoints gamma

/-- The extension as an algebra over the chart's base field. -/
abbrev extensionAlgebra : Algebra (BaseField p) X.extension.field.Carrier :=
  X.extension.baseMap.toRingHom.toAlgebra

/-- Arithmetic Frobenius as an automorphism over the chart's base field. -/
def extensionFrobenius :
    letI := X.extensionAlgebra
    X.extension.field.Carrier →ₐ[BaseField p] X.extension.field.Carrier := by
  letI := X.extensionAlgebra
  exact { X.extension.frobenius.toRingHom with
    commutes' := fun x => X.extension.frobenius.commutes (baseFieldEquiv p x) }

end UnramifiedExtensionDatum

/-- The normalization of a Haar measure on an ordinary or twisted centralizer associated with
the reference tangent volume `V` at `γ`: a tangent basis of the centralizer, carried to `ℚ̄_p`
through the coefficient embedding `e` and a conjugation taking `y` to `γ`, differs from the
reference basis by a matrix of determinant one, and small Cayley boxes in that basis have the
reference masses. This is the normalization of `CentralizerTangentVolume.AssociatedOrdinaryHaar`
and `CentralizerTangentVolume.AssociatedTwistedHaar`, for an arbitrary coefficient field. -/
def CentralizerTangentVolume.IsAssociatedHaar
    {gamma : LocalPoints σ (rationalPrimePlace p)} (V : CentralizerTangentVolume gamma)
    {S : Type*} [Field S] [Algebra ℚ S] [TopologicalSpace S]
    [Algebra (BaseField p) S] [IsScalarTower ℚ (BaseField p) S]
    (twist : σ.rationalInvolution.Points S →* σ.rationalInvolution.Points S)
    (τ : S →ₐ[ℚ] S) (e : S →ₐ[ℚ] PadicAlgCl p)
    (x : σ.rationalInvolution.Points S) (y : GeometricPoints σ p)
    (mH : Measure (twistedCentralizer twist x)) : Prop :=
  mH.IsHaarMeasure ∧ mH.IsMulRightInvariant ∧
    ∃ g : GeometricPoints σ p, g⁻¹ * y * g = baseGeometricPoints gamma ∧
      ∃ b : Fin V.dimension → (S ⊗[ℚ] A) × S, IsCentralizerTangentBasis (p := p) τ x b ∧
        (∃ M : Matrix (Fin V.dimension) (Fin V.dimension) (PadicAlgCl p),
          M.det = 1 ∧ ∀ i, transportTangent e g (b i) =
            ∑ k, M k i • transportTangent (baseEmbedding p) (1 : GeometricPoints σ p) (V.basis k)) ∧
        ∃ m₀ : ℕ, ∀ m ≥ m₀, mH (cayleyBox (p := p) twist x b m) =
          (V.scale : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (m * V.dimension)

/-- Haar measure on the Frobenius-twisted centralizer of `x` over the extension, normalized by
the reference volume at `γ` through the ordered norm of `x`. -/
def CentralizerTangentVolume.AssociatedExtensionHaar
    {gamma : LocalPoints σ (rationalPrimePlace p)} (V : CentralizerTangentVolume gamma)
    {l : ℕ} (X : UnramifiedExtensionDatum.{u, v, w, uU} c θ l) (x : X.ExtensionPoints)
    (mH : letI := X.extension.localData.topology
      Measure (twistedCentralizer X.twist x)) : Prop :=
  letI := X.extension.localData.topology
  letI := X.extensionAlgebra
  haveI : IsScalarTower ℚ (BaseField p) X.extension.field.Carrier :=
    IsScalarTower.of_algebraMap_eq' X.extension.baseMap.comp_algebraMap.symm
  V.IsAssociatedHaar X.twist (X.extension.frobenius.toAlgHom.restrictScalars ℚ)
    (X.extension.embedding.restrictScalars ℚ) x (X.extensionGeometricPoints (X.norm x)) mH

variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)

/-- Spherical base change from the extension of degree `l` to `ℚ_p`, characterized by the norm
pushforward of normalized Satake transforms: the Satake transform over the extension uses the
residue degree `l`, and the cocharacters are pushed forward by
`normCochar n (frobeniusCMPerm hΦ θ) l`, the sum of the pullbacks along the first `l` powers
(`0, …, l - 1`) of the Frobenius permutation. It is the transpose of the norm
`t̂ ↦ t̂ · Fr(t̂) ⋯ Fr^{l-1}(t̂)` on the dual torus, so the pushforward is dual to restricting an
unramified parameter of `G(ℚ_p)` to the extension of degree `l`. -/
structure UnramifiedExtensionDatum.SphericalBaseChange {l : ℕ}
    (X : UnramifiedExtensionDatum.{u, v, w, uU} c θ l) where
  baseIwasawa : IwasawaExponents hΦ X.geometric (baseEmbedding p) c.level
  extensionIwasawa : IwasawaExponents hΦ X.geometric
    (X.extension.embedding.restrictScalars ℚ) X.extensionSubgroup
  hom : LevelHecke.LevelHeckeAlgebra ℚ X.extensionSubgroup →ₐ[ℚ]
    LevelHecke.LevelHeckeAlgebra ℚ c.level
  satake_eq : ∀ f, satakeTransform hΦ X.geometric (baseEmbedding p) 1 baseIwasawa (hom f) =
    (satakeTransform hΦ X.geometric (X.extension.embedding.restrictScalars ℚ) l
      extensionIwasawa f).mapDomain (normCochar n (frobeniusCMPerm hΦ θ) l)

/-- **Stable base change matching** of a spherical function `f` on `G(ℚ_p)` and a spherical
function `φ` on `G(L)`, `L` the unramified extension of degree `l` of `X`, at every semisimple
`γ ∈ G(ℚ_p)`. For Haar measures giving the two hyperspecial subgroups volume one and
centralizer measures associated with a common reference volume at `γ`, the stable orbital
integral of `f` at `γ` (one representative of each conjugacy class in the stable class, each
with the Kottwitz sign of its centralizer) equals the stable twisted orbital integral of `φ`
(one representative of each Frobenius-twisted class whose norm is stably conjugate to `γ`, each
with the Kottwitz sign of its twisted centralizer); the integrals converge, and the stable
orbital integral of `f` vanishes when `γ` is not a norm. For `X` coming from a test datum `D`
and `f = B.fj`, `φ = D.phi`, this is the conclusion of `StableOrbitalMatchingIdentity`. -/
def UnramifiedExtensionDatum.StableMatching {l : ℕ}
    (X : UnramifiedExtensionDatum.{u, v, w, uU} c θ l)
    (f : LevelHecke.LevelHeckeAlgebra ℚ c.level)
    (φ : LevelHecke.LevelHeckeAlgebra ℚ X.extensionSubgroup) : Prop :=
  letI := X.extension.localData.topology
  letI := X.extension.localData.valuativeRel
  letI := X.extension.localData.localField
  letI := X.extensionAlgebra
  haveI : IsScalarTower ℚ (BaseField p) X.extension.field.Carrier :=
    IsScalarTower.of_algebraMap_eq' X.extension.baseMap.comp_algebraMap.symm
  let G := LocalPoints σ (rationalPrimePlace p)
  let idG := MonoidHom.id G
  let fC := complexHeckeFunction f
  let phiC := complexHeckeFunction φ
  ∀ gamma : G, IsSemisimple X.geometric gamma →
    let Xs : Set G := {x | IsStablyConjugate gamma x}
    let Ys : Set X.ExtensionPoints := {x | X.IsNormOf gamma x}
    Nonempty (ConjugacyRepresentatives idG Xs) ∧
    Nonempty (ConjugacyRepresentatives X.twist Ys) ∧
    ∀ (rF : ConjugacyRepresentatives idG Xs) (rU : ConjugacyRepresentatives X.twist Ys)
      (mF : Measure G) (mU : Measure X.ExtensionPoints),
      mF.IsHaarMeasure → mU.IsHaarMeasure → mF.IsMulRightInvariant → mU.IsMulRightInvariant →
      mF (c.level : Set G) = 1 → mU (X.extensionSubgroup : Set X.ExtensionPoints) = 1 →
      ∀ (oF : RegularOrbitalMeasures idG mF Xs) (oU : RegularOrbitalMeasures X.twist mU Ys)
        (V : CentralizerTangentVolume gamma)
        (Q : QuasiSplitCentralizer p)
        (IF : ∀ i, CentralizerModel (p := p) (AlgHom.id (BaseField p) (BaseField p))
          (rF.rep i : G))
        (IU : ∀ i, CentralizerModel (p := p) X.extensionFrobenius
          (rU.rep i : X.ExtensionPoints))
        (innerF : ∀ i, Q.action.IsEtaleInnerForm (IF i).group)
        (innerU : ∀ i, Q.action.IsEtaleInnerForm (IU i).group),
        (∀ i, V.AssociatedOrdinaryHaar (rF.rep i : G) (oF.centralizer (rF.rep i))) →
        (∀ i, V.AssociatedExtensionHaar X (rU.rep i : X.ExtensionPoints)
          (oU.centralizer (rU.rep i))) →
        let SO := rF.signedOrbitalIntegral oF
          (fun i => centralizerSign Q (IF i).group (innerF i)) fC
        let STO := rU.signedOrbitalIntegral oU
          (fun i => centralizerSign Q (IU i).group (innerU i)) phiC
        (∀ i, Integrable (twistedOrbitFunction idG (rF.rep i : G) fC)
          (oF.quotient (rF.rep i))) ∧
        (∀ i, Integrable (twistedOrbitFunction X.twist (rU.rep i : X.ExtensionPoints) phiC)
          (oU.quotient (rU.rep i))) ∧
        SO = STO ∧ ((¬ ∃ delta, X.IsNormOf gamma delta) → SO = 0)

end Langlands.Shimura.KottwitzLocal

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual

/-- **The stable base change fundamental lemma for the spherical Hecke algebra on unitary
similitude charts** (Clozel 1990, Theorem 1.1 at regular elements and §7 at the others;
Labesse 1990). For every rational prime `p` unramified in the CM field, every unramified chart
`c` at `p`, every unramified extension of `ℚ_p` of degree `l` with the base change of the chart
(`UnramifiedExtensionDatum`), every spherical base change `B` and every `φ` in the spherical
Hecke algebra over the extension, `B.hom φ` and `φ` match at every semisimple element. Not
proved here. -/
def SimilitudeSphericalFundamentalLemma : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A]
    (σ : SecondKindInvolution E K A) (n p : ℕ) [Fact p.Prime]
    (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p)
    (Φ : (E →+* ℝ) → (K →+* ℂ)) (hΦ : IsCMSection E K Φ) (l : ℕ)
    (X : UnramifiedExtensionDatum.{u, v, w, uU} c θ l) (B : X.SphericalBaseChange hΦ)
    (φ : LevelHecke.LevelHeckeAlgebra ℚ X.extensionSubgroup),
    X.StableMatching (B.hom φ) φ

/-- **The fundamental lemma for unit elements on unitary similitude charts** (Kottwitz 1986).
For every rational prime `p` unramified in the CM field, every unramified chart `c` at `p` and
every unramified extension of `ℚ_p` of degree `l` with the base change of the chart, the
characteristic functions of the two hyperspecial subgroups (the units of the two spherical
Hecke algebras) match at every semisimple element. When a spherical base change `B` of `X`
exists, this is the case `φ = 1` of `SimilitudeSphericalFundamentalLemma`, since `B.hom` sends
`1` to `1`; neither statement asserts that `B` exists. Not proved here. -/
def SimilitudeUnitFundamentalLemma : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A]
    (σ : SecondKindInvolution E K A) (n p : ℕ) [Fact p.Prime]
    (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p) (l : ℕ)
    (X : UnramifiedExtensionDatum.{u, v, w, uU} c θ l),
    X.StableMatching 1 1

/-- **Kottwitz's test functions match** (instance (a) of the fundamental lemma). For every
rational prime `p`, every unramified chart `c` at `p`, whether the unitary group is split
there or not, every test datum `D` and every spherical base change `B` of it, the identity
`StableOrbitalMatchingIdentity B` holds. Not proved here. -/
def KottwitzTestFunctionMatchingStatement : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A]
    (σ : SecondKindInvolution E K A) (n p : ℕ) [Fact p.Prime]
    (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p)
    (Φ : (E →+* ℝ) → (K →+* ℂ)) (hΦ : IsCMSection E K Φ) (nfun : (K →+* ℂ) → ℕ) (j : ℕ)
    (D : TestDatum.{u, v, w, uU} c θ nfun j) (B : SphericalBaseChange hΦ D),
    StableOrbitalMatchingIdentity B

/-- The fundamental lemma for the spherical Hecke algebra on unitary similitude charts gives
the matching of Kottwitz's test functions: a test datum `D` of degree `[k_ν : ℚ_p] · j`
defines an `UnramifiedExtensionDatum` of that degree with the same chart, extension and
levels, the four fields of a spherical base change `B` of `D` form a spherical base change of
that datum, and after this packaging `StableOrbitalMatchingIdentity B` unfolds to the
implication from `p` unramified in the CM field and `0 < j` to the matching of `B.hom D.phi`
and `D.phi` for that datum (the two Haar normalizations unfold to the same condition). The
proof is this packaging and unfolding. Not proved here. -/
def SimilitudeSphericalFundamentalLemmaImpliesKottwitz : Prop :=
  SimilitudeSphericalFundamentalLemma.{u, v, w, uU} →
    KottwitzTestFunctionMatchingStatement.{u, v, w, uU}

end Langlands.Shimura.KottwitzLocal
