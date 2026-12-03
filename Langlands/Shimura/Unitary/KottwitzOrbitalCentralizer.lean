import Langlands.GroupScheme.AffineWeilRestriction
import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.GroupScheme.RelativeInnerForm
import Langlands.Shimura.Unitary.KottwitzLocalTestDatum
import Langlands.TraceFormula.TwistedOrbital

/-! # The centralizers in Kottwitz's stable orbital matching -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Opposite
open MeasureTheory
open scoped BigOperators ENNReal TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual TraceFormula

/-- The Borel measurable structure for the point groups in the orbital integrals. -/
scoped instance pointsMeasurableSpace {A : Type w} [Ring A] [Algebra ℚ A]
    (ρ : AlgebraInvolution ℚ A) (S : Type*) [CommRing S] [Algebra ℚ S]
    [TopologicalSpace S] : MeasurableSpace (ρ.Points S) :=
  borel _

scoped instance points_borelSpace {A : Type w} [Ring A] [Algebra ℚ A]
    (ρ : AlgebraInvolution ℚ A) (S : Type*) [CommRing S] [Algebra ℚ S]
    [TopologicalSpace S] : BorelSpace (ρ.Points S) :=
  ⟨rfl⟩

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

abbrev GeometricPoints (σ : SecondKindInvolution E K A) (p : ℕ) [Fact p.Prime] :=
  σ.rationalInvolution.Points (PadicAlgCl p)

/-- The embedding of base points into the geometric group. -/
def baseGeometricPoints : LocalPoints σ (rationalPrimePlace p) →* GeometricPoints σ p :=
  σ.rationalInvolution.pointsMap (baseEmbedding p)

/-- Semisimplicity is diagonalizability in the geometric matrix charts. -/
def IsSemisimple (C : GeometricChart c θ) (gamma : LocalPoints σ (rationalPrimePlace p)) : Prop :=
  ∃ g : GeometricPoints σ p, ∀ i (k l : Fin n), k ≠ l →
    pointMatrices C (AlgHom.id ℚ _) (g⁻¹ * baseGeometricPoints gamma * g) i k l = 0

/-- Stable conjugacy of semisimple elements in the Harris similitude group,
whose geometric semisimple centralizers are connected. -/
def IsStablyConjugate (gamma gamma' : LocalPoints σ (rationalPrimePlace p)) : Prop :=
  ∃ g : GeometricPoints σ p, g⁻¹ * baseGeometricPoints gamma' * g = baseGeometricPoints gamma

namespace TestDatum

variable (D : TestDatum.{u, v, w, uU} c θ nfun j)

/-- The embedding of extension points into the geometric group. -/
def extensionGeometricPoints : D.ExtensionPoints →* GeometricPoints σ p :=
  σ.rationalInvolution.pointsMap (D.extension.embedding.restrictScalars ℚ)

/-- Association with the stable class of the ordered arithmetic norm. -/
def IsNormOf (gamma : LocalPoints σ (rationalPrimePlace p)) (delta : D.ExtensionPoints) : Prop :=
  ∃ g : GeometricPoints σ p,
    g⁻¹ * D.extensionGeometricPoints (D.norm delta) * g = baseGeometricPoints gamma

/-- The extension is an algebra over the base field of the chart. -/
abbrev extensionAlgebra : Algebra (BaseField p) D.extension.field.Carrier :=
  D.extension.baseMap.toRingHom.toAlgebra

/-- The extension algebra is compatible with the original rational coefficients. -/
theorem extensionScalarTower :
    letI := D.extensionAlgebra
    IsScalarTower ℚ (BaseField p) D.extension.field.Carrier := by
  let := D.extensionAlgebra
  exact IsScalarTower.of_algebraMap_eq' D.extension.baseMap.comp_algebraMap.symm

/-- Arithmetic coefficient Frobenius viewed over the chart's base field. -/
def extensionFrobenius :
    letI := D.extensionAlgebra
    D.extension.field.Carrier →ₐ[BaseField p] D.extension.field.Carrier := by
  letI := D.extensionAlgebra
  exact { D.extension.frobenius.toRingHom with
    commutes' := fun x => D.extension.frobenius.commutes (baseFieldEquiv p x) }

end TestDatum

section Centralizer

variable {S : Type*} [Field S] [Algebra ℚ S]
variable [Algebra (BaseField p) S] [IsScalarTower ℚ (BaseField p) S]
variable (τ : S →ₐ[BaseField p] S)
variable (x : σ.rationalInvolution.Points S)

/-- The centralizer on an affine test algebra `R` over the base field. The
ordinary centralizer uses the base field itself and the identity twist. -/
def centralizerOn (R : CommAlgCat (CommRingCat.of (BaseField p))) :
    Subgroup (σ.rationalInvolution.Points (S ⊗[BaseField p] R)) :=
  twistedCentralizer
    (σ.rationalInvolution.pointsMap
      ((Algebra.TensorProduct.map τ (AlgHom.id (BaseField p) R)).restrictScalars ℚ))
    (σ.rationalInvolution.pointsMap
      ((Algebra.TensorProduct.includeLeft : S →ₐ[BaseField p] S ⊗[BaseField p] R).restrictScalars ℚ) x)

/-- A connected reductive model of the centralizer over the base field,
specified on all affine tests with natural restriction. -/
structure CentralizerModel where
  group : GroupScheme (Spec (CommRingCat.of (BaseField p)))
  affine : IsAffine group.X.left
  reductive : GroupScheme.IsConnectedReductive group
  points : ∀ R : CommAlgCat (CommRingCat.of (BaseField p)),
    group.affinePoints R ≃* centralizerOn τ x R
  naturality : ∀ {R R' : CommAlgCat (CommRingCat.of (BaseField p))} (f : R ⟶ R')
    (z : group.affinePoints R),
    (points R' ((algSpec (CommRingCat.of (BaseField p))).map f.op ≫ z)).val =
      σ.rationalInvolution.pointsMap
        ((Algebra.TensorProduct.map (AlgHom.id (BaseField p) S) f.hom).restrictScalars ℚ)
        (points R z).val

end Centralizer

/-- A quasi-split group over the base field equipped with its adjoint action. -/
structure QuasiSplitCentralizer (p : ℕ) [Fact p.Prime] where
  group : GroupScheme (Spec (CommRingCat.of (BaseField p)))
  quasiSplit : GroupScheme.IsQuasiSplit group
  adjoint : GroupScheme (Spec (CommRingCat.of (BaseField p)))
  quotient : group ⟶ adjoint
  quotient_spec : GroupScheme.RelativeRoot.IsFppfQuotient (GroupScheme.center group) quotient
  action : GroupScheme.AutomorphicAction adjoint group
  action_spec : action.restrict quotient = GroupScheme.AutomorphicAction.conjugation (𝟙 group)

/-- Kottwitz's sign of a connected reductive centralizer over the base field,
using its quasi-split inner form. -/
def centralizerSign (Q : QuasiSplitCentralizer p)
    (I : GroupScheme (Spec (CommRingCat.of (BaseField p))))
    (_inner : Q.action.IsEtaleInnerForm I) : ℂ :=
  (-1 : ℂ) ^ (((GroupScheme.splitRank Q.group).toNat : ℤ) - (GroupScheme.splitRank I).toNat)

section Tangent

variable {S : Type*} [Field S] [Algebra ℚ S]

local notation "Coordinates" S => (S ⊗[ℚ] A) × S

/-- The first coordinate is the infinitesimal unit and the second is the
infinitesimal multiplier. These equations are the centralizer equations over
the dual numbers at the identity. -/
def IsCentralizerTangent (τ : S →ₐ[ℚ] S) (x : σ.rationalInvolution.Points S)
    (z : Coordinates S) : Prop :=
  z.1 + σ.rationalInvolution.baseChange S z.1 = algebraMap S (S ⊗[ℚ] A) z.2 ∧
    (x.1.1 : S ⊗[ℚ] A) * AlgebraInvolution.changeCoefficients τ z.1 =
      z.1 * (x.1.1 : S ⊗[ℚ] A) ∧ τ z.2 = z.2

/-- The tangent map of projection through the chosen embedding of the
coefficient field, followed by conjugation by `g⁻¹`. -/
def transportTangent (e : S →ₐ[ℚ] PadicAlgCl p) (g : GeometricPoints σ p)
    (z : Coordinates S) : Coordinates (PadicAlgCl p) :=
  (((g⁻¹).1.1 : PadicAlgCl p ⊗[ℚ] A) * AlgebraInvolution.changeCoefficients e z.1 *
    (g.1.1 : PadicAlgCl p ⊗[ℚ] A), e z.2)

/-- The Cayley chart normalized to have the identity derivative at zero.
Writing `Y = X - b/2`, its unit part is
`(1 + b/2) (1 + Y/2) (1 - Y/2)⁻¹` and its multiplier is `(1 + b/2)^2`. -/
def IsCayleyPoint (z : Coordinates S) (g : σ.rationalInvolution.Points S) : Prop :=
  let y := z.1 - algebraMap S (S ⊗[ℚ] A) (z.2 / 2)
  let halfY := (2 : S)⁻¹ • y
  IsUnit (1 - halfY) ∧
    (g.1.1 : S ⊗[ℚ] A) * (1 - halfY) = (1 + z.2 / 2) • (1 + halfY) ∧
    (g.1.2 : S) = (1 + z.2 / 2) ^ 2

variable [Algebra (BaseField p) S] [IsScalarTower ℚ (BaseField p) S]
variable {d : ℕ}

/-- A basis over the base field of the ordinary or twisted centralizer
tangent space, specified by unique expansion of every tangent vector. -/
def IsCentralizerTangentBasis (τ : S →ₐ[ℚ] S) (x : σ.rationalInvolution.Points S)
    (b : Fin d → Coordinates S) : Prop :=
  (∀ i, IsCentralizerTangent τ x (b i)) ∧
    ∀ z, IsCentralizerTangent τ x z → ∃! a : Fin d → BaseField p, z = ∑ i, a i • b i

/-- The image in the actual centralizer of the coordinate box
`(p^m O_F)^d` in the chosen tangent basis. -/
def cayleyBox (twist : σ.rationalInvolution.Points S →* σ.rationalInvolution.Points S)
    (x : σ.rationalInvolution.Points S)
    (b : Fin d → Coordinates S) (m : ℕ) :
    Set (twistedCentralizer twist x) :=
  {g | ∃ a : Fin d → (rationalPrimePlace p).adicCompletionIntegers ℚ,
    IsCayleyPoint (∑ i, ((p : BaseField p) ^ m * (a i : BaseField p)) • b i) g.val}

end Tangent

/-- A base-field tangent basis at the reference element, with the positive
scale of the associated system of Haar measures. -/
structure CentralizerTangentVolume (gamma : LocalPoints σ (rationalPrimePlace p)) where
  dimension : ℕ
  basis : Fin dimension → (BaseField p ⊗[ℚ] A) × BaseField p
  basis_spec : IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ (BaseField p)) gamma basis
  scale : NNReal
  scale_pos : 0 < scale

/-- Normalize a centralizer Haar measure using the volume of a determinant-one
tangent basis on sufficiently small Cayley boxes. -/
private def associatedHaar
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

/-- Haar measure on the ordinary point centralizer normalized by the
reference volume, transported by stable conjugacy. -/
def CentralizerTangentVolume.AssociatedOrdinaryHaar
    {gamma : LocalPoints σ (rationalPrimePlace p)} (V : CentralizerTangentVolume gamma)
    (x : LocalPoints σ (rationalPrimePlace p))
    (mH : Measure (twistedCentralizer (MonoidHom.id _) x)) : Prop :=
  associatedHaar V (MonoidHom.id _) (AlgHom.id ℚ _) (baseEmbedding p) x
    (baseGeometricPoints x) mH

/-- Haar measure on the arithmetic Frobenius twisted point centralizer
normalized by the reference volume through the ordered norm of `x`. -/
def CentralizerTangentVolume.AssociatedTwistedHaar
    {gamma : LocalPoints σ (rationalPrimePlace p)} (V : CentralizerTangentVolume gamma)
    (D : TestDatum.{u, v, w, uU} c θ nfun j) (x : D.ExtensionPoints)
    (mH : letI := D.extension.localData.topology
      Measure (twistedCentralizer D.twist x)) : Prop :=
  letI := D.extension.localData.topology
  letI := D.extensionAlgebra
  letI := D.extensionScalarTower
  associatedHaar V D.twist (D.extension.frobenius.toAlgHom.restrictScalars ℚ)
    (D.extension.embedding.restrictScalars ℚ) x (D.extensionGeometricPoints (D.norm x)) mH

end Langlands.Shimura.KottwitzLocal
