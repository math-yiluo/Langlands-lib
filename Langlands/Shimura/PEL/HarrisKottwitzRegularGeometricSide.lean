import Langlands.Shimura.PEL.HarrisKottwitzCentralizerFiniteTransport
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerProductMeasure
import Langlands.Shimura.PEL.HarrisKottwitzGeometricConjugateTransporter
import Langlands.Shimura.PEL.HarrisKottwitzRegularPointCount
import Langlands.TraceFormula.SingleOrbitGeometricTrace

/-! # The regular geometric side for the Harris division algebra -/

noncomputable section

open NumberField MeasureTheory
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzReal
open Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.PEL.KottwitzPointCount
open scoped Langlands.Shimura.KottwitzLocal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "s" => D.rationalInvolution
local notation "Gℚ" => (s).similitudes
local notation "Gℝ" => (s).Points ℝ
local notation "Gf" => (s).FiniteAdelicPoints
local notation "G₁" => normOne s
local notation "H" => QuotientPoints s
local notation "γr" γ:max => (s).diagonalPoints ℝ γ
local notation "γf" γ:max => (s).finiteAdelicDiagonal γ
local notation "C₁" γ:max => twistedCentralizer (MonoidHom.id G₁) (normalized s (γr γ))
local notation "Cf" γ:max => twistedCentralizer (MonoidHom.id Gf) (γf γ)
local notation "B" γ:max => (s).similitudeCentralizerAlgebra γ
local notation "τ" γ:max => (s).similitudeCentralizerInvolution γ

/-- Local geometric conjugacy to a rational element at the real place and
at every finite place. -/
def HasStableLocalComponents (γ : Gℚ) (x : Gℝ) (y : Gf) : Prop :=
  KottwitzReal.IsStablyConjugate D (γr γ) x ∧
    ∀ v : Langlands.Global.FinitePlace ℚ,
      IsConj ((s).diagonalPoints (AlgebraicClosure (FiniteCompletion ℚ v)) γ)
        ((s).pointsMap (IsScalarTower.toAlgHom ℚ (FiniteCompletion ℚ v) _)
          ((s).finiteLocalMap v y))

/-- Adelic classes in the stable class of a real-elliptic regular rational
point are met by rational points in that stable class. -/
def RegularAdelicClassesMetStatement : Prop :=
  D.IsDivision →
    ∀ (γ₀ : Gℚ), IsRegularRational D γ₀ → PEL.KottwitzPointCount.IsElliptic D γ₀ →
      ∀ (x : Gℝ) (y : Gf), HasStableLocalComponents D γ₀ x y →
        ∃ γ : Gℚ, (s).IsGeometricallyConjugate γ₀ γ ∧ IsConj (γr γ) x ∧ IsConj (γf γ) y

/-- The geometrically conjugate classes of regular rational points. -/
def RegularRationalStableClass : Type :=
  Quotient (α := {γ : Gℚ // IsRegularRational D γ})
    { r := fun γ η => (s).IsGeometricallyConjugate γ.val η.val
      iseqv := ⟨fun _ => IsConj.refl _, fun h => h.symm, fun h h' => h.trans h'⟩ }

/-- A rational representative of a regular stable class. -/
def RegularRationalStableClass.representative (a : RegularRationalStableClass D) :
    {γ : Gℚ // IsRegularRational D γ} :=
  Quotient.out a

/-- Ordinary conjugacy in the real and finite adelic groups within a fixed
rational stable class. -/
def RegularAdelicClass (a : RegularRationalStableClass D) : Type :=
  Quotient (α := {z : Gℝ × Gf // HasStableLocalComponents D a.representative.val z.1 z.2})
    { r := fun x y => IsConj x.val.1 y.val.1 ∧ IsConj x.val.2 y.val.2
      iseqv := ⟨fun _ => ⟨IsConj.refl _, IsConj.refl _⟩,
        fun h => ⟨h.1.symm, h.2.symm⟩, fun h h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩⟩ }

/-- A rational lift of an adelic class, lying in the given rational stable class. -/
def RegularAdelicLift (a : RegularRationalStableClass D) (b : RegularAdelicClass D a) : Type :=
  let z : {z : Gℝ × Gf // HasStableLocalComponents D a.representative.val z.1 z.2} := Quotient.out b
  {γ : Gℚ // (s).IsGeometricallyConjugate a.representative.val γ ∧
    IsConj (γr γ) z.val.1 ∧ IsConj (γf γ) z.val.2}

section Covolume

variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- In the regular division case, centralizer covolumes agree under the
specified real and finite normalizations. In the real-elliptic case the
covolume factors as the real centralizer mass times the finite covolume. -/
def RegularCentralizerCovolumeStatement : Prop :=
  D.IsDivision →
    (∀ (γ η : Gℚ), IsRegularRational D γ → IsRegularRational D η →
      KottwitzReal.IsStablyConjugate D (γr γ) (γr η) →
      ∀ (x : Gf) (hx : twistedConj (MonoidHom.id Gf) x (γf γ) = γf η)
        {c : ℝ} (μ : Measure G₁)
        (O : OrbitalMeasures D C μ (γr γ) c)
        (O' : OrbitalMeasures D C μ (γr η) c)
        (μ₁ : @Measure (C₁ γ) Subtype.instMeasurableSpace)
        (μ₁' : @Measure (C₁ η) Subtype.instMeasurableSpace),
      (∀ U, μ₁ U = O.centralizer U) → (∀ U, μ₁' U = O'.centralizer U) →
      ∀ (μf : Measure (Cf γ)) [μf.IsHaarMeasure] [SFinite μf]
        (ν : Measure (LeftQuotient (rationalCentralizer s γ)))
        (ν' : Measure (LeftQuotient (rationalCentralizer s η))),
      IsCompatible (rationalCentralizer s γ) (realFiniteCentralizerMeasure (σ := s) γ μ₁ μf)
        Measure.count ν →
      IsCompatible (rationalCentralizer s η) (realFiniteCentralizerMeasure (σ := s) η μ₁'
        (μf.map (centralizerConjOfEq x (γf γ) (γf η) hx))) Measure.count ν' →
        ν Set.univ = ν' Set.univ) ∧
    (∀ (γ : Gℚ), IsRegularRational D γ → PEL.KottwitzPointCount.IsElliptic D γ →
      letI : MeasurableSpace (C₁ γ) := Subtype.instMeasurableSpace
      ∀ (μ₁ : Measure (C₁ γ)) [μ₁.IsHaarMeasure]
        (μf : Measure (Cf γ)) [μf.IsHaarMeasure],
      let μC := realFiniteCentralizerMeasure (σ := s) γ μ₁ μf
      ∀ [μC.IsMulRightInvariant] (ν : Measure (LeftQuotient (rationalCentralizer s γ)))
        (Q : FiniteCentralizerQuotient ((s).similitudeCentralizerInvolution γ)
          (μf.map ((s).similitudeCentralizerPointsContinuousEquiv γ (FiniteAdeles ℚ)).symm)),
      IsCompatible (rationalCentralizer s γ) μC Measure.count ν →
        ν Set.univ = μ₁ Set.univ * Q.measure Set.univ)

end Covolume

/-- One real slice Haar and one finite product Haar on the reference torus of a
regular stable class, with compatible quotient measures for the rational diagonals.
The finite quotient is used in the real-elliptic case. -/
structure RegularStableCentralizerMeasures (a : RegularRationalStableClass D)
    (p : ℕ) [Fact p.Prime] where
  reference : Gℚ
  sameClass : (s).IsGeometricallyConjugate a.representative.val reference
  real : Measure (τ reference).realSlice
  [realHaar : real.IsHaarMeasure]
  finite : FiniteCentralizerHaar (τ reference) p
  rational : Measure (LeftQuotient (τ reference).rationalSliceSubgroup)
  rationalCompatible :
    IsCompatible (τ reference).rationalSliceSubgroup
      (sliceProductMeasure (τ reference) real finite.product) Measure.count rational
  finiteQuotient : PEL.KottwitzPointCount.IsElliptic D reference →
    FiniteCentralizerQuotient (τ reference) finite.product

section CountNormalization

variable {p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  {T : TestDatum.{0, 0, 0, 0} c θ nfun j}

private local instance (F : PadicField.{0} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

/-- Take the rational entry of a triple as reference and use its finite Haar and
its counting-normalized finite quotient in the geometric normalization. -/
def RegularStableCentralizerMeasures.ofTriple
    {a : RegularRationalStableClass D} {t : KottwitzTriple D p T.extension.field.Carrier}
    {μaway : Measure ((s).PrimeToPoints p)}
    {μp : letI := T.extension.localData.topology
      Measure T.ExtensionPoints}
    (I : RegularTripleOrbitalData T t μaway μp)
    (ha : (s).IsGeometricallyConjugate a.representative.val t.rational)
    (μreal : Measure (τ t.rational).realSlice) [μreal.IsHaarMeasure]
    (ν : Measure (LeftQuotient (τ t.rational).rationalSliceSubgroup))
    (hν : IsCompatible (τ t.rational).rationalSliceSubgroup
      (sliceProductMeasure (τ t.rational) μreal I.finite.product) Measure.count ν) :
    RegularStableCentralizerMeasures D a p where
  reference := t.rational
  sameClass := ha
  real := μreal
  finite := I.finite
  rational := ν
  rationalCompatible := hν
  finiteQuotient := fun _ => I.finiteQuotient

end CountNormalization

/-- A rational conjugator whose restriction identifies the two centralizer
algebras with their involutions. -/
structure RegularCentralizerTransport (γ η : Gℚ) where
  conjugator : Aˣ
  conjugates : (s).underlyingUnit η =
    conjugator * (s).underlyingUnit γ * conjugator⁻¹
  intertwines : ∀ b : B γ,
    let e := (s).similitudeCentralizerConj γ η conjugator conjugates
    e ((τ γ) b) = (τ η) (e b)

/-- Extend the rational conjugator to both factors of the adelic slice, then
identify the target slice with the actual centralizer of the lift. -/
def RegularCentralizerTransport.adelicEquiv {γ η : Gℚ}
    (e : RegularCentralizerTransport D γ η) : (τ γ).SlicePoints ≃ₜ* centralizer s η :=
  (similitudeAdelicSliceEquiv (τ γ) (τ η)
    ((s).similitudeCentralizerConj γ η e.conjugator e.conjugates) e.intertwines).trans
      (centralizerSliceProductEquiv s η)

/-- The two compatible quotient measures for a lift whose centralizer Haar
is the transported product from the reference torus. -/
structure RegularGeometricOrbitalData {a : RegularRationalStableClass D}
    {p : ℕ} [Fact p.Prime] (M : RegularStableCentralizerMeasures D a p)
    (μH : Measure H) (γ : Gℚ) where
  transport : RegularCentralizerTransport D M.reference γ
  measures : TwistedGeometricMeasures (rationalSubgroup s)
    (MonoidHom.id H) (rationalPoint s γ) μH
  centralizer_eq : measures.centralizer =
    (sliceProductMeasure (τ M.reference) M.real M.finite.product).map
      transport.adelicEquiv

/-- The regular-support geometric sum at the level-one ambient product Haar,
grouped by rational stable class and then by ordinary adelic conjugacy.
All the lifts of a stable class use the reference torus covolume, which in
the real-elliptic case factors into its real slice mass and finite covolume. -/
def HarrisKottwitzRegularGeometricSideStatement : Prop :=
  D.IsDivision →
    ∀ (p : ℕ) [Fact p.Prime] (U : CompactOpenLevel (MulOpposite Gf))
      (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (μH : Measure H)
      (fInf : Gℝ → ℂ) (φ : Gf → ℂ) (S : GeometricSide s μH fInf φ)
      (q₀ : ℕ) [Fact q₀.Prime]
      (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
      (w : FinitePlacesAbove K (rationalPrimePlace q₀)),
    IsProductHaar s μ₁ (CompactOpenLevel.inverseOpposite U).subgroup μH →
    HasRegularFiniteSupportAt D q₀ cq w φ →
    let Index := Σ a : RegularRationalStableClass D, RegularAdelicClass D a
    let Lifts := ∀ i : Index, RegularAdelicLift D i.1 i.2
    Nonempty Lifts ∧
      ∀ M : ∀ a : RegularRationalStableClass D, RegularStableCentralizerMeasures D a p,
        (∀ a (h : PEL.KottwitzPointCount.IsElliptic D (M a).reference),
          (M a).rational Set.univ =
            (M a).real Set.univ * ((M a).finiteQuotient h).measure Set.univ) ∧
        ∀ r : Lifts,
          let Measures := ∀ i : Index, RegularGeometricOrbitalData D (M i.1) μH (r i).val
          Nonempty Measures ∧
            ∀ m : Measures,
              (∀ i, (m i).measures.rational Set.univ = (M i.1).rational Set.univ) ∧
              let term := fun i : Index =>
                (relativeHasseMultiplicity D (M i.1).reference : ℂ) *
                  (m i).measures.term (orbitTest s fInf φ (r i).val)
              (Function.support term).Finite ∧ S.value = ∑ᶠ i, term i

end Langlands.Shimura.KottwitzGlobal
