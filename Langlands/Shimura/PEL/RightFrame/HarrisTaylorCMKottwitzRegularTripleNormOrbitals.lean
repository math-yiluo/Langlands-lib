import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularTripleFibres
import Langlands.Shimura.Unitary.KottwitzOrbitalMeasuresAtRepresentatives

/-! # The prescribed twisted orbital measures of a regular triple fibre -/

noncomputable section

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzDual
open Langlands.Shimura.KottwitzGlobal Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace localPointsMeasurableSpace localPointsBorelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ K A] [Module.Finite ℚ A] {n p : ℕ} [Fact p.Prime]
  {D : CentralSimpleUnitaryData E K A n}

local notation "σ" => D.rationalInvolution

variable {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  (T : TestDatum.{0, 0, 0, 0} c θ nfun j)

private local instance (F : PadicField.{0} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

/-- In a fixed rational stable and ordinary away fibre, the actual twisted
entries are representatives of the norm classes. The compatible orbital
measures on the norm locus may be chosen to extend the triple measures. -/
abbrev RegularTripleNormOrbitalsStatement : Prop :=
  D.IsDivision →
  ∀ (t₀ : KottwitzTriple D p T.extension.field.Carrier)
    (hγ : IsRegularRational D t₀.rational),
    IsElliptic D t₀.rational → t₀.HasMatchingAwayComponents →
    letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    let Y : Set T.ExtensionPoints :=
      {δ | T.IsNormOf ((σ).diagonalPoints (BaseField p) t₀.rational) δ}
    let Fibre := {t : frobeniusRegularEllipticClasses T // regularTripleFibreMap T t =
      (regularRationalClass t₀.rational hγ, ConjClasses.mk t₀.away)}
    let δ (t : Fibre) : T.ExtensionPoints := t.val.val.out.val.delta
    let s (t : Fibre) : ({δ t} : Set T.ExtensionPoints) := ⟨δ t, Set.mem_singleton _⟩
    ∀ (r : ConjugacyRepresentatives T.twist Y)
      (μaway : Measure ((σ).PrimeToPoints p)) (μext : Measure T.ExtensionPoints)
      [μext.IsMulLeftInvariant]
      (I : ∀ t : Fibre, RegularTripleOrbitalData T t.val.val.out.val μaway μext),
    ∃ (e : Fin r.count ≃ Fibre) (hn : ∀ t : Fibre, δ t ∈ Y)
      (covers : ∀ x : Y, ∃ i : Fin r.count, IsTwistedConjugate ⊤ T.twist (δ (e i)) x.val)
      (distinct : ∀ i k : Fin r.count, IsTwistedConjugate ⊤ T.twist (δ (e i)) (δ (e k)) → i = k),
      let r' : ConjugacyRepresentatives T.twist Y :=
        ⟨r.count, fun i => ⟨δ (e i), hn (e i)⟩, covers, distinct⟩
      ∃ o : RegularOrbitalMeasures T.twist μext Y,
        (∀ i, o.centralizer (r'.rep i) = (I (e i)).atP.centralizer (s (e i))) ∧
        (∀ i, o.quotient (r'.rep i) = (I (e i)).atP.quotient (s (e i)))

set_option maxHeartbeats 650000 in
theorem regularTripleNormOrbitals : RegularTripleNormOrbitalsStatement T := by
  classical
  intro hD t₀ hγ hEll hAway
  dsimp only
  intro r μaway μext hμext I
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  let Y : Set T.ExtensionPoints :=
    {δ | T.IsNormOf ((σ).diagonalPoints (BaseField p) t₀.rational) δ}
  let Fibre := {t : frobeniusRegularEllipticClasses T // regularTripleFibreMap T t =
    (regularRationalClass t₀.rational hγ, ConjClasses.mk t₀.away)}
  let δ (t : Fibre) : T.ExtensionPoints := t.val.val.out.val.delta
  let s (t : Fibre) : ({δ t} : Set T.ExtensionPoints) := ⟨δ t, Set.mem_singleton _⟩
  obtain ⟨f, hf⟩ := regularTripleFibreEquivalence T hD t₀ hγ hEll hAway r
  have hn (t : Fibre) : δ t ∈ Y := by
    have ht := ((regularTripleFibreMap_eq_iff T t.val).mp t.prop).1
    have hp : IsConj ((σ).diagonalPoints (PadicAlgCl p) t₀.rational)
        ((σ).diagonalPoints (PadicAlgCl p) t.val.val.out.val.rational) :=
      AlgebraInvolution.IsGeometricallyConjugate.overField ht.symm
    obtain ⟨g, hg⟩ := isConj_iff.mp hp
    obtain ⟨u, hu, _⟩ := (I t).atPEquiv_spec
    rw [baseGeometricPoints, (σ).pointsMap_diagonalPoints] at hu
    change T.IsNormOf ((σ).diagonalPoints (BaseField p) t₀.rational) (δ t)
    refine ⟨u * g, ?_⟩
    rw [baseGeometricPoints, (σ).pointsMap_diagonalPoints, ← hu, ← hg]
    group
  have hrep (i : Fin r.count) :
      IsTwistedConjugate ⊤ T.twist (r.rep i : T.ExtensionPoints) (δ (f.symm i)) := by
    simpa only [Equiv.apply_symm_apply] using hf (f.symm i)
  let r' : ConjugacyRepresentatives T.twist Y :=
    { count := r.count
      rep := fun i => ⟨δ (f.symm i), hn (f.symm i)⟩
      covers := fun x => by
        obtain ⟨i, hi⟩ := r.covers x
        exact ⟨i, IsTwistedConjugate.trans (IsTwistedConjugate.symm (hrep i)) hi⟩
      distinct := fun i k h => r.distinct i k
        (IsTwistedConjugate.trans (hrep i)
          (IsTwistedConjugate.trans h (IsTwistedConjugate.symm (hrep k)))) }
  obtain ⟨o, hoC, hoQ⟩ := orbitalMeasuresAtRepresentatives (μ := μext) r'
    (fun i => (I (f.symm i)).atP.centralizer (s (f.symm i)))
    (fun i => (I (f.symm i)).atP.quotient (s (f.symm i)))
    (fun i => (I (f.symm i)).atP.haar (s (f.symm i)))
    (fun i => (I (f.symm i)).atP.rightInvariant (s (f.symm i)))
    (fun i => (I (f.symm i)).atP.compatible (s (f.symm i)))
  exact ⟨f.symm, hn, r'.covers, r'.distinct, o, hoC, hoQ⟩

end Langlands.Shimura.PEL.KottwitzPointCount
