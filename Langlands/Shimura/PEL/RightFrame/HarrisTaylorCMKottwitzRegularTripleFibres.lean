import Langlands.Shimura.PEL.HarrisKottwitzRegularGeometricSide
import Langlands.Shimura.PEL.HarrisKottwitzSimilitudeField
import Langlands.Shimura.Unitary.KottwitzStableOrbitalMatching
import Langlands.TraceFormula.DivisionAlgebraRationalConjugacy

/-! # The norm fibres of regular Kottwitz triples -/

noncomputable section

open NumberField
open Langlands.CentralSimple Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzDual
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.KottwitzGlobal
open Langlands.TraceFormula

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

/-- Geometric conjugacy of rational similitudes persists over every
algebraically closed field with rational coefficients. -/
theorem IsGeometricallyConjugate.overField {A L : Type*} [Ring A] [Algebra ℚ A]
    [Field L] [Algebra ℚ L] [IsAlgClosed L] {σ : AlgebraInvolution ℚ A}
    {γ η : σ.similitudes} (h : σ.IsGeometricallyConjugate γ η) :
    IsConj (σ.diagonalPoints L γ) (σ.diagonalPoints L η) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  let e : AlgebraicClosure ℚ →ₐ[ℚ] L := IsAlgClosed.lift
  refine isConj_iff.mpr ⟨σ.pointsMap e g, ?_⟩
  rw [← σ.pointsMap_diagonalPoints e γ, ← map_inv, ← (σ.pointsMap e).map_mul,
    ← (σ.pointsMap e).map_mul, hg, σ.pointsMap_diagonalPoints]

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [Algebra ℚ A] [IsScalarTower E K A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ K A] [Module.Finite ℚ A] {n : ℕ}
  {D : CentralSimpleUnitaryData E K A n}

local notation "σ" => D.rationalInvolution

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem isRegularRational_of_stableConj (hD : D.IsDivision)
    {γ η : (σ).similitudes} (hγ : IsRegularRational D γ)
    (h : (σ).IsGeometricallyConjugate γ η) : IsRegularRational D η := by
  obtain ⟨g, hg, _⟩ := D.exists_conj_commute_of_isGeometricallyConjugate hD h
  let : DivisionRing A := D.divisionRingOfIsDivision hD
  let := D.finite
  let := D.central
  have hp := reducedCharpoly_units_conj K A ((σ).underlyingUnit γ) g⁻¹
  rw [inv_inv, ← hg] at hp
  unfold IsRegularRational at hγ ⊢
  rw [hp]
  exact hγ

variable {p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  (T : TestDatum.{0, 0, 0, 0} c θ nfun j)

private local instance (F : PadicField.{0} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

local notation "Index" => frobeniusRegularEllipticClasses T
local notation "τ" => T.extension.frobenius.restrictScalars ℚ

/-- The rational stable class of a regular rational point. -/
def regularRationalClass (γ : (σ).similitudes) (hγ : IsRegularRational D γ) :
    RegularRationalStableClass D :=
  Quotient.mk _ ⟨γ, hγ⟩

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
theorem regularRationalClass_eq_iff {γ η : (σ).similitudes}
    {hγ : IsRegularRational D γ} {hη : IsRegularRational D η} :
    regularRationalClass γ hγ = regularRationalClass η hη ↔
      (σ).IsGeometricallyConjugate γ η := by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound h

/-- The two indices held fixed while grouping the twisted orbital integrals
of regular triples. -/
def regularTripleFibreMap (t : Index) :
    RegularRationalStableClass D × ConjClasses ((σ).PrimeToPoints p) :=
  (regularRationalClass t.val.out.val.rational t.property, ConjClasses.mk t.val.out.val.away)

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
theorem regularTripleFibreMap_eq_iff (t : Index) {γ : (σ).similitudes}
    {hγ : IsRegularRational D γ} {x : (σ).PrimeToPoints p} :
    regularTripleFibreMap T t = (regularRationalClass γ hγ, ConjClasses.mk x) ↔
      (σ).IsGeometricallyConjugate t.val.out.val.rational γ ∧
      IsConj t.val.out.val.away x := by
  rw [regularTripleFibreMap, Prod.mk.injEq, regularRationalClass_eq_iff,
    ConjClasses.mk_eq_mk_iff_isConj]

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
private theorem norm_of_geometricConj (t : Index) {γ : (σ).similitudes}
    (h : (σ).IsGeometricallyConjugate t.val.out.val.rational γ) :
    T.IsNormOf ((σ).diagonalPoints (BaseField p) γ) t.val.out.val.delta := by
  have hn := t.val.out.property.2.2
  rw [KottwitzTriple.HasMatchingNorm, norm_eq_testDatum_norm T] at hn
  have hr : (σ).IsGeometricallyConjugate γ t.val.out.val.rational := h.symm
  have hpg : IsConj ((σ).diagonalPoints (PadicAlgCl p) γ)
      ((σ).diagonalPoints (PadicAlgCl p) t.val.out.val.rational) :=
    AlgebraInvolution.IsGeometricallyConjugate.overField hr
  obtain ⟨g, hg⟩ := isConj_iff.mp (hpg.trans hn)
  refine ⟨g, ?_⟩
  rw [baseGeometricPoints, (σ).pointsMap_diagonalPoints]
  change g⁻¹ * (σ).pointsMap (T.extension.embedding.restrictScalars ℚ)
      (T.norm t.val.out.val.delta) * g = _
  rw [← hg]
  group

/-- Holding the rational stable class and the ordinary away class fixed
leaves one triple for each twisted conjugacy class with the required norm. -/
abbrev RegularTripleFibreEquivalenceStatement : Prop :=
  D.IsDivision →
  ∀ (t₀ : KottwitzTriple D p T.extension.field.Carrier)
    (hγ : IsRegularRational D t₀.rational),
    IsElliptic D t₀.rational → t₀.HasMatchingAwayComponents →
    ∀ r : ConjugacyRepresentatives T.twist
      {δ | T.IsNormOf ((σ).diagonalPoints (BaseField p) t₀.rational) δ},
    ∃ e : {t : Index // regularTripleFibreMap T t =
        (regularRationalClass t₀.rational hγ, ConjClasses.mk t₀.away)} ≃ Fin r.count,
      ∀ t, IsTwistedConjugate ⊤ T.twist (r.rep (e t) : T.ExtensionPoints)
        t.val.val.out.val.delta

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
theorem regularTripleFibreEquivalence : RegularTripleFibreEquivalenceStatement T := by
  classical
  intro hD t₀ hγ hEll hAway r
  let F := {t : Index // regularTripleFibreMap T t =
    (regularRationalClass t₀.rational hγ, ConjClasses.mk t₀.away)}
  let δ (t : F) : T.ExtensionPoints := t.val.val.out.val.delta
  have hn (t : F) : T.IsNormOf ((σ).diagonalPoints (BaseField p) t₀.rational) (δ t) :=
    norm_of_geometricConj T _ ((regularTripleFibreMap_eq_iff T _).mp t.property).1
  choose f hf using fun t : F => r.covers ⟨δ t, hn t⟩
  have hinj : Function.Injective f := by
    intro t u he
    have ht := (regularTripleFibreMap_eq_iff T _).mp t.property
    have hu := (regularTripleFibreMap_eq_iff T _).mp u.property
    have ht' := IsTwistedConjugate.symm (hf t)
    rw [he] at ht'
    have htu : KottwitzTriple.Equivalent τ t.val.val.out.val u.val.val.out.val :=
      ⟨ht.1.trans hu.1.symm, ht.2.trans hu.2.symm, IsTwistedConjugate.trans ht' (hf u)⟩
    exact Subtype.ext (Subtype.ext (Quotient.out_equiv_out.mp htu))
  have hsurj : Function.Surjective f := by
    intro i
    let t : KottwitzTriple D p T.extension.field.Carrier := {t₀ with delta := r.rep i}
    have hnorm : t.HasMatchingNorm τ (localDegree p θ nfun * j)
        (T.extension.embedding.restrictScalars ℚ) := by
      obtain ⟨g, hg⟩ := (r.rep i).property
      rw [baseGeometricPoints, (σ).pointsMap_diagonalPoints] at hg
      rw [KottwitzTriple.HasMatchingNorm, norm_eq_testDatum_norm T]
      exact (isConj_iff.mpr ⟨g⁻¹, hg⟩).symm
    let z : {t : KottwitzTriple D p T.extension.field.Carrier //
        t.IsEllipticTriple τ (localDegree p θ nfun * j) (T.extension.embedding.restrictScalars ℚ)} :=
      ⟨t, hEll, hAway, hnorm⟩
    let q : frobeniusEllipticClasses T := Quotient.mk _ z
    have he : Quotient.mk _ q.out = q := Quotient.out_eq q
    have hq : KottwitzTriple.Equivalent τ q.out.val t := Quotient.exact he
    let u : Index := ⟨q, isRegularRational_of_stableConj hD hγ hq.1.symm⟩
    let v : F := ⟨u, (regularTripleFibreMap_eq_iff T u).mpr ⟨hq.1, hq.2.1⟩⟩
    exact ⟨v, r.distinct _ _ (IsTwistedConjugate.trans (hf v) hq.2.2)⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

end Langlands.Shimura.PEL.KottwitzPointCount
