import Langlands.Shimura.Unitary.KottwitzSplitChartRegularParts

/-! # Extracting ordinary orbital identities from stable matching at a split chart -/

noncomputable section

open NumberField MeasureTheory
open scoped BigOperators

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual BaseChange TraceFormula
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.QuotientIntegration

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

/-- A chosen point supplies the single representative when every point in the set is
twisted conjugate to it. -/
def ConjugacyRepresentatives.ofSingleClass {G : Type*} [Group G]
    {twist : G →* G} {X : Set G}
    (x : X) (h : ∀ y : X, IsTwistedConjugate ⊤ twist (x : G) (y : G)) :
    ConjugacyRepresentatives twist X where
  count := 1
  rep _ := x
  covers y := ⟨0, h y⟩
  distinct i k _ := Subsingleton.elim i k

/-- The empty family represents the twisted conjugacy classes in an empty set. -/
def ConjugacyRepresentatives.ofIsEmpty {G : Type*} [Group G] {twist : G →* G} {X : Set G}
    [IsEmpty X] : ConjugacyRepresentatives twist X where
  count := 0
  rep i := i.elim0
  covers := isEmptyElim
  distinct i := i.elim0

private theorem cancel_common_splitRank_sign {q r s : ℤ} {a b : ℂ}
    (h : (-1 : ℂ) ^ (q - r) * a = (-1 : ℂ) ^ (q - s) * b) :
    a = (-1 : ℂ) ^ (r - s) * b := by
  have hne : (-1 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ (zpow_ne_zero (q - r) hne)
  rw [← mul_assoc, ← zpow_add₀ hne, show q - r + (r - s) = q - s by ring]
  exact h

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ} {D : TestDatum.{u, v, w, uU} c θ nfun j}

private local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

/-- For singleton stable and norm classes, stable matching implies the signed ordinary and
twisted orbital identity and integrability for the supplied normalized profiles. -/
theorem orbitalIdentity_of_stableOrbitalMatchingAt
    (B : SphericalBaseChange hΦ D) {gamma : LocalPoints σ (rationalPrimePlace p)}
    (hmatch : StableOrbitalMatchingAt B gamma) (hss : IsSemisimple D.geometric gamma)
    (hF : StableClassIsConjugacyClassAt gamma) (hU : NormFibreIsTwistedClassAt D gamma) :
    letI := D.extension.localData.topology
    letI := D.extension.localData.valuativeRel
    letI := D.extension.localData.localField
    letI := D.extensionAlgebra
    letI := D.extensionScalarTower
    let G := LocalPoints σ (rationalPrimePlace p)
    let idG := MonoidHom.id G
    let X : Set G := {x | IsStablyConjugate gamma x}
    let Y : Set D.ExtensionPoints := {delta | D.IsNormOf gamma delta}
    let f := complexHeckeFunction B.fj
    let phi := complexHeckeFunction D.phi
    ∀ (x : X) (delta : Y) (mF : Measure G) (mU : Measure D.ExtensionPoints),
      mF.IsHaarMeasure → mU.IsHaarMeasure → mF.IsMulRightInvariant → mU.IsMulRightInvariant →
      mF (c.level : Set G) = 1 → mU (D.extensionSubgroup : Set D.ExtensionPoints) = 1 →
      ∀ (oF : RegularOrbitalMeasures idG mF X) (oU : RegularOrbitalMeasures D.twist mU Y)
        (V : CentralizerTangentVolume gamma) (Q : QuasiSplitCentralizer p)
        (IF : CentralizerModel (p := p) (AlgHom.id (BaseField p) (BaseField p)) (x : G))
        (IU : CentralizerModel (p := p) D.extensionFrobenius (delta : D.ExtensionPoints)),
        Q.action.IsEtaleInnerForm IF.group → Q.action.IsEtaleInnerForm IU.group →
        V.AssociatedOrdinaryHaar (x : G) (oF.centralizer x) →
        V.AssociatedTwistedHaar D (delta : D.ExtensionPoints) (oU.centralizer delta) →
        Integrable (twistedOrbitFunction idG (x : G) f) (oF.quotient x) ∧
        Integrable (twistedOrbitFunction D.twist (delta : D.ExtensionPoints) phi)
          (oU.quotient delta) ∧
        twistedOrbitalIntegral idG (x : G) (oF.quotient x) f =
          (-1 : ℂ) ^ (((GroupScheme.splitRank IF.group).toNat : ℤ) -
            (GroupScheme.splitRank IU.group).toNat) *
            twistedOrbitalIntegral D.twist (delta : D.ExtensionPoints) (oU.quotient delta) phi := by
  let := D.extension.localData.topology
  let := D.extension.localData.valuativeRel
  let := D.extension.localData.localField
  let := D.extensionAlgebra
  have := D.extensionScalarTower
  dsimp only
  intro x delta mF mU hmF hmU hrF hrU hlevF hlevU oF oU V Q IF IU innerF innerU hassF hassU
  let rF := ConjugacyRepresentatives.ofSingleClass x (fun y => hF x y x.2 y.2)
  let rU := ConjugacyRepresentatives.ofSingleClass delta (fun y => hU delta y delta.2 y.2)
  obtain ⟨intF, intU, hEq, -⟩ :=
    (hmatch hss).2.2 rF rU mF mU hmF hmU hrF hrU hlevF hlevU oF oU V Q
      (fun _ => IF) (fun _ => IU) (fun _ => innerF) (fun _ => innerU)
      (fun _ => hassF) (fun _ => hassU)
  have iF : Fin rF.count := (0 : Fin 1)
  have iU : Fin rU.count := (0 : Fin 1)
  have : Subsingleton (Fin rF.count) := inferInstanceAs (Subsingleton (Fin 1))
  have : Subsingleton (Fin rU.count) := inferInstanceAs (Subsingleton (Fin 1))
  simp only [ConjugacyRepresentatives.signedOrbitalIntegral] at hEq
  rw [Fintype.sum_subsingleton _ iF, Fintype.sum_subsingleton _ iU] at hEq
  exact ⟨intF iF, intU iU,
    cancel_common_splitRank_sign (q := (GroupScheme.splitRank Q.group).toNat) hEq⟩

/-- At an empty norm fibre, stable matching forces the ordinary orbital integral of the
sole conjugacy class to vanish and gives integrability for the supplied normalized profile. -/
theorem orbitalVanishing_of_stableOrbitalMatchingAt
    (B : SphericalBaseChange hΦ D) {gamma : LocalPoints σ (rationalPrimePlace p)}
    (hmatch : StableOrbitalMatchingAt B gamma) (hss : IsSemisimple D.geometric gamma)
    (hF : StableClassIsConjugacyClassAt gamma)
    (hnorm : ¬ ∃ delta : D.ExtensionPoints, D.IsNormOf gamma delta) :
    letI := D.extension.localData.topology
    letI := D.extension.localData.valuativeRel
    letI := D.extension.localData.localField
    let G := LocalPoints σ (rationalPrimePlace p)
    let idG := MonoidHom.id G
    let X : Set G := {x | IsStablyConjugate gamma x}
    let f := complexHeckeFunction B.fj
    ∀ (x : X) (mF : Measure G) (mU : Measure D.ExtensionPoints),
      mF.IsHaarMeasure → mU.IsHaarMeasure → mF.IsMulRightInvariant → mU.IsMulRightInvariant →
      mF (c.level : Set G) = 1 → mU (D.extensionSubgroup : Set D.ExtensionPoints) = 1 →
      ∀ (oF : RegularOrbitalMeasures idG mF X)
        (V : CentralizerTangentVolume gamma) (Q : QuasiSplitCentralizer p)
        (IF : CentralizerModel (p := p) (AlgHom.id (BaseField p) (BaseField p)) (x : G)),
        Q.action.IsEtaleInnerForm IF.group →
        V.AssociatedOrdinaryHaar (x : G) (oF.centralizer x) →
        Integrable (twistedOrbitFunction idG (x : G) f) (oF.quotient x) ∧
        twistedOrbitalIntegral idG (x : G) (oF.quotient x) f = 0 := by
  let := D.extension.localData.topology
  let := D.extension.localData.valuativeRel
  let := D.extension.localData.localField
  let := D.extensionAlgebra
  have := D.extensionScalarTower
  dsimp only
  intro x mF mU hmF hmU hrF hrU hlevF hlevU oF V Q IF innerF hassF
  let Y : Set D.ExtensionPoints := {delta | D.IsNormOf gamma delta}
  have : IsEmpty Y := ⟨fun y => hnorm ⟨y.1, y.2⟩⟩
  let rF := ConjugacyRepresentatives.ofSingleClass x (fun y => hF x y x.2 y.2)
  let rU : ConjugacyRepresentatives D.twist Y := ConjugacyRepresentatives.ofIsEmpty
  let oU : RegularOrbitalMeasures D.twist mU Y :=
    { centralizer := isEmptyElim
      quotient := isEmptyElim
      haar := isEmptyElim
      rightInvariant := isEmptyElim
      compatible := isEmptyElim }
  obtain ⟨intF, -, -, hz⟩ :=
    (hmatch hss).2.2 rF rU mF mU hmF hmU hrF hrU hlevF hlevU oF oU V Q
      (fun _ => IF) (fun k => k.elim0) (fun _ => innerF) (fun k => k.elim0)
      (fun _ => hassF) (fun k => k.elim0)
  have iF : Fin rF.count := (0 : Fin 1)
  have : Subsingleton (Fin rF.count) := inferInstanceAs (Subsingleton (Fin 1))
  refine ⟨intF iF, ?_⟩
  have hzero := hz hnorm
  simp only [ConjugacyRepresentatives.signedOrbitalIntegral] at hzero
  rw [Fintype.sum_subsingleton _ iF] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left
    (zpow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0))

end Langlands.Shimura.KottwitzLocal
