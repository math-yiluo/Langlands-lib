import Langlands.Covering.BrylinskiDeligne.DualGroup
import Langlands.KTheory.ArchimedeanHilbertSymbol
import Langlands.KTheory.HilbertPowerQuotient
import Langlands.Weil.Archimedean

/-! # Weissman's L-group of a Brylinski–Deligne cover over `ℝ` and over `ℂ`

Over `ℝ` the degree is `1` or `2`, the divisors of the order of the real roots of unity.
The construction uses `realHilbertSymbol` and the real Weil group coordinate
`z j^b ↦ (-1)^b |z|²` to form the extension of Gan–Gao §5.2. Gan–Gao's convention over
`ℂ` gives degree `1`. For every positive degree this module applies their formulas with
the trivial `complexHilbertSymbol`. The quotient `ℂˣ/ℂˣⁿ` is trivial, so the canonical
splitting over the kernel of the quotient map gives a section on all of `ℂˣ`.

The construction follows `gan-gao-2018-langlands-weissman-program` §3.1 (printed p. 204)
and §5.2 (printed pp. 213–215). The Weil coordinates use
`tate-1979-number-theoretic-background` §1.4.3 (printed p. 6). The Hilbert symbols use
`moore-1968-group-extensions` §3 (printed pp. 170–172).
-/

noncomputable section

universe v

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
  Langlands.GaloisCohomology Langlands.Weil.Archimedean
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

section Real

/-- The abelian coordinate `z j^b ↦ (-1)^b |z|²` followed by the quotient to `ℝˣ/ℝˣⁿ`. -/
def realWeilPowerClass (n : ℕ) : RealWeil →* UnitsModPow ℝ n :=
  (QuotientGroup.mk' (unitsPow ℝ n)).comp RealWeil.abelianCoordinate.toMonoidHom

theorem realWeilPowerClass_apply (n : ℕ) (w : RealWeil) :
    realWeilPowerClass n w = QuotientGroup.mk' (unitsPow ℝ n) (RealWeil.abelianCoordinate w) :=
  rfl

/-- The abelian coordinate maps onto `ℝˣ`. A positive `x` is the image of `√x`, and a
negative `x` is the image of `√|x| j`. -/
theorem realWeil_abelianCoordinate_surjective :
    Function.Surjective RealWeil.abelianCoordinate := by
  intro x
  have hs : ((Real.sqrt |(x : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact abs_pos.mpr x.ne_zero
  let z : ComplexWeil := Units.mk0 _ hs
  have hz : (complexNorm z : ℝ) = |(x : ℝ)| := by
    change Complex.normSq ((Real.sqrt |(x : ℝ)| : ℝ) : ℂ) = _
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (abs_nonneg _)]
  by_cases hneg : (x : ℝ) < 0
  · refine ⟨RealWeil.ofComplex z * RealWeil.j, ?_⟩
    rw [map_mul, RealWeil.abelianCoordinate_ofComplex, RealWeil.abelianCoordinate_j]
    apply Units.ext
    rw [Units.val_mul, hz, Units.val_neg, Units.val_one, abs_of_neg hneg, mul_neg_one, neg_neg]
  · refine ⟨RealWeil.ofComplex z, ?_⟩
    rw [RealWeil.abelianCoordinate_ofComplex]
    exact Units.ext (hz.trans (abs_of_nonneg (not_lt.mp hneg)))

/-- Every class in `ℝˣ/ℝˣⁿ` comes from the real Weil group. -/
theorem realWeilPowerClass_surjective (n : ℕ) : Function.Surjective (realWeilPowerClass n) :=
  (QuotientGroup.mk'_surjective (unitsPow ℝ n)).comp realWeil_abelianCoordinate_surjective

variable (n : ℕ) (hn : n = 1 ∨ n = 2) (ε : rootsOfUnity n ℝ →* ℂˣ)

/-- The `n`-th real Hilbert symbol on `ℝˣ/ℝˣⁿ`, with values in `ℂˣ` through `ε`. -/
def realLGroupPairing : UnitsModPow ℝ n →* UnitsModPow ℝ n →* ℂˣ :=
  (MonoidHom.compHom ε).comp
    (KTheory.pairingOnUnitPowerQuotient n (KTheory.realHilbertSymbol n hn))

/-- On the classes of two units the pairing is `ε` of their real Hilbert symbol. -/
theorem realLGroupPairing_mk (a b : ℝˣ) :
    realLGroupPairing n hn ε (a : UnitsModPow ℝ n) (b : UnitsModPow ℝ n) =
      ε (KTheory.realHilbertSymbol n hn a b) :=
  rfl

private theorem realDegreeNeZero {m : ℕ} (hm : m = 1 ∨ m = 2) : NeZero m :=
  ⟨by rcases hm with h | h <;> simp [h]⟩

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom G.X.hom]
  {P : SplitPinning G} {Q : WeylInvariantQuadraticForm P} {E : Type v} [Group E]
  (𝔈 : LatticeDatum P Q E)

/-- The group of Weissman's L-group extension of the degree-`n` cover attached to the lattice
datum `𝔈` over `ℝ` (Gan–Gao §5.2). -/
abbrev RealLGroup : Type _ :=
  letI := realDegreeNeZero hn
  LGroup 𝔈 n (realLGroupPairing n hn ε) (dualCentreCharacter Q n) (realWeilPowerClass n)

/-- Weissman's L-group extension `1 → G∨(ℂ) → ᴸG → W_ℝ → 1` over `ℝ`. It pushes out the
fundamental extension built with the real Hilbert symbol along the inclusion of the
characters of `Y_{Q,n}/Y^sc_{Q,n}` into the centre of the dual group, then pulls back along
`W_ℝ → ℝˣ/ℝˣⁿ`. -/
def realLGroupExtension :
    letI := realDegreeNeZero hn
    GroupExtension (DualGroupPoints Q n) (RealLGroup n hn ε 𝔈) RealWeil :=
  letI := realDegreeNeZero hn
  lGroupExtension 𝔈 n (realLGroupPairing n hn ε) (dualCentreCharacter Q n)
    (realWeilPowerClass n)

/-- The canonical splitting of the real L-group extension over the kernel of
`W_ℝ → ℝˣ/ℝˣⁿ`. -/
def realLGroupKerSplitting : (realWeilPowerClass n).ker →* RealLGroup n hn ε 𝔈 :=
  letI := realDegreeNeZero hn
  lGroupKerSplitting 𝔈 n (realLGroupPairing n hn ε) (dualCentreCharacter Q n)
    (realWeilPowerClass n)

@[simp] theorem realLGroupExtension_rightHom_kerSplitting (w : (realWeilPowerClass n).ker) :
    (realLGroupExtension n hn ε 𝔈).rightHom (realLGroupKerSplitting n hn ε 𝔈 w) = w :=
  rfl

end Real

section Complex

/-- The complex Weil group `ℂˣ` mapped to `ℂˣ/ℂˣⁿ` by the quotient map. -/
def complexWeilPowerClass (n : ℕ) : ComplexWeil →* UnitsModPow ℂ n :=
  QuotientGroup.mk' (unitsPow ℂ n)

/-- Every nonzero complex number is an `n`-th power for positive `n`, so the map from the
complex Weil group to `ℂˣ/ℂˣⁿ` has the whole group as kernel. -/
theorem complexWeilPowerClass_ker (n : ℕ) [NeZero n] : (complexWeilPowerClass n).ker = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  rw [MonoidHom.mem_ker, complexWeilPowerClass, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, mem_unitsPow]
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) (Nat.pos_of_ne_zero (NeZero.ne n))
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact z.ne_zero (by rw [← hw, zero_pow (NeZero.ne n)])
  exact ⟨Units.mk0 w hw0, Units.ext (by simp [hw])⟩

variable (n : ℕ) [NeZero n] (ε : rootsOfUnity n ℂ →* ℂˣ)

/-- The trivial `n`-th complex Hilbert symbol on `ℂˣ/ℂˣⁿ`, with values in `ℂˣ` through `ε`. -/
def complexLGroupPairing : UnitsModPow ℂ n →* UnitsModPow ℂ n →* ℂˣ :=
  (MonoidHom.compHom ε).comp
    (KTheory.pairingOnUnitPowerQuotient n (KTheory.complexHilbertSymbol n))

/-- The complex pairing is trivial. -/
theorem complexLGroupPairing_apply (a b : UnitsModPow ℂ n) :
    complexLGroupPairing n ε a b = 1 := by
  induction a using QuotientGroup.induction_on with
  | H a =>
    induction b using QuotientGroup.induction_on with
    | H b =>
      simp [complexLGroupPairing]

variable {G : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom G.X.hom]
  {P : SplitPinning G} {Q : WeylInvariantQuadraticForm P} {E : Type v} [Group E]
  (𝔈 : LatticeDatum P Q E)

/-- The L-group of the lattice datum `𝔈` over `ℂ`, formed using Gan–Gao's formulas
with the trivial Hilbert symbol. -/
abbrev ComplexLGroup : Type _ :=
  LGroup 𝔈 n (complexLGroupPairing n ε) (dualCentreCharacter Q n) (complexWeilPowerClass n)

/-- The L-group extension `1 → G∨(ℂ) → ᴸG → W_ℂ → 1` over `ℂ`, built by the construction of
Gan–Gao §5.2 with the trivial Hilbert symbol. -/
def complexLGroupExtension :
    GroupExtension (DualGroupPoints Q n) (ComplexLGroup n ε 𝔈) ComplexWeil :=
  lGroupExtension 𝔈 n (complexLGroupPairing n ε) (dualCentreCharacter Q n)
    (complexWeilPowerClass n)

/-- The canonical splitting over the kernel of `W_ℂ → ℂˣ/ℂˣⁿ`. -/
def complexLGroupKerSplitting : (complexWeilPowerClass n).ker →* ComplexLGroup n ε 𝔈 :=
  lGroupKerSplitting 𝔈 n (complexLGroupPairing n ε) (dualCentreCharacter Q n)
    (complexWeilPowerClass n)

/-- Since the kernel of `W_ℂ → ℂˣ/ℂˣⁿ` is all of `W_ℂ`, the complex L-group extension splits. -/
def complexLGroupSplitting : ComplexWeil →* ComplexLGroup n ε 𝔈 :=
  (complexLGroupKerSplitting n ε 𝔈).comp <|
    (MonoidHom.id ComplexWeil).codRestrict _ fun z => by
      rw [complexWeilPowerClass_ker]
      exact Subgroup.mem_top z

@[simp] theorem complexLGroupExtension_rightHom_splitting (z : ComplexWeil) :
    (complexLGroupExtension n ε 𝔈).rightHom (complexLGroupSplitting n ε 𝔈 z) = z :=
  rfl

end Complex

end Langlands.Covering.BrylinskiDeligne
