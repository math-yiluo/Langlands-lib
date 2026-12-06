import Langlands.GroupScheme.Rational.RootReflectionAssembly
import Langlands.GroupScheme.Rational.PositiveRootInduction
import Langlands.GroupScheme.Rational.RelativeRootStandardCocharacter
import Langlands.GroupScheme.Rational.RelativeRootMultiples
import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
import Mathlib.Algebra.Group.Submonoid.Finsupp

/-! # Induction on relative roots along simple reflections -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.LinearAlgebra.RationalSpan

namespace Langlands.GroupScheme

variable {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]

namespace RelativeRootReflectionData

open RelativeRootSystem

variable (D : RelativeRootReflectionData i)

/-- **Sign symmetry of Cartan integers.** For integral reflection data on a split torus with
finitely many relative roots, `⟨α, β^∨⟩ > 0` exactly when `⟨β, α^∨⟩ > 0`. -/
theorem latticePairing_coroot_pos_iff (hT : IsSplitTorus T.toGrp)
    (hfin : (relativeRoots i).Finite) (α β : relativeRoots i) :
    0 < latticePairing T α.val (D.coroot β) ↔ 0 < latticePairing T β.val (D.coroot α) := by
  let P := D.rootPairing hT hfin
  have : P.IsCrystallographic := D.rootPairing_isCrystallographic hT hfin
  have : Finite (relativeRoots i) := hfin.to_subtype
  have key : ∀ a b : relativeRoots i,
      P.pairingIn ℤ a b = latticePairing T a.val (D.coroot b) := by
    intro a b
    have h := P.algebraMap_pairingIn ℤ a b
    have h' : P.pairing a b = (latticePairing T a.val (D.coroot b) : ℚ) := by
      change corootFunctional i (D.coroot b) (rootVector i a) = _
      rw [corootFunctional_rootVector]
    rw [h', algebraMap_int_eq, eq_intCast] at h
    exact_mod_cast h
  rw [← key, ← key]
  exact P.zero_lt_pairingIn_iff' ℤ

open Classical in
/-- Replace the reflection data at the characters of a set `A` by supplied reflections. -/
def update (A : Set (characterLattice T)) (μ : characterLattice T → cocharacterLattice T)
    (n : characterLattice T → normalizerPoints i)
    (hμ : ∀ b ∈ A, latticePairing T b (μ b) = 2)
    (hn : ∀ b ∈ A, ∀ χ, weylAction i (n b) χ = χ - latticePairing T χ (μ b) • b) :
    RelativeRootReflectionData i where
  coroot α := if α.val ∈ A then μ α.val else D.coroot α
  representative α := if α.val ∈ A then n α.val else D.representative α
  pair_self α := by
    by_cases h : α.val ∈ A
    · simp only [h, ↓reduceIte]
      exact hμ _ h
    · simp only [h, ↓reduceIte]
      exact D.pair_self α
  action α χ := by
    by_cases h : α.val ∈ A
    · simp only [h, ↓reduceIte]
      exact hn _ h χ
    · simp only [h, ↓reduceIte]
      exact D.action α χ

theorem update_coroot_of_mem {A : Set (characterLattice T)}
    {μ : characterLattice T → cocharacterLattice T} {n : characterLattice T → normalizerPoints i}
    {hμ : ∀ b ∈ A, latticePairing T b (μ b) = 2}
    {hn : ∀ b ∈ A, ∀ χ, weylAction i (n b) χ = χ - latticePairing T χ (μ b) • b}
    (α : relativeRoots i) (hα : α.val ∈ A) :
    (D.update A μ n hμ hn).coroot α = μ α.val := by
  classical
  simp only [update, hα, ↓reduceIte]

theorem update_representative_of_mem {A : Set (characterLattice T)}
    {μ : characterLattice T → cocharacterLattice T} {n : characterLattice T → normalizerPoints i}
    {hμ : ∀ b ∈ A, latticePairing T b (μ b) = 2}
    {hn : ∀ b ∈ A, ∀ χ, weylAction i (n b) χ = χ - latticePairing T χ (μ b) • b}
    (α : relativeRoots i) (hα : α.val ∈ A) :
    (D.update A μ n hμ hn).representative α = n α.val := by
  classical
  simp only [update, hα, ↓reduceIte]

open Classical in
/-- The coroot of the data at a character, and `0` off the relative roots. -/
def corootAt (b : characterLattice T) : cocharacterLattice T :=
  if h : b ∈ relativeRoots i then D.coroot ⟨b, h⟩ else 0

theorem corootAt_of_mem {b : characterLattice T} (h : b ∈ relativeRoots i) :
    D.corootAt b = D.coroot ⟨b, h⟩ := by
  classical
  simp only [corootAt, h, ↓reduceDIte]

/-- The reflection along `b` given by the data. -/
def reflect (b χ : characterLattice T) : characterLattice T :=
  χ - latticePairing T χ (D.corootAt b) • b

theorem reflect_eq_weylAction {b : characterLattice T} (h : b ∈ relativeRoots i)
    (χ : characterLattice T) :
    D.reflect b χ = weylAction i (D.representative ⟨b, h⟩) χ := by
  rw [reflect, D.action, D.corootAt_of_mem h]

theorem reflect_mem {b χ : characterLattice T} (hb : b ∈ relativeRoots i)
    (hχ : χ ∈ relativeRoots i) : D.reflect b χ ∈ relativeRoots i := by
  rw [D.reflect_eq_weylAction hb]
  exact weylAction_mapsTo_relativeRoots i _ hχ

theorem pairing_corootAt_self {b : characterLattice T} (hb : b ∈ relativeRoots i) :
    latticePairing T b (D.corootAt b) = 2 := by
  rw [D.corootAt_of_mem hb]
  exact D.pair_self ⟨b, hb⟩

theorem reflect_reflect {b : characterLattice T} (hb : b ∈ relativeRoots i)
    (χ : characterLattice T) : D.reflect b (D.reflect b χ) = χ := by
  simp only [reflect, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply,
    D.pairing_corootAt_self hb, smul_eq_mul]
  module

theorem reflect_self {b : characterLattice T} (hb : b ∈ relativeRoots i) :
    D.reflect b b = -b := by
  rw [reflect, D.pairing_corootAt_self hb, two_smul]
  abel

theorem reflect_neg (b χ : characterLattice T) : D.reflect b (-χ) = -D.reflect b χ := by
  simp only [reflect, map_neg, LinearMap.neg_apply, neg_smul]
  abel

theorem reflect_nsmul (b χ : characterLattice T) (m : ℕ) :
    D.reflect b (m • χ) = m • D.reflect b χ := by
  simp only [reflect, map_nsmul, LinearMap.smul_apply, smul_sub, smul_assoc]

theorem pairing_reflect (b χ : characterLattice T) (ν : cocharacterLattice T) :
    latticePairing T (D.reflect b χ) ν =
      latticePairing T χ ν - latticePairing T χ (D.corootAt b) * latticePairing T b ν := by
  simp only [reflect, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul]

variable (hR : HasRelativeRootSystem i) (hT : IsSplitTorus T.toGrp)
  (hfin : (relativeRoots i).Finite) {ν : cocharacterLattice T} (hν : IsGenericCocharacter i ν)

include hR hT hfin hν in
/-- The positive case of `induction_simpleRelativeRoots`. -/
private theorem induction_positive {R : characterLattice T → Prop}
    (hsimple : ∀ b ∈ simpleRelativeRoots i ν, R b)
    (hstep : ∀ b ∈ simpleRelativeRoots i ν, ∀ a ∈ relativeRoots i, R a → R (D.reflect b a)) :
    ∀ a ∈ positiveRelativeRoots i ν, (∀ c ∈ relativeRoots i, 2 • c ≠ a) → R a := by
  classical
  have hΔfin : (simpleRelativeRoots i ν).Finite :=
    (hfin.subset (positiveRelativeRoots_subset_relativeRoots i ν)).subset
      (simpleRelativeRoots_subset_positive i ν)
  let : Fintype (simpleRelativeRoots i ν) := hΔfin.fintype
  have hΔroot : ∀ d ∈ simpleRelativeRoots i ν, d ∈ relativeRoots i :=
    fun d hd => (simpleRelativeRoots_subset_positive i ν hd).1
  have hΔpos : ∀ d ∈ simpleRelativeRoots i ν, 0 < latticePairing T d ν :=
    fun d hd => (simpleRelativeRoots_subset_positive i ν hd).2
  -- coefficients of a positive root
  have hcoeff : ∀ a ∈ positiveRelativeRoots i ν, ∃ n : simpleRelativeRoots i ν → ℕ,
      a = ∑ d, n d • (d : characterLattice T) := by
    intro a ha
    have hmem := positiveRelativeRoots_subset_closure_simpleRelativeRoots i ν ha
    exact AddSubmonoid.mem_closure_iff_of_fintype.mp hmem
  have hlin := hR.linearIndependent_simpleRelativeRoots i ν hT hν
  intro a ha
  generalize hN : (latticePairing T a ν).toNat = N
  induction N using Nat.strong_induction_on generalizing a with
  | h N ih =>
  intro hnd
  by_cases hs : a ∈ simpleRelativeRoots i ν
  · exact hsimple a hs
  obtain ⟨n, hn⟩ := hcoeff a ha
  -- a simple root pairing positively with the coroot of `a`
  have hpos : ∃ c ∈ simpleRelativeRoots i ν, 0 < latticePairing T c (D.corootAt a) := by
    by_contra hcon
    push Not at hcon
    have h2 := D.pairing_corootAt_self ha.1
    set μa := D.corootAt a with hμa
    rw [hn, map_sum, LinearMap.sum_apply] at h2
    have hle : ∑ d : simpleRelativeRoots i ν,
        latticePairing T (n d • (d : characterLattice T)) μa ≤ 0 := by
      apply Finset.sum_nonpos
      intro d _
      rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hcon d d.2)
    omega
  obtain ⟨c, hc, hcpos⟩ := hpos
  have hcr := hΔroot c hc
  have hm : 0 < latticePairing T a (D.corootAt c) := by
    rw [D.corootAt_of_mem hcr]
    rw [D.corootAt_of_mem ha.1] at hcpos
    exact (D.latticePairing_coroot_pos_iff hT hfin ⟨a, ha.1⟩ ⟨c, hcr⟩).mpr hcpos
  set a' := D.reflect c a with ha'
  have ha'r : a' ∈ relativeRoots i := D.reflect_mem hcr ha.1
  have hpair' : latticePairing T a' ν =
      latticePairing T a ν - latticePairing T a (D.corootAt c) * latticePairing T c ν :=
    D.pairing_reflect c a ν
  -- `a'` is positive
  have ha'pos : 0 < latticePairing T a' ν := by
    rcases lt_or_gt_of_ne (hν a' ha'r) with hneg | hp
    · exfalso
      have hna' : -a' ∈ positiveRelativeRoots i ν :=
        ⟨hR.neg_mem_relativeRoots i hT ha'r, by rw [map_neg, LinearMap.neg_apply]; omega⟩
      obtain ⟨m, hmn⟩ := hcoeff (-a') hna'
      set M := latticePairing T a (D.corootAt c)
      have hsum : a + -a' = M • c := by
        rw [ha', reflect]
        abel
      -- compare coefficients
      have hzero := Fintype.linearIndependent_iff.mp hlin
        (fun d => ((n d + m d : ℕ) : ℚ) - if d = ⟨c, hc⟩ then (M : ℚ) else 0) (by
          have h1 : toRat (a + -a') = toRat (M • c) := congrArg toRat hsum
          rw [hn, hmn, map_add, map_sum, map_sum, map_zsmul] at h1
          simp only [sub_smul, Finset.sum_sub_distrib, Nat.cast_add, add_smul,
            Finset.sum_add_distrib, Nat.cast_smul_eq_nsmul, map_nsmul] at h1 ⊢
          rw [h1]
          simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte, Int.cast_smul_eq_zsmul, sub_self])
      have hnd0 : ∀ d, d ≠ ⟨c, hc⟩ → n d = 0 := by
        intro d hd
        have := hzero d
        simp only [hd, ↓reduceIte, sub_zero] at this
        have h' : ((n d + m d : ℕ) : ℚ) = 0 := this
        have : n d + m d = 0 := by exact_mod_cast h'
        omega
      have haeq : a = n ⟨c, hc⟩ • c := by
        rw [hn, Finset.sum_eq_single ⟨c, hc⟩ (fun d _ hd => by rw [hnd0 d hd, zero_smul])
          (fun h => absurd (Finset.mem_univ _) h)]
      have hne : n ⟨c, hc⟩ ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at haeq
        exact ha.1.1 haeq
      rcases hR.eq_one_or_two_of_nsmul_mem hcr (haeq ▸ ha.1) with h1 | h2
      · rw [h1, one_smul] at haeq
        exact hs (haeq ▸ hc)
      · exact hnd c hcr (by rw [haeq, h2])
    · exact hp
  -- `a'` is not divisible
  have hnd' : ∀ e ∈ relativeRoots i, 2 • e ≠ a' := by
    intro e he heq
    apply hnd (D.reflect c e) (D.reflect_mem hcr he)
    rw [← D.reflect_nsmul, heq, ha', D.reflect_reflect hcr]
  have hlt : (latticePairing T a' ν).toNat < N := by
    have := hΔpos c hc
    have hmul : 0 < latticePairing T a (D.corootAt c) * latticePairing T c ν :=
      mul_pos hm this
    omega
  have hRa' := ih _ hlt a' ⟨ha'r, ha'pos⟩ rfl hnd'
  have := hstep c hc a' ha'r hRa'
  rwa [ha', D.reflect_reflect hcr] at this

include hR hT hfin hν in
/-- **Simple-reflection induction.** Let `D` be integral reflection data for a split torus with
finitely many relative roots and a relative root system, and let `ν` be generic. A predicate
holding on the simple relative roots of `ν` and preserved by the reflections of `D` along
them holds on every nondivisible relative root. -/
theorem induction_simpleRelativeRoots {Q : characterLattice T → Prop}
    (hsimple : ∀ b ∈ simpleRelativeRoots i ν, Q b)
    (hstep : ∀ b ∈ simpleRelativeRoots i ν, ∀ a ∈ relativeRoots i, Q a → Q (D.reflect b a)) :
    ∀ a ∈ relativeRoots i, (∀ c ∈ relativeRoots i, 2 • c ≠ a) → Q a := by
  intro a ha hnd
  rcases lt_or_gt_of_ne (hν a ha) with hneg | hp
  · have hna : -a ∈ positiveRelativeRoots i ν :=
      ⟨hR.neg_mem_relativeRoots i hT ha, by rw [map_neg, LinearMap.neg_apply]; omega⟩
    have h := D.induction_positive hR hT hfin hν (R := fun χ => Q (-χ))
      (fun b hb => by
        have hbr := (simpleRelativeRoots_subset_positive i ν hb).1
        have := hstep b hb b hbr (hsimple b hb)
        rwa [D.reflect_self hbr] at this)
      (fun b hb χ hχ hQ => by
        have hbr := (simpleRelativeRoots_subset_positive i ν hb).1
        have := hstep b hb (-χ) (hR.neg_mem_relativeRoots i hT hχ) hQ
        rwa [D.reflect_neg] at this)
      (-a) hna (fun c hc heq => hnd (-c) (hR.neg_mem_relativeRoots i hT hc) (by
        rw [smul_neg, heq, neg_neg]))
    simpa only [neg_neg] using h
  · exact D.induction_positive hR hT hfin hν hsimple hstep a ⟨ha, hp⟩ hnd

end RelativeRootReflectionData

end Langlands.GroupScheme
