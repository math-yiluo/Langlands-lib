import Langlands.Endoscopy.Outer.PureTransferStatement

/-!
# A pure matching tensor from regular germs and spectral cutoffs

This file proves `Langlands.Endoscopy.Outer.PureTransferStatement`. Finite
tensor-sum transfer carries ray-independent limits from the two target
families to the source family. Comparing each ray limit with the one along the
split ray makes every leading germ identically one. Rescaled separating tests
then have orbital value one on a common small set, and truncation at one common
depth turns the three orbital functions into indicators of the small sets.
-/

noncomputable section
namespace Langlands.Endoscopy.Outer
open HarmonicAnalysis Filter
open scoped Topology

universe u v

namespace Germs

variable {R : Type v} {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- Finite tensor-sum transfer carries ray-independent limits from the two
target families to the source family. -/
theorem stableLimit_of_transfers {A : Germs R X} {B : Germs R Y} {C : Germs R Z}
    {ray : R → ℕ → R} (hB : B.StableLimit ray) (hC : C.StableLimit ray)
    (hT : A.Transfers B C) : A.StableLimit ray := by
  intro f
  obtain ⟨m, g, h, hgh⟩ := hT f
  choose c hc using fun j => hB (g j)
  choose d hd using fun j => hC (h j)
  refine ⟨∑ j, c j * d j, fun t => ?_⟩
  have hfun : (fun n => A.orbital (ray t n) f) =
      fun n => ∑ j, B.orbital (ray t n) (g j) * C.orbital (ray t n) (h j) :=
    funext fun n => hgh (ray t n)
  rw [hfun]
  exact tendsto_finsetSum _ fun j _ => (hc j t).mul (hd j t)

/-- Under the germ laws and a ray-independent limit, the leading germ is
constant; a value one at a single parameter makes it identically one. -/
theorem leading_eq_one {A : Germs R X} {ray : R → ℕ → R} {split : R}
    (hA : A.Laws ray) (hS : A.StableLimit ray) (hsplit : A.leading split = 1)
    (t : R) : A.leading t = 1 := by
  obtain ⟨⟨f, hreg, hoth⟩, hexp, hray, henter, -⟩ := hA
  obtain ⟨c, hc⟩ := hS f
  have key : ∀ s, A.leading s * A.nil.regular f = c := by
    intro s
    obtain ⟨k, hk⟩ := (hexp f).exists
    have hev : ∀ᶠ n in atTop,
        A.leading s * A.nil.regular f = A.orbital (ray s n) f := by
      filter_upwards [henter s k] with n hn
      rw [hk _ hn, hray, Finset.sum_eq_zero (fun j _ => by rw [hoth j, mul_zero]),
        add_zero]
    exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (hc s) hev
  have h1 : A.leading t * A.nil.regular f = 1 * A.nil.regular f := by
    rw [key t, ← key split, hsplit]
  exact mul_right_cancel₀ hreg h1

/-- Rescaling the separating test by the inverse of its regular integral gives
an isolating test. -/
theorem exists_isolates {A : Germs R X} {ray : R → ℕ → R} (hA : A.Laws ray) :
    ∃ f, A.nil.Isolates f := by
  obtain ⟨⟨f, hreg, hoth⟩, -⟩ := hA
  refine ⟨(A.nil.regular f)⁻¹ • f, ?_, fun j => ?_⟩
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hreg]
  · rw [map_smul, hoth j, smul_zero]

/-- With leading germ identically one, an isolating test has orbital value one
on the small set of every sufficiently large depth. -/
theorem eventually_orbital_eq_one {A : Germs R X} {ray : R → ℕ → R}
    (hA : A.Laws ray) (hone : ∀ t, A.leading t = 1) {f : SchwartzBruhat X}
    (hf : A.nil.Isolates f) :
    ∀ᶠ k in atTop, ∀ t ∈ A.small k, A.orbital t f = 1 := by
  filter_upwards [hA.2.1 f] with k hk t ht
  rw [hk t ht, hone, hf.1, mul_one,
    Finset.sum_eq_zero (fun j _ => by rw [hf.2 j, mul_zero]), add_zero]

/-- Truncation preserves isolation. -/
theorem isolates_truncate {A : Germs R X} {ray : R → ℕ → R} (hA : A.Laws ray)
    {f : SchwartzBruhat X} (hf : A.nil.Isolates f) (k : ℕ) :
    A.nil.Isolates (A.truncate k f) := by
  obtain ⟨h1, h2, -⟩ := hA.2.2.2.2 k f
  exact ⟨h1.trans hf.1, fun j => (h2 j).trans (hf.2 j)⟩

/-- If a test has orbital value one on the small set of depth `k`, its
truncation at depth `k` has the indicator of that set as orbital function. -/
theorem orbital_truncate_eq_indicator {A : Germs R X} {ray : R → ℕ → R}
    (hA : A.Laws ray) {f : SchwartzBruhat X} {k : ℕ}
    (hk : ∀ t ∈ A.small k, A.orbital t f = 1) (t : R) :
    A.orbital t (A.truncate k f) = (A.small k).indicator 1 t := by
  rw [(hA.2.2.2.2 k f).2.2 t]
  by_cases ht : t ∈ A.small k
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, hk t ht, Pi.one_apply]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]

end Germs

/-- Proof of `PureTransferStatement`: the target factors control the ray limits
on the source, and a common spectral cutoff gives one matching tensor of
isolating tests. -/
theorem pureTransfer : PureTransferStatement.{u, v} := by
  intro R X Y Z _ _ _ A B C ray split hA hB hC hBS hCS hT hsmall hAs hBs hCs
  have hAS : A.StableLimit ray := Germs.stableLimit_of_transfers hBS hCS hT
  have oneA := Germs.leading_eq_one hA hAS hAs
  have oneB := Germs.leading_eq_one hB hBS hBs
  have oneC := Germs.leading_eq_one hC hCS hCs
  obtain ⟨f, hf⟩ := Germs.exists_isolates hA
  obtain ⟨g, hg⟩ := Germs.exists_isolates hB
  obtain ⟨h, hh⟩ := Germs.exists_isolates hC
  obtain ⟨k, hkf, hkg, hkh⟩ := ((Germs.eventually_orbital_eq_one hA oneA hf).and
    ((Germs.eventually_orbital_eq_one hB oneB hg).and
      (Germs.eventually_orbital_eq_one hC oneC hh))).exists
  refine ⟨A.truncate k f, B.truncate k g, C.truncate k h,
    Germs.isolates_truncate hA hf k, Germs.isolates_truncate hB hg k,
    Germs.isolates_truncate hC hh k, fun t => ?_⟩
  rw [Germs.orbital_truncate_eq_indicator hA hkf, Germs.orbital_truncate_eq_indicator hB hkg,
    Germs.orbital_truncate_eq_indicator hC hkh, hsmall, Set.inter_indicator_one, Pi.mul_apply]

end Langlands.Endoscopy.Outer
