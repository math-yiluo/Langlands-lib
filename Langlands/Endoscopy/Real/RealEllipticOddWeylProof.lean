import Langlands.Endoscopy.Real.RealEllipticOddWeylStatement
import Mathlib.GroupTheory.Perm.Support

/-! # Signed permutations of the ordinary torus in the twisted sign centralizer -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EllipticPlanes EllipticInvolution EllipticComponent EllipticSum

namespace EllipticOddWeyl

variable {m : ℕ} {r : PairSigns m}

open SignedOrder (oriented)

private theorem oriented_twice (z : ℂˣ) (c : Bool) : oriented (oriented z c) c = z := by
  cases c <;> simp [oriented]

/-- An oriented coordinate character determines both the index and the orientation. -/
private theorem coordinate_eq {i j : Fin m} {c d : Bool}
    (h : ∀ a : Fin m → ℂˣ, oriented (a i) c = oriented (a j) d) : i = j ∧ c = d := by
  let z := Units.mk0 (2 : ℂ) (by norm_num)
  have hz : z ≠ 1 := by
    intro he
    have hv := congrArg Units.val he
    norm_num [z] at hv
  have hi : z ≠ z⁻¹ := by
    intro he
    have hv := congrArg Units.val he
    norm_num [z] at hv
  constructor
  · by_contra hne
    have he := h (fun k => if k = i then z else 1)
    cases c <;> simp [oriented, Ne.symm hne, hz] at he
  · have he := h (fun _ => z)
    cases c <;> cases d <;> first | rfl | simp [oriented, hi, hi.symm] at he

open EllipticOddRoots in
/-- A nonzero component of the image of an ordinary first axis determines the
pullback on that axis for every pair of intertwined tuples. -/
private theorem image_weight (g : centralizer r) (hg : Normalizes g.val) (i : Fin m) :
    ∃ (j : Fin m) (c : Bool), r (some j) = r (some i) ∧
      ∀ a b, (∀ x, g.val (ordinary a x) = ordinary b (g.val x)) →
        a i = oriented (b j) c := by
  let x := line r (.inl (i, true))
  let y := g.val x
  have hx : x ≠ 0 := by
    intro he
    simpa [x, line] using congrFun he (some i)
  have eigen (a b : Fin m → ℂˣ) (h : ∀ v, g.val (ordinary a v) = ordinary b (g.val v)) :
      (a i).val • y = ordinary b y := by
    have hx' : ordinary a x = (a i).val • x := by
      rw [ordinary, scale_line, lineWeight, EllipticLattice.evaluate_axis]
      rfl
    rw [show y = g.val x from rfl, ← map_smul, ← hx', h]
  have hex : ∃ j, y (some j) ≠ 0 := by
    by_contra! h
    obtain ⟨b, hb⟩ := hg (fun _ => Units.mk0 2 (by norm_num))
    have hfix : ordinary b y = y := by
      funext j
      cases j <;> simp [ordinary, scale, pairScale, includeOrdinary, h]
    have he : (2 : ℂ) • y = y := (eigen _ b hb).trans hfix
    have hy : y ≠ 0 := g.val.map_ne_zero_iff.mpr hx
    exact hy (by simpa [two_smul] using he)
  obtain ⟨j, hj⟩ := hex
  have hsign : r (some j) = r (some i) := by
    have hcomm : g.val (EllipticInvolution.twist r x) = EllipticInvolution.twist r y :=
      DFunLike.congr_fun (Subgroup.mem_centralizer_singleton_iff.mp g.property.2) x
    have htw : EllipticInvolution.twist r x = sign r (some i) • x := twist_line r (.inl (i, true))
    rw [htw, map_smul] at hcomm
    have he := congrFun hcomm.symm (some j)
    rw [twist_apply, Pi.smul_apply] at he
    apply Units.ext
    apply Int.cast_injective (α := ℂ)
    exact smul_left_injective ℂ hj he
  have he (a b : Fin m → ℂˣ) (h : ∀ v, g.val (ordinary a v) = ordinary b (g.val v)) :
      (a i).val • y (some j) = pairScale (b j) (y (some j)) :=
    congrFun (eigen a b h) (some j)
  by_cases h₁ : (y (some j)).1 = 0
  · have h₂ : (y (some j)).2 ≠ 0 := fun hz => hj (Prod.ext h₁ hz)
    exact ⟨j, true, hsign, fun a b h =>
      Units.ext (mul_right_cancel₀ h₂ (congrArg Prod.snd (he a b h)))⟩
  · exact ⟨j, false, hsign, fun a b h =>
      Units.ext (mul_right_cancel₀ h₁ (congrArg Prod.fst (he a b h)))⟩

/-- Read the signed permutation from the axis images. The one-sided
normalization condition suffices because there are finitely many pairs. -/
private theorem classify (g : centralizer r) (hg : Normalizes g.val) :
    ∃! w : Stabilizer r, Induces g.val w.val := by
  choose p c hs he using image_weight g hg
  have hp : Function.Injective p := by
    intro i j hij
    suffices ∀ a : Fin m → ℂˣ, oriented (a i) (c i) = oriented (a j) (c j) from
      (coordinate_eq this).1
    intro a
    obtain ⟨b, hb⟩ := hg a
    rw [he i a b hb, he j a b hb, oriented_twice, oriented_twice, hij]
  let σ := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp)
  have hσ : SignedOrder.pullSigns (σ, c) r = r := by
    funext i
    cases i with
    | none => rfl
    | some i => exact hs i
  refine ⟨⟨(σ, c), hσ⟩, ?_, ?_⟩
  · intro a x
    obtain ⟨b, hb⟩ := hg (pull (σ, c) a)
    have hba : b = a := by
      funext j
      obtain ⟨i, rfl⟩ := σ.surjective j
      have h : oriented (a (σ i)) (c i) = oriented (b (σ i)) (c i) := he i _ b hb
      simpa only [oriented_twice] using congrArg (fun z => oriented z (c i)) h.symm
    exact hba ▸ hb x
  · intro v hv
    have h (i : Fin m) : v.val.1 i = σ i ∧ v.val.2 i = c i :=
      coordinate_eq fun a => he i (pull v.val a) a (hv a)
    exact Subtype.ext (Prod.ext (Equiv.ext fun i => (h i).1) (funext fun i => (h i).2))

/-- Lift a block-preserving permutation by induction on its support size. -/
private theorem perm_lift (hc : RealEllipticCorootStatement) (σ : Equiv.Perm (Fin m))
    (hs : ∀ i, r (some (σ i)) = r (some i)) :
    ∃ f ∈ neutral r, ∀ a x, f (ordinary (a ∘ σ) x) = ordinary a (f x) := by
  by_cases hid : ∀ i, σ i = i
  · refine ⟨id, neutral_id r, fun a x => ?_⟩
    rw [show a ∘ σ = a by funext i; simp [hid]]
    rfl
  push Not at hid
  obtain ⟨i, hi⟩ := hid
  let s := Equiv.swap i (σ i)
  have hswap (j : Fin m) : r (some (s j)) = r (some j) := by
    by_cases h : j = i
    · subst j
      simpa [s] using hs i
    by_cases h' : j = σ i
    · subst j
      simpa [s] using (hs i).symm
    rw [show s j = j from Equiv.swap_apply_of_ne_of_ne h h']
  have ht (j : Fin m) : r (some ((s * σ) j)) = r (some j) := (hswap (σ j)).trans (hs j)
  obtain ⟨f, hf, hf'⟩ := perm_lift hc (s * σ) ht
  obtain ⟨g, hg, hg'⟩ := swap_lift hc r i (σ i) (hs i).symm
  refine ⟨_, neutral_mul hg hf, fun a x => ?_⟩
  have ha : a ∘ σ = (a ∘ s) ∘ (s * σ) := by
    funext j
    simp [s]
  have hb : (a ∘ s) ∘ Equiv.swap i (σ i) = a := by
    funext j
    simp [s]
  rw [Function.comp_apply, ha, hf', hg', hb]
  rfl
termination_by σ.support.card
decreasing_by exact Equiv.Perm.card_support_swap_mul hi

private theorem realize (hc : RealEllipticCorootStatement) (w : Stabilizer r) :
    ∃ f ∈ neutral r, Induces f w.val := by
  let S := Finset.univ.filter (fun i => w.val.2 i)
  obtain ⟨g, hg, hg'⟩ := invert_lift hc r S
  obtain ⟨f, hf, hf'⟩ := perm_lift (r := r) hc w.val.1 (fun i => congrFun w.property (some i))
  refine ⟨_, neutral_mul hf hg, fun a x => ?_⟩
  have ha : invert S (pull w.val a) = a ∘ w.val.1 := by
    funext i
    cases h : w.val.2 i <;> simp [invert, S, pull, oriented, h]
  rw [Function.comp_apply, hg', ha, hf']
  rfl

end EllipticOddWeyl

/-- Normalizers induce exactly the sign-preserving signed permutations, with
realization conditional on the rank-one maps. -/
theorem realEllipticOddWeyl : RealEllipticOddWeylStatement := by
  intro m r
  refine ⟨?_, fun hc w => EllipticOddWeyl.realize hc w⟩
  intro f hf hn
  obtain ⟨g, rfl⟩ := connectedComponentIn_subset _ _ hf
  exact EllipticOddWeyl.classify g hn

end Langlands.Endoscopy.Real
