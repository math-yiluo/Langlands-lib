import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith

/-! # Triangular actions on the slope decomposition of a graded Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Iwahori

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- The finitely many slope projections at a fixed depth. -/
structure Slices (V : Type*) [AddCommGroup V] where
  index : Finset ℚ
  proj : ℚ → V →+ V
  sum (x : V) : ∑ i ∈ index, proj i x = x
  idem (i : ℚ) (x : V) : proj i (proj i x) = proj i x
  orth (i j : ℚ) (x : V) : i ≠ j → proj i (proj j x) = 0

namespace Slices
variable {P : Slices V} {Q : Slices W} {x : V} {y : W} {s t r : ℚ}

/-- All nonzero coordinates have slope at least `s`. -/
def Above (P : Slices V) (s : ℚ) (x : V) : Prop := ∀ i, i < s → P.proj i x = 0

/-- The vector is supported in a single slope. -/
def Pure (P : Slices V) (s : ℚ) (x : V) : Prop := P.proj s x = x

lemma pure_proj (P : Slices V) (s : ℚ) (x : V) : P.Pure s (P.proj s x) := P.idem _ _

lemma Pure.off (hx : P.Pure s x) (h : r ≠ s) : P.proj r x = 0 :=
  (congrArg (P.proj r) hx).symm.trans (P.orth _ _ _ h)

lemma Pure.above (hx : P.Pure s x) : P.Above s x := fun _ h => hx.off h.ne

lemma Pure.sub {x' : V} (hx : P.Pure s x) (hx' : P.Pure s x') : P.Pure s (x - x') := by
  unfold Pure at *
  rw [map_sub,hx,hx']

lemma Above.sub {x' : V} (hx : P.Above s x) (hx' : P.Above s x') : P.Above s (x - x') := by
  intro i hi
  rw [map_sub,hx i hi,hx' i hi,sub_self]

lemma sum_eq_zero (P : Slices V) {x : V} (h : ∀ i ∈ P.index, P.proj i x = 0) : x = 0 :=
  (P.sum x).symm.trans (Finset.sum_eq_zero h)

/-- To evaluate an additive map killing higher slopes, it suffices to retain
only the initial slope. -/
lemma initial (hx : P.Above s x) (f : V →+ W)
    (hf : ∀ i, s < i → ∀ z, P.Pure i z → f z = 0) : f x = f (P.proj s x) := by
  rw [← sub_eq_zero,← map_sub,← P.sum (x - P.proj s x),map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases lt_trichotomy i s with h | rfl | h
  · rw [map_sub,hx i h,P.orth _ _ _ h.ne,sub_self,map_zero]
  · rw [map_sub,P.idem,sub_self,map_zero]
  · exact hf i h _ (P.pure_proj _ _)

/-- Test the first nonzero slope of a family of differences. -/
lemma rigidity {ι : Type*} (P : Slices V) (d : ι → V)
    (h : ∀ r, (∀ i, P.Above r (d i)) → ∀ i, P.proj r (d i) = 0) (i : ι) : d i = 0 := by
  classical
  let U := {r | ∃ j, P.proj r (d j) ≠ 0}
  have hU : U.Finite := by
    refine P.index.finite_toSet.subset ?_
    rintro r ⟨j,hj⟩
    by_contra hr
    apply hj
    rw [← P.sum (d j),map_sum]
    exact Finset.sum_eq_zero fun a ha => P.orth r a _ (fun e => hr (e.symm ▸ ha))
  refine P.sum_eq_zero fun r _ => ?_
  by_contra hr
  obtain ⟨m,⟨j,hj⟩,hm⟩ := Set.exists_min_image U id hU ⟨r,i,hr⟩
  exact hj (h m (fun a b hb => Classical.byContradiction fun hn => hb.not_ge (hm b ⟨a,hn⟩)) j)

/-- An action preserving the lower bound on slopes, in both directions. -/
structure Triangular (P : Slices V) where
  act : V ≃+ V
  forward {i : ℚ} {x : V} : P.Pure i x → P.Above i (act x)
  backward {i : ℚ} {x : V} : P.Pure i x → P.Above i (act.symm x)

lemma triangular_initial (f : V ≃+ V) (hf : ∀ {i z}, P.Pure i z → P.Above i (f z))
    (hx : P.Above s x) : P.proj s (f x) = P.proj s (f (P.proj s x)) :=
  initial hx ((P.proj s).comp f.toAddMonoidHom) fun _ hi _ hz => hf hz s hi

namespace Triangular
variable (g h : Triangular P)

/-- On an input of slope `s`, precompose the action with the diagonal block of
its inverse. This removes the diagonal part of the action. -/
def normalized (g : Triangular P) (s : ℚ) (x : V) := g.act (P.proj s (g.act.symm x))

lemma normalized_above (s : ℚ) (x : V) : P.Above s (g.normalized s x) :=
  g.forward (P.pure_proj _ _)

lemma normalized_proj (hx : P.Pure s x) : P.proj s (g.normalized s x) = x := by
  unfold normalized
  rw [← triangular_initial g.act g.forward (g.backward hx),g.act.apply_symm_apply]
  exact hx

lemma normalized_zsmul (s : ℚ) (m : ℤ) (x : V) : g.normalized s (m • x) = m • g.normalized s x := by
  simp [normalized]

lemma normalized_diag (hx : P.Pure s x) : g.normalized s (P.proj s (g.act x)) = g.act x := by
  unfold normalized
  rw [← triangular_initial g.act.symm g.backward (g.forward hx),g.act.symm_apply_apply,
    show P.proj s x = x from hx]

lemma pure_of_normalized_eq (hx : P.Pure s x)
    (he : ∀ z, P.Pure s z → g.normalized s z = h.normalized s z) :
    P.Pure s (g.act.symm (h.act x)) := by
  have e := (he _ (P.pure_proj s (h.act x))).trans (h.normalized_diag hx)
  have e' := congrArg g.act.symm e
  unfold normalized at e'
  rw [g.act.symm_apply_apply] at e'
  rw [← e']
  exact P.pure_proj _ _

end Triangular

/-- Slopes add under the action of the depth-zero Lie algebra. -/
def Homogeneous (P : Slices V) (Q : Slices W) (B : V →+ W →+ W) : Prop :=
  ∀ ⦃s t x y⦄, P.Pure s x → Q.Pure t y → Q.Pure (s+t) (B x y)

variable {B : V →+ W →+ W}

lemma Homogeneous.leading (hB : Homogeneous P Q B) (hx : P.Above s x) (hy : Q.Above t y) :
    Q.proj (s+t) (B x y) = B (P.proj s x) (Q.proj t y) := by
  have hleft : Q.proj (s+t) (B x y) = Q.proj (s+t) (B (P.proj s x) y) := by
    refine initial hx ((Q.proj (s+t)).comp (B.flip y)) fun i hi z hz => ?_
    change Q.proj (s+t) (B z y) = 0
    rw [← Q.sum y,map_sum,map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j < t
    · rw [hy j hj,map_zero,map_zero]
    · exact (hB hz (Q.pure_proj j y)).off (by linarith)
  have hright : Q.proj (s+t) (B (P.proj s x) y) = Q.proj (s+t) (B (P.proj s x) (Q.proj t y)) := by
    refine initial hy ((Q.proj (s+t)).comp (B (P.proj s x))) fun i hi z hz => ?_
    exact (hB (P.pure_proj _ _) hz).off (by linarith)
  exact hleft.trans (hright.trans (hB (P.pure_proj s x) (Q.pure_proj t y)))

/-- Compatibility of the two triangular actions with the Lie action. -/
def Intertwines (B : V →+ W →+ W) (g : Triangular P) (f : Triangular Q) : Prop :=
  ∀ x y, f.act (B x y) = B (g.act x) (f.act y)

lemma Intertwines.normalized {g : Triangular P} {f : Triangular Q} (hg : Intertwines B g f)
    (hB : Homogeneous P Q B) (hx : P.Pure s x) (hy : Q.Pure t y) :
    f.normalized (s+t) (B x y) = B (g.normalized s x) (f.normalized t y) := by
  have hinv : f.act.symm (B x y) = B (g.act.symm x) (f.act.symm y) := by
    apply f.act.injective
    rw [hg,f.act.apply_symm_apply,g.act.apply_symm_apply,f.act.apply_symm_apply]
  unfold Triangular.normalized
  rw [hinv,hB.leading (g.backward hx) (f.backward hy),hg]

variable {ι : Type*} {H : ι → V} {g h : Triangular P} {f l : Triangular Q}

/-- Given commuting degree-zero elements `H i`, the normalized images satisfy
the linearized commutation equations at their first slope of disagreement.
The test `c i` will record root `i` in the image of its own coroot. -/
theorem normalized_coroots {A : V →+ V →+ V} (hA : Homogeneous P P A)
    (hg : Intertwines A g g) (hh : Intertwines A h h)
    (hH : ∀ i, P.Pure 0 (H i)) (hcomm : ∀ i j, A (H i) (H j) = 0)
    (c : ι → V →+ V)
    (htest : ∀ i j x y, c i x = 0 → A x (H j) + A (H i) y = 0 → c i y = 0)
    (hsep : ∀ r, 0 < r → ∀ x, P.Pure r x → (∀ i, c i x = 0) → x = 0)
    (he : ∀ i r, 0 < r → c i (P.proj r (g.normalized 0 (H i))) =
      c i (P.proj r (h.normalized 0 (H i)))) (j : ι) :
    g.normalized 0 (H j) = h.normalized 0 (H j) := by
  let d := fun i => g.normalized 0 (H i) - h.normalized 0 (H i)
  have comm (u : Triangular P) (hu : Intertwines A u u) (i j : ι) :
      A (u.normalized 0 (H i)) (u.normalized 0 (H j)) = 0 := by
    rw [← hu.normalized hA (hH i) (hH j),hcomm]
    simp [Triangular.normalized]
  apply sub_eq_zero.mp
  refine P.rigidity d ?_ j
  intro r hd j
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · exact ((g.normalized_above _ _).sub (h.normalized_above _ _)) r hr
  · unfold d
    rw [map_sub,g.normalized_proj (hH j),h.normalized_proj (hH j),sub_self]
  refine hsep r hr _ (P.pure_proj _ _) fun i => htest i j (P.proj r (d i)) _ ?_ ?_
  · unfold d
    rw [map_sub,map_sub,he i r hr,sub_self]
  · have e : A (d i) (g.normalized 0 (H j)) + A (h.normalized 0 (H i)) (d j) = 0 := by
      simp only [d,map_sub,AddMonoidHom.sub_apply,comm g hg,comm h hh]
      simp
    have e₁ := hA.leading (hd i) (g.normalized_above 0 (H j))
    have e₂ := hA.leading (h.normalized_above 0 (H i)) (hd j)
    rw [add_zero,g.normalized_proj (hH j)] at e₁
    rw [zero_add,h.normalized_proj (hH i)] at e₂
    rw [← e₁,← e₂,← map_add,e,map_zero]

/-- If the normalized actions agree on coroots, their difference on a
simultaneous eigenvector would have an initial component of the same weight
at a different slope. -/
theorem normalized_eigen (hB : Homogeneous P Q B)
    (hg : Intertwines B g f) (hh : Intertwines B h l)
    (hH : ∀ i, P.Pure 0 (H i))
    (he : ∀ i, g.normalized 0 (H i) = h.normalized 0 (H i))
    (hy : Q.Pure s y) (m : ι → ℤ) (hm : ∀ i, B (H i) y = m i • y)
    (hsep : ∀ r, s < r → ∀ z, Q.Pure r z → (∀ i, B (H i) z = m i • z) → z = 0) :
    f.normalized s y = l.normalized s y := by
  let d := f.normalized s y - l.normalized s y
  apply sub_eq_zero.mp
  refine Q.rigidity (fun _ : Unit => d) ?_ ()
  intro r hd _
  rcases lt_trichotomy r s with hr | rfl | hr
  · exact ((f.normalized_above _ _).sub (l.normalized_above _ _)) r hr
  · unfold d
    rw [map_sub,f.normalized_proj hy,l.normalized_proj hy,sub_self]
  refine hsep r hr _ (Q.pure_proj _ _) fun i => ?_
  have e : B (g.normalized 0 (H i)) d = m i • d := by
    unfold d
    rw [map_sub,← hg.normalized hB (hH i) hy,he,← hh.normalized hB (hH i) hy,
      hm,zero_add,f.normalized_zsmul,l.normalized_zsmul,zsmul_sub]
  have e' := hB.leading (g.normalized_above 0 (H i)) (hd ())
  rw [zero_add,g.normalized_proj (hH i),e,map_zsmul] at e'
  exact e'.symm

end Slices
end Langlands.Endoscopy.Weighted.Facet.Iwahori
