import Langlands.Endoscopy.Weighted.DiagramWallBase

/-! # Orthogonal lifts of the maximal restriction over a wall -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard DiagramRootSymmetry Multiplicative
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)
  (hb : T.θ.indexEquiv '' D.simple = D.simple) [Fintype D.I]

namespace DiagramAmbient

/-- The roots over the highest restriction on this ray. -/
def highestLifts (r : Roots C) : Finset D.I := if C.multiple r then C.doubles r else C.lifts r

theorem highest_fibre {j : D.I} {r : Roots C} (hj : j ∈ C.highestLifts r) :
    C.highestLifts r = C.fibre j := by
  unfold highestLifts at hj ⊢
  split at hj
  · next h => rw [ite_eq_left h]; exact C.doubles_eq (C.mem_doubles.mp hj)
  · next h => rw [ite_eq_right h]; exact C.lifts_eq (C.mem_lifts.mp hj)

theorem highest_nonempty (r : Roots C) : (C.highestLifts r).Nonempty := by
  unfold highestLifts
  split
  · next h => obtain ⟨j,hj⟩ := h; exact ⟨j,C.mem_doubles.mpr hj⟩
  · obtain ⟨j,_,hj⟩ := r.property
    exact ⟨j,C.mem_lifts.mpr hj⟩

/-- Permutation of the orthogonal coordinates induced by the twist. -/
def highestTwist (r : Roots C) : Equiv.Perm (C.highestLifts r) :=
  T.θ.indexEquiv.subtypeEquiv fun j => by
    obtain ⟨k,hk⟩ := C.highest_nonempty r
    have he : diagramRestriction C (T.θ.indexEquiv j) = diagramRestriction C j :=
      C.restrict_iterate j 1
    change j ∈ C.highestLifts r ↔ T.θ.indexEquiv j ∈ C.highestLifts r
    rw [C.highest_fibre hk,mem_fibre,mem_fibre,he]

@[simp] theorem highestTwist_val (r : Roots C) (j : C.highestLifts r) :
    (C.highestTwist r j).val = T.θ.indexEquiv j.val := rfl

include hb

theorem highest_norms (r : Roots C) :
    C.rootNorm r = ∑ j ∈ C.highestLifts r, D.datum.rootSpanMem ℤ j ∧
    C.corootNorm r = ∑ j ∈ C.highestLifts r, D.datum.flip.rootSpanMem ℤ j := by
  unfold highestLifts
  split
  · next h =>
      constructor
      · apply Subtype.ext
        rw [C.rootNorm_val,Submodule.coe_sum]
        exact (C.double_labels hb h).1
      · apply Subtype.ext
        rw [C.corootNorm_val,Submodule.coe_sum]
        exact (C.double_labels hb h).2
  · exact ⟨rfl,rfl⟩

theorem highest_orthogonal {r : Roots C} {j k : D.I}
    (hj : j ∈ C.highestLifts r) (hk : k ∈ C.highestLifts r) (hne : j ≠ k) :
    D.datum.pairing j k = 0 := by
  have e := C.mem_fibre.mp ((C.highest_fibre hk) ▸ hj : j ∈ C.fibre k)
  by_contra hn
  have hp : D.datum.pairing j k = -1 := by
    have := C.fibre_pairing_ge hb e hne
    have := C.fibre_pairing_nonpos hb e hne
    omega
  let l := D.datum.reflectionPerm k j
  have he (y) : diagramRestriction C l y = 2 * diagramRestriction C k y := by
    change D.datum.toLinearMap (D.datum.root (D.datum.reflectionPerm k j)) (C.g y) = _
    rw [RootPairing.root_reflectionPerm,RootPairing.reflection_apply_root,hp,neg_one_smul,
      sub_neg_eq_add,map_add,LinearMap.add_apply]
    change diagramRestriction C j y + diagramRestriction C k y = _
    rw [e,two_mul]
  unfold highestLifts at hk
  split at hk
  · obtain ⟨m,_,hm⟩ := r.property
    exact C.indivisible_of_double hb he ⟨m,fun y => by
      change diagramRestriction C k y = 2 * diagramRestriction C m y
      rw [hm,C.mem_doubles.mp hk]⟩
  · next hm => exact hm ⟨l,by rw [← C.mem_lifts.mp hk]; exact he⟩

/-- Choose one simple summand per doubled lift. The second summands do
not occur among the chosen ones. -/
theorem choose_parts {r : Roots C} {O : Type} {k : O → D.I} (hk : Function.Injective k)
    (hd : ∀ o, k o ∈ C.doubles r) :
    ∃ f g : O → D.I, Function.Injective f ∧ (∀ o, ¬∃ p, f p = g o) ∧
      (∀ o, diagramRestriction C (f o) = r.val) ∧ (∀ o, diagramRestriction C (g o) = r.val) ∧
      (∀ o, D.datum.root (k o) = D.datum.root (f o) + D.datum.root (g o)) ∧
      (∀ o, D.datum.coroot (k o) = D.datum.coroot (f o) + D.datum.coroot (g o)) := by
  obtain ⟨j,_,hj⟩ := r.property
  have H (o) := C.parts_eq hb (i := j) (b := k o) (by rw [hj]; exact C.mem_doubles.mp (hd o))
  choose f g hn he hr hs using H
  have hf (o) : f o ∈ C.parts j (k o) := by rw [he]; simp
  have hg (o) : g o ∈ C.parts j (k o) := by rw [he]; simp
  have hdis {p o} (hp : p ≠ o) : Disjoint (C.parts j (k p)) (C.parts j (k o)) := by
    have hd' (l) : k l ∈ C.fibre (k o) := by
      rw [← C.doubles_eq (C.mem_doubles.mp (hd o))]
      exact hd l
    exact C.parts_disjoint hb j (k o) (hd' p) (hd' o) (hk.ne hp)
  refine ⟨f,g,?_,?_,fun o => (C.mem_fibre.mp (C.mem_parts.mp (hf o)).1).trans hj,
    fun o => (C.mem_fibre.mp (C.mem_parts.mp (hg o)).1).trans hj,hr,hs⟩
  · intro p o e
    by_contra h
    exact Finset.disjoint_left.mp (hdis h) (hf p) (e.symm ▸ hf o)
  · rintro o ⟨p,e⟩
    by_cases h : p = o
    · subst p; exact hn o e
    · exact Finset.disjoint_left.mp (hdis h) (hf p) (e.symm ▸ hg o)

end DiagramAmbient

namespace DiagramRootSymmetry.AdjacentChamber
variable {C} {Λ : Type} [Group Λ] {a : DiagramRootSymmetry C Λ} {h : Λ} {i : a.Pos}
  (w : a.AdjacentChamber h i) {O K : Type} [CommGroup K]

private theorem off {J X Y : Type} [AddCommGroup X] [AddCommGroup Y] {Q : RootDatum J X Y}
    (b : Q.Base) {f : O → J} {j : J} (hj : j ∈ b.support) (hn : ¬∃ p, f p = j) (t : O → K) :
    simpleCoordinates b f t (ofAdd (Q.rootSpanMem ℤ j)) = 1 := by
  have he : Q.rootSpanMem ℤ j = b.toWeightBasisInt ⟨j,hj⟩ := by ext; simp
  rw [he]
  change (b.toWeightBasisInt.constr ℤ (fun l => Additive.ofMul (Function.extend f t 1 l.val))
    (b.toWeightBasisInt ⟨j,hj⟩)).toMul = _
  rw [Module.Basis.constr_basis,Function.extend_apply' _ _ _ hn]
  rfl

include hb w in
theorem highest_sections (K : Type) [CommGroup K] {k : O → D.I} (hk : Function.Injective k)
    (hl : ∀ o, k o ∈ C.highestLifts i.val) :
    ∃ (s : (O → K) →* (Multiplicative (D.datum.rootSpan ℤ) →* K))
      (s' : (O → K) →* (Multiplicative (D.datum.flip.rootSpan ℤ) →* K)),
      (∀ t o, s t (ofAdd (D.datum.rootSpanMem ℤ (k o))) = t o) ∧
      (∀ t o, s' t (ofAdd (D.datum.flip.rootSpanMem ℤ (k o))) = t o) := by
  by_cases hm : C.multiple i.val
  · simp only [DiagramAmbient.highestLifts,ite_eq_left hm] at hl
    obtain ⟨f,g,hf,hn,h₁,h₂,hr,hs⟩ := C.choose_parts hb hk hl
    have hg (o) := w.simple hb (w.absolute_base hb).choose_spec (h₂ o)
    refine ⟨w.rootSection hb f,w.corootSection hb f,?_,?_⟩
    · intro t o
      have e : D.datum.rootSpanMem ℤ (k o) =
          D.datum.rootSpanMem ℤ (f o) + D.datum.rootSpanMem ℤ (g o) := Subtype.ext (hr o)
      rw [e,ofAdd_add,map_mul,w.rootSection_apply hb hf h₁]
      exact (congrArg (t o * ·) (off _ (hg o) (hn o) t)).trans (mul_one _)
    · intro t o
      have e : D.datum.flip.rootSpanMem ℤ (k o) =
          D.datum.flip.rootSpanMem ℤ (f o) + D.datum.flip.rootSpanMem ℤ (g o) := Subtype.ext (hs o)
      rw [e,ofAdd_add,map_mul,w.corootSection_apply hb hf h₁]
      exact (congrArg (t o * ·) (off (w.absolute_base hb).choose.flip (hg o) (hn o) t)).trans (mul_one _)
  · simp only [DiagramAmbient.highestLifts,ite_eq_right hm,DiagramAmbient.mem_lifts] at hl
    exact ⟨w.rootSection hb k,w.corootSection hb k,w.rootSection_apply hb hk hl,
      w.corootSection_apply hb hk hl⟩

end DiagramRootSymmetry.AdjacentChamber
end Langlands.Endoscopy.Weighted
