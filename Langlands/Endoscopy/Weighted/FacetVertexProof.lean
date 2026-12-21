import Langlands.Endoscopy.Weighted.FacetVertex
import Langlands.Endoscopy.Weighted.GoodPrimeProof
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Projective

/-! # Prime-integrality at split vertices -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard

variable {D : BasedDatum} {N p e a : ℕ}

private def rootVector (D : BasedDatum) (i : D.I) : D.XQ := ratMap D.X (D.datum.root i)

/-- Evaluation of a rational expansion by any toral point. -/
private theorem eval_expansion {i : Fin a → D.I} {c : Fin a → ℚ} {χ : D.X}
    (h : ∑ t, c t • rootVector D (i t) = ratMap D.X χ) (v : ToralPoint D ℚ) :
    ∑ t, c t * v (D.datum.root (i t)) = v χ := by
  have hv (x : D.X) : v.liftBaseChange ℚ (ratMap D.X x) = v x := one_smul ℚ _
  simpa only [rootVector, map_sum, map_smul, hv, smul_eq_mul] using
    congrArg (v.liftBaseChange ℚ) h

/-- Apply the absolute tests in coordinates, retaining the original character lattice. -/
private theorem expansion_tests (hp : WaldspurgerGood N p) (hn : Module.finrank ℤ D.X ≤ N)
    {i : Fin a → D.I} (hi : LinearIndependent ℚ (rootVector D ∘ i))
    {c : Fin a → ℚ} {χ : D.X} (h : ∑ t, c t • rootVector D (i t) = ratMap D.X χ) :
    (∀ t, ¬ p ∣ (c t).den) ∧ (∀ j, χ = D.datum.root j → ZeroOrPrimeUnit p (1 - ∑ t, c t)) := by
  classical
  let := Fintype.ofFinite D.I
  let m := Fintype.card D.I
  let n := Module.finrank ℤ D.X
  let E : D.I ≃ Fin m := Fintype.equivFin D.I
  let B := Module.finBasis ℤ D.X
  let F : D.X ≃ₗ[ℤ] (Fin n → ℤ) := B.equivFun
  let G : D.Y ≃ₗ[ℤ] (Fin n → ℤ) := D.datum.flip.toPerfPair.trans B.dualBasis.equivFun
  let P := D.datum.map E F G
  have hroot (j : D.I) : P.root (E j) = F (D.datum.root j) := by
    change F (D.datum.root (E.symm (E j))) = _
    rw [E.symm_apply_apply]
  have hZ : LinearIndependent ℤ (D.datum.root ∘ i) :=
    LinearIndependent.of_comp (ratMap D.X) (hi.restrict_scalars' ℤ)
  have hP : LinearIndependent ℤ (P.root ∘ E ∘ i) := by
    simpa only [Function.comp_def, hroot] using! hZ.map' F.toLinearMap F.ker
  have ht := (hp.2.2 m n hn P).1 a (E ∘ i) (linearIndependent_corootValues P _ hP) c
  let v (k : Fin m) : ToralPoint D ℚ := (Algebra.linearMap ℤ ℚ).comp
    (D.datum.toLinearMap.flip (D.datum.coroot (E.symm k)))
  have hv (j : D.I) (k : Fin m) : corootValues P (E j) k = v k (D.datum.root j) := by
    rw [corootValues, ← RootPairing.root_coroot_eq_pairing, hroot]
    change ((D.datum.toLinearMap (F.symm (F (D.datum.root j)))
      (G.symm (G (D.datum.coroot (E.symm k)))) : ℤ) : ℚ) = _
    rw [F.symm_apply_apply, G.symm_apply_apply]
    simp [v]
  constructor
  · apply ht.1
    intro k
    refine ⟨D.datum.toLinearMap χ (D.datum.coroot (E.symm k)), ?_⟩
    simp only [Function.comp_apply, hv]
    rw [eval_expansion h (v k)]
    simp [v]
  · intro j hj
    apply ht.2
    refine ⟨E j, ?_⟩
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, hv, ← hj]
    exact eval_expansion h (v k)

/-- Select a linearly independent spanning subfamily, indexed as in the tests. -/
private theorem select_roots (S : Set D.I) :
    ∃ (a : ℕ) (i : Fin a → D.I), (∀ t, i t ∈ S) ∧ LinearIndependent ℚ (rootVector D ∘ i) ∧
      ∀ j ∈ S, rootVector D j ∈ Submodule.span ℚ (Set.range (rootVector D ∘ i)) := by
  classical
  let u : S → D.XQ := fun j => rootVector D j
  obtain ⟨κ, f, hf, hs, hi⟩ := exists_linearIndependent' ℚ u
  have : Finite κ := Finite.of_injective f hf
  let := Fintype.ofFinite κ
  let E := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, fun t => f (E t), fun t => (f (E t)).property,
    hi.comp E E.injective, ?_⟩
  intro j hj
  change u ⟨j, hj⟩ ∈ Submodule.span ℚ (Set.range ((u ∘ f) ∘ E))
  rw [E.surjective.range_comp, hs]
  exact Submodule.subset_span (Set.mem_range_self _)

/-- A toral direction with unit value on each of the chosen roots. -/
private theorem unit_direction {i : Fin a → D.I} (hi : LinearIndependent ℚ (rootVector D ∘ i)) :
    ∃ w : ToralPoint D ℚ, ∀ t, w (D.datum.root (i t)) = 1 := by
  let B := Module.Basis.span hi
  obtain ⟨g, hg⟩ := (B.constr ℚ (fun _ => (1 : ℚ))).exists_extend
  refine ⟨(g.restrictScalars ℤ).comp (ratMap D.X), fun t => ?_⟩
  have h := LinearMap.congr_fun hg (B t)
  rw [Module.Basis.constr_basis] at h
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply, B, Module.Basis.coe_span_apply]
    using! h

/-- A functional prime-integral on the lattice in a rational subspace has a
prime-integral extension from that sublattice. -/
private theorem extend_tame (S : Submodule ℚ D.XQ) (v : ToralPoint D ℚ)
    (hv : ∀ χ, ratMap D.X χ ∈ S → ¬ p ∣ (v χ).den) :
    ∃ u : ToralPoint D ℚ, TamePoint p u ∧ ∀ χ, ratMap D.X χ ∈ S → u χ = v χ := by
  let q := (S.mkQ.restrictScalars ℤ).comp (ratMap D.X)
  have ht : Module.IsTorsionFree ℤ (D.XQ ⧸ S) := Module.IsTorsionFree.trans ℚ
  obtain ⟨s, hs⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  let π : D.X →ₗ[ℤ] D.X := LinearMap.id - s.comp q.rangeRestrict
  refine ⟨v.comp π, fun χ => hv (π χ) ?_, ?_⟩
  · apply (Submodule.Quotient.mk_eq_zero S).mp
    change q (π χ) = 0
    have h : q (s (q.rangeRestrict χ)) = q χ :=
      congrArg Subtype.val (LinearMap.congr_fun hs (q.rangeRestrict χ))
    simp only [π, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, h,
      sub_self]
  · intro χ hχ
    have hq : q.rangeRestrict χ = 0 := Subtype.ext ((Submodule.Quotient.mk_eq_zero S).mpr hχ)
    simp [π, hq]

/-- The saturation test propagates prime-integrality from the chosen roots to
all lattice points in their rational span. -/
private theorem integral_on_span (hp : WaldspurgerGood N p) (hn : Module.finrank ℤ D.X ≤ N)
    {i : Fin a → D.I} (hi : LinearIndependent ℚ (rootVector D ∘ i)) (u : ToralPoint D ℚ)
    (hu : ∀ t, ¬ p ∣ (u (D.datum.root (i t))).den)
    (χ : D.X) (hχ : ratMap D.X χ ∈ Submodule.span ℚ (Set.range (rootVector D ∘ i))) :
    ¬ p ∣ (u χ).den := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hχ
  rw [← eval_expansion hc u]
  exact primeDen_sum hp.1 _ _ fun t _ =>
    primeDen_mul hp.1 ((expansion_tests hp hn hi hc).1 t) (hu t)

/-- Some active cut detects the direction with unit depth and unit value on
the chosen roots. For a root cut its value there is a unit at `p`. -/
private theorem integral_depth (hp : WaldspurgerGood N p) (hn : Module.finrank ℤ D.X ≤ N)
    (he : ¬ p ∣ e) {R : Set D.I} {v : ToralPoint D ℚ} {r : ℚ}
    (hv : IsVertex (cuts R) e (v, r)) {i : Fin a → D.I}
    (hi : LinearIndependent ℚ (rootVector D ∘ i))
    (ha : ∀ t, OnGrid e (r - v (D.datum.root (i t))))
    (hs : ∀ j : R, OnGrid e (r - v (D.datum.root j)) →
      rootVector D j ∈ Submodule.span ℚ (Set.range (rootVector D ∘ i))) :
    ¬ p ∣ r.den := by
  obtain ⟨w, hw⟩ := unit_direction hi
  have hdet : ∃ t, OnGrid e (cuts R t (v, r)) ∧ cuts R t (w, 1) ≠ 0 := by
    by_contra! h
    exact one_ne_zero (hv (w, 1) h none)
  obtain ⟨(_ | j), hj, hne⟩ := hdet
  · exact hj.primeDen he
  rw [cuts_some] at hj hne
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hs j hj)
  have hsum : ∑ t, c t = w (D.datum.root j) := by
    simpa only [hw, mul_one] using eval_expansion hc w
  have hu := (expansion_tests hp hn hi hc).2 j rfl
  rw [hsum] at hu
  have hinv : ¬ p ∣ (1 - w (D.datum.root j))⁻¹.den := by
    rw [Rat.den_inv_of_ne_zero hne]
    exact (hu.resolve_left hne).1
  have hres : ¬ p ∣ ((r • w - v) (D.datum.root j)).den := by
    refine integral_on_span hp hn hi (r • w - v) (fun t => ?_) _ (hs j hj)
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hw, mul_one]
      using (ha t).primeDen he
  have hmul : ¬ p ∣ (r * (1 - w (D.datum.root j))).den := by
    rw [show r * (1 - w (D.datum.root j)) =
        (r - v (D.datum.root j)) - (r • w - v) (D.datum.root j) by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      ring]
    exact primeDen_sub hp.1 (hj.primeDen he) hres
  simpa only [mul_inv_cancel_right₀ hne] using primeDen_mul hp.1 hmul hinv

/-- Prime-integral representatives of split vertices for an arbitrary set of roots. -/
theorem tameVertex : TameVertexStatement := by
  intro D N p e hp hn _ he R v r hv
  let S : Set D.I := {j | j ∈ R ∧ OnGrid e (r - v (D.datum.root j))}
  obtain ⟨a, i, ha, hi, hs⟩ := select_roots S
  have hr := integral_depth hp hn he hv hi (fun t => (ha t).2)
    (fun j hj => hs j ⟨j.property, hj⟩)
  have hb (t) : ¬ p ∣ (v (D.datum.root (i t))).den := by
    simpa only [sub_sub_cancel] using primeDen_sub hp.1 hr ((ha t).2.primeDen he)
  obtain ⟨u, hu, huS⟩ := extend_tame _ v (integral_on_span hp hn hi v hb)
  refine ⟨hr, u, hu, fun j => ?_⟩
  have hdir : ∀ t, OnGrid e (cuts R t (v, r)) → cuts R t (u - v, 0) = 0 := by
    rintro (_ | k) hk
    · rfl
    · have h := huS _ (hs k ⟨k.property, hk⟩)
      simp only [cuts_some, LinearMap.sub_apply, h, sub_self]
  have h := hv (u - v, 0) hdir (some j)
  simpa only [cuts_some, LinearMap.sub_apply, zero_sub, neg_eq_zero, sub_eq_zero] using h

end Langlands.Endoscopy.Weighted.Facet
