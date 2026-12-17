import Langlands.Endoscopy.Weighted.ToralAlgorithm

/-! # Existence and uniqueness of the successive toral label -/

noncomputable section
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Endoscopy.Weighted

universe u v w s t

variable {D : BasedDatum.{u,v,w}} {K : Type s} {k : Type t} [Field K] [Field k]
  {P : GradedField K k} {S : Set D.I} {X Y : ToralPoint D K} {r q : ℚ}
  {Z Z' : ToralPoint D k}

/-! ## Leading terms on the character lattice -/

private theorem leading_exists (P : GradedField K k) (hX : X ≠ 0) :
    ∃ r Z, ToralLeading P X r Z := by
  classical
  let b := Module.finBasis ℤ D.X
  obtain ⟨j, hj⟩ : ∃ j, X (b j) ≠ 0 := by
    by_contra! h
    exact hX (b.ext h)
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i => P.val (X (b i)))
    ⟨j, Finset.mem_univ _⟩
  have hfin : P.val (X (b i)) ≠ ⊤ :=
    (lt_of_le_of_lt (hi j (Finset.mem_univ _))
      (lt_top_iff_ne_top.mpr (P.val.ne_top_iff.mpr hj))).ne
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hm (χ : D.X) : X χ ∈ P.piece r := by
    rw [← b.sum_repr χ, map_sum]
    apply AddSubgroup.sum_mem
    intro a _
    rw [map_smul]
    apply AddSubgroup.zsmul_mem
    exact (P.mem_piece _ _).mpr (hr.le.trans (hi a (Finset.mem_univ _)))
  let f : D.X →+ P.piece r := X.toAddMonoidHom.codRestrict (P.piece r) hm
  refine ⟨r, ((P.reduce r).comp f).toIntLinearMap, ?_, fun χ => ⟨hm χ, rfl⟩⟩
  intro hz
  have h : P.reduce r (f (b i)) = 0 := LinearMap.congr_fun hz (b i)
  exact (not_lt_of_ge hr.ge) ((P.ker_reduce _ _).mp h)

private theorem ToralLeading.zero_iff (h : ToralLeading P X r Z) (χ : D.X) :
    Z χ = 0 ↔ (r : WithTop ℚ) < P.val (X χ) := by
  obtain ⟨hm, he⟩ := h.2 χ
  rw [← he]
  exact P.ker_reduce _ _

private theorem ToralLeading.attained (h : ToralLeading P X r Z) :
    ∃ χ, P.val (X χ) = (r : WithTop ℚ) := by
  obtain ⟨χ, hχ⟩ : ∃ χ, Z χ ≠ 0 := by
    by_contra! hz
    exact h.1 (LinearMap.ext hz)
  exact ⟨χ, le_antisymm (le_of_not_gt (mt (h.zero_iff χ).mpr hχ))
    ((P.mem_piece _ _).mp (h.2 χ).choose)⟩

private theorem ToralLeading.unique (h : ToralLeading P X r Z) (h' : ToralLeading P X q Z') :
    r = q ∧ Z = Z' := by
  obtain ⟨χ, he⟩ := h.attained
  obtain ⟨ψ, he'⟩ := h'.attained
  have hrq : r = q := le_antisymm
    (WithTop.coe_le_coe.mp (((P.mem_piece _ _).mp (h.2 ψ).choose).trans he'.le))
    (WithTop.coe_le_coe.mp (((P.mem_piece _ _).mp (h'.2 χ).choose).trans he.le))
  subst q
  refine ⟨rfl, LinearMap.ext fun x => ?_⟩
  exact (h.2 x).choose_spec.symm.trans (h'.2 x).choose_spec

private theorem ToralLeading.derived (h : ToralLeading P X r Z) (hd : X ∈ derivedToral S K) :
    Z ∈ derivedToral S k := by
  intro χ hχ
  simp [h.zero_iff, hd χ hχ]

/-- Nonvanishing of the order in the graded field implies nonvanishing in the
valued field. It suffices to reduce integer multiples of one in degree zero. -/
private theorem cast_ne_zero (P : GradedField K k) {n : ℕ} (hn : (n : k) ≠ 0) :
    (n : K) ≠ 0 := by
  let a : P.piece 0 := ⟨1, (P.mem_piece _ _).mpr (by simp)⟩
  have ha : P.reduce 0 a ≠ 0 := by
    rw [Ne, P.ker_reduce]
    change ¬ ((0 : ℚ) : WithTop ℚ) < P.val 1
    simp
  intro h
  have he : n • a = 0 := by
    apply Subtype.ext
    change n • (1 : K) = 0
    rw [nsmul_eq_mul, h, zero_mul]
  have hz := congrArg (P.reduce 0) he
  rw [map_nsmul, nsmul_eq_mul, map_zero] at hz
  exact mul_ne_zero hn ha hz

/-! ## The integral Weyl trace -/

private theorem order_ne_zero (hu : IsUnit (Nat.card D.datum.weylGroup : k)) (S : Set D.I) :
    (Nat.card (leviWeyl D S) : k) ≠ 0 := by
  obtain ⟨n, hn⟩ := leviWeyl_card_dvd S
  intro h
  apply hu.ne_zero
  rw [hn, Nat.cast_mul, h, zero_mul]

/-- Sum of all translates of an integral character under the active reflections
and the group they generate. The normalization is applied only after evaluation. -/
private def weylTrace (S : Set D.I) : D.X →ₗ[ℤ] D.X :=
  letI := Fintype.ofFinite (leviWeyl D S)
  ∑ w : leviWeyl D S, w.val.toLinearMap

private theorem weylTrace_apply (S : Set D.I) [Fintype (leviWeyl D S)] (χ : D.X) :
    weylTrace S χ = ∑ w : leviWeyl D S, w.val χ := by
  unfold weylTrace
  rw [Subsingleton.elim (Fintype.ofFinite (leviWeyl D S)) (inferInstance : Fintype (leviWeyl D S))]
  exact LinearMap.sum_apply _ _ _

private theorem trace_fixed (χ : D.X) (i : D.I) (hi : i ∈ S) :
    D.datum.reflection i (weylTrace S χ) = weylTrace S χ := by
  let := Fintype.ofFinite (leviWeyl D S)
  let s : leviWeyl D S := ⟨D.datum.reflection i, Subgroup.subset_closure ⟨i, hi, rfl⟩⟩
  rw [weylTrace_apply, map_sum]
  exact Equiv.sum_comp (Equiv.mulLeft s) (fun w : leviWeyl D S => w.val χ)

private theorem trace_root (i : D.I) (hi : i ∈ S) :
    weylTrace S (D.datum.root i) = 0 := by
  let := Fintype.ofFinite (leviWeyl D S)
  let s : leviWeyl D S := ⟨D.datum.reflection i, Subgroup.subset_closure ⟨i, hi, rfl⟩⟩
  have h : weylTrace S (D.datum.reflection i (D.datum.root i)) =
      weylTrace S (D.datum.root i) := by
    rw [weylTrace_apply, weylTrace_apply]
    exact Equiv.sum_comp (Equiv.mulRight s) (fun w : leviWeyl D S => w.val (D.datum.root i))
  rw [RootPairing.reflection_apply_self, map_neg] at h
  have := HasUniqueDiv.of_isTorsionFree ℤ D.X
  exact neg_eq_self.mp h

private theorem trace_of_fixed (χ : D.X) (hf : ∀ i ∈ S, D.datum.reflection i χ = χ) :
    weylTrace S χ = Nat.card (leviWeyl D S) • χ := by
  let := Fintype.ofFinite (leviWeyl D S)
  have h (g : D.X ≃ₗ[ℤ] D.X) (hg : g ∈ leviWeyl D S) : g χ = χ := by
    induction hg using Subgroup.closure_induction with
    | mem _ hg =>
      obtain ⟨i, hi, rfl⟩ := hg
      exact hf i hi
    | one => rfl
    | mul g f _ _ hg hf => exact (congrArg g hf).trans hg
    | inv g _ hg => exact (g.symm_apply_eq.mpr hg.symm)
  rw [weylTrace_apply]
  simp only [h _ (Subtype.property _), Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

private theorem eval_trace (h : ∀ i ∈ S, X (D.datum.root i) = 0) (χ : D.X) :
    X (weylTrace S χ) = (Nat.card (leviWeyl D S) : K) * X χ := by
  let := Fintype.ofFinite (leviWeyl D S)
  have he (g : D.X ≃ₗ[ℤ] D.X) (hg : g ∈ leviWeyl D S) : ∀ x, X (g x) = X x := by
    induction hg using Subgroup.closure_induction with
    | mem _ hg =>
      obtain ⟨i, hi, rfl⟩ := hg
      intro x
      rw [RootPairing.reflection_apply, map_sub, map_smul, h i hi, smul_zero, sub_zero]
    | one => exact fun x => rfl
    | mul g f _ _ hg hf => exact fun x => (hg (f x)).trans (hf x)
    | inv g _ hg =>
      intro x
      have hx := hg (g.symm x)
      rw [LinearEquiv.apply_symm_apply] at hx
      exact hx.symm
  rw [weylTrace_apply, map_sum]
  simp only [he _ (Subtype.property _), Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, nsmul_eq_mul]

/-- A derived vector vanishing on every active root is zero. This applies
both to differences of projections and to graded vectors. -/
private theorem derived_eq_zero (hn : (Nat.card (leviWeyl D S) : K) ≠ 0)
    (hd : X ∈ derivedToral S K) (h : ∀ i ∈ S, X (D.datum.root i) = 0) : X = 0 := by
  ext χ
  have he := hd (weylTrace S χ) (trace_fixed χ)
  rw [eval_trace h] at he
  exact (mul_eq_zero.mp he).resolve_left hn

private theorem projection_exists (S : Set D.I) (X : ToralPoint D K)
    (hn : (Nat.card (leviWeyl D S) : K) ≠ 0) : ∃ Y, ToralProjection S X Y := by
  refine ⟨X - (Nat.card (leviWeyl D S) : K)⁻¹ • X.comp (weylTrace S), ?_, ?_⟩
  · intro i hi
    simp [trace_root i hi]
  · intro χ hχ
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      trace_of_fixed χ hχ, map_nsmul, nsmul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hn,
      sub_self]

private theorem ToralProjection.unique {Y' : ToralPoint D K}
    (h : ToralProjection S X Y) (h' : ToralProjection S X Y')
    (hn : (Nat.card (leviWeyl D S) : K) ≠ 0) : Y = Y' := by
  apply sub_eq_zero.mp
  refine derived_eq_zero hn ?_ ?_
  · intro χ hχ
    rw [LinearMap.sub_apply, h.2 χ hχ, h'.2 χ hχ, sub_zero]
  · intro i hi
    rw [LinearMap.sub_apply, ← h.1 i hi, ← h'.1 i hi, sub_self]

private theorem ToralLeading.outside (h : ToralLeading P X r Z)
    (hu : IsUnit (Nat.card D.datum.weylGroup : k)) (S : Set D.I) :
    Z ∉ derivedToral (remainingRoots S Z) k := by
  intro hd
  exact h.1 (derived_eq_zero (order_ne_zero hu _) hd (fun i hi => hi.2))

/-- Some remaining root sees the next leading term. Its value on the old
vector has depth strictly greater than the old leading depth. -/
private theorem ToralLeading.lt_next (h : ToralLeading P X r Z)
    (hu : IsUnit (Nat.card D.datum.weylGroup : k))
    (hp : ToralProjection (remainingRoots S Z) X Y) (h' : ToralLeading P Y q Z') : r < q := by
  by_contra! hle
  apply h'.1
  refine derived_eq_zero (order_ne_zero hu (remainingRoots S Z)) (h'.derived hp.2) ?_
  intro i hi
  rw [h'.zero_iff, ← hp.1 i hi]
  exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hle) ((h.zero_iff _).mp hi.2)

/-! ## Termination, admissibility and determinism -/

/-- One step with no condition on the current vector other than regularity
on the active roots. The continuation only has to handle derived vectors. -/
private theorem steps_of_next (P : GradedField K k) (hu : IsUnit (Nat.card D.datum.weylGroup : k))
    (hreg : ∀ i ∈ S, X (D.datum.root i) ≠ 0)
    (next : ∀ r Z, ToralLeading P X r Z → ∀ Y ∈ derivedToral (remainingRoots S Z) K,
      (∀ i ∈ remainingRoots S Z, Y (D.datum.root i) ≠ 0) →
      ∃ l, ToralSteps P (remainingRoots S Z) Y l) : ∃ l, ToralSteps P S X l := by
  by_cases hX : X = 0
  · refine ⟨[], hX, Set.eq_empty_iff_forall_notMem.mpr fun i hi => hreg i hi ?_⟩
    rw [hX, LinearMap.zero_apply]
  obtain ⟨r, Z, h⟩ := leading_exists P hX
  obtain ⟨Y, hp⟩ := projection_exists (remainingRoots S Z) X
    (cast_ne_zero P (order_ne_zero hu _))
  have hy (i : D.I) (hi : i ∈ remainingRoots S Z) : Y (D.datum.root i) ≠ 0 := by
    rw [← hp.1 i hi]
    exact hreg i hi.1
  obtain ⟨l, hl⟩ := next r Z h Y hp.2 hy
  exact ⟨(r, Z) :: l, h, Y, hp, hl⟩

private theorem steps_exist (P : GradedField K k) (hu : IsUnit (Nat.card D.datum.weylGroup : k))
    (hreg : ∀ i ∈ S, X (D.datum.root i) ≠ 0) : ∃ l, ToralSteps P S X l := by
  -- The first coefficient may be central, leaving all roots active.
  apply steps_of_next P hu hreg
  intro r Z _
  generalize remainingRoots S Z = T
  induction T using WellFoundedLT.induction with
  | ind T ih =>
    intro Y hd hy
    apply steps_of_next P hu hy
    intro q Z' h'
    apply ih (remainingRoots T Z')
    refine Set.ssubset_iff_subset_ne.mpr ⟨fun _ hi => hi.1, ?_⟩
    intro he
    apply h'.outside hu T
    rw [he]
    exact h'.derived hd

private theorem ToralSteps.properties {l : ToralLabel D k} (h : ToralSteps P S X l)
    (hu : IsUnit (Nat.card D.datum.weylGroup : k)) {V : Set (ToralPoint D k)}
    (hs : derivedToral S k ⊆ V) (hv : ∀ r Z, ToralLeading P X r Z → Z ∈ V) :
    (∀ z ∈ l, ¬ ringChar k ∣ z.1.den) ∧ l.Pairwise (fun x y => x.1 < y.1) ∧
      ToralFlag S V l := by
  induction l generalizing S X V with
  | nil => exact ⟨by simp, List.Pairwise.nil, h.2⟩
  | cons z l ih =>
    obtain ⟨r, Z⟩ := z
    rw [ToralSteps] at h
    obtain ⟨h, Y, hp, ht⟩ := h
    obtain ⟨htame, hord, hflag⟩ := ih ht Set.Subset.rfl (fun _ _ h' => h'.derived hp.2)
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hord⟩, h.1, hv r Z h, ?_, hflag⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · obtain ⟨χ, hχ⟩ := h.attained
        exact P.tame r _ hχ
      · exact htame z hmem
    · cases l with
      | nil => simp
      | cons z l =>
        obtain ⟨q, Z'⟩ := z
        rw [ToralSteps] at ht
        have hlt := h.lt_next hu hp ht.1
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact hlt
        · exact hlt.trans ((List.pairwise_cons.mp hord).1 z hmem)
    · refine ⟨?_, fun hsub => h.outside hu S (hsub (hv r Z h))⟩
      intro W hw
      exact hs fun χ hχ => hw χ fun i hi => hχ i hi.1

private theorem ToralLeading.ne_zero (h : ToralLeading P X r Z) : X ≠ 0 := by
  intro hX
  obtain ⟨χ, hχ⟩ := h.attained
  simp [hX] at hχ

private theorem ToralSteps.unique {l m : ToralLabel D k} (h : ToralSteps P S X l)
    (h' : ToralSteps P S X m) (hu : IsUnit (Nat.card D.datum.weylGroup : k)) : l = m := by
  induction l generalizing S X m with
  | nil =>
    cases m with
    | nil => rfl
    | cons z m =>
      obtain ⟨q, Z'⟩ := z
      rw [ToralSteps] at h'
      exact (h'.1.ne_zero h.1).elim
  | cons z l ih =>
    obtain ⟨r, Z⟩ := z
    rw [ToralSteps] at h
    obtain ⟨h, Y, hp, ht⟩ := h
    cases m with
    | nil => exact (h.ne_zero h'.1).elim
    | cons z m =>
      obtain ⟨q, Z'⟩ := z
      rw [ToralSteps] at h'
      obtain ⟨h', Y', hp', ht'⟩ := h'
      obtain ⟨rfl, rfl⟩ := h.unique h'
      have he := hp.unique hp' (cast_ne_zero P (order_ne_zero hu _))
      subst Y'
      rw [ih ht ht']

/-- The successive leading terms of an ambient regular vector form a unique
list in the toral graph, and this list satisfies the full flag conditions. -/
theorem toralAlgorithm : ToralAlgorithmStatement.{u,v,w,s,t} := by
  intro D K k _ _ P hu X hX
  obtain ⟨l, hl⟩ := steps_exist (S := Set.univ) (X := X) P hu (fun i _ => hX i)
  exact ⟨l, ⟨hX, hl⟩, hl.properties hu (Set.subset_univ _) (fun _ _ _ => Set.mem_univ _),
    fun _ hm => hm.2.unique hl hu⟩

end Langlands.Endoscopy.Weighted
