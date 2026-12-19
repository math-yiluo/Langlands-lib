import Langlands.Endoscopy.Weighted.ToralAlgorithm

/-! # Root values and the restriction of graded labels -/

noncomputable section
open Langlands.Endoscopy.Nonstandard
namespace Langlands.Endoscopy.Weighted

variable {D H : BasedDatum} {k K L : Type*} [Field k] [Field K] [Field L]
  {P : GradedField K k} {Q : GradedField L k}

/-- Two scalars have the same valuation and agree in the common graded
line at each depth where both reductions are defined. -/
def SameGradedTerm (P : GradedField K k) (Q : GradedField L k) (x : K) (y : L) : Prop :=
  P.val x = Q.val y ∧ ∀ r hx hy, P.reduce r ⟨x, hx⟩ = Q.reduce r ⟨y, hy⟩

theorem SameGradedTerm.of_nonzero {r : ℚ} {x : K} {y : L}
    {hx : x ∈ P.piece r} {hy : y ∈ Q.piece r} {z : k} (hz : z ≠ 0)
    (ex : P.reduce r ⟨x, hx⟩ = z) (ey : Q.reduce r ⟨y, hy⟩ = z) :
    SameGradedTerm P Q x y := by
  have vx : P.val x = r := le_antisymm
    (le_of_not_gt fun h => hz (ex.symm.trans ((P.ker_reduce r ⟨x, hx⟩).mpr h)))
    ((P.mem_piece r x).mp hx)
  have vy : Q.val y = r := le_antisymm
    (le_of_not_gt fun h => hz (ey.symm.trans ((Q.ker_reduce r ⟨y, hy⟩).mpr h)))
    ((Q.mem_piece r y).mp hy)
  refine ⟨vx.trans vy.symm, fun s hs ht => ?_⟩
  have hsr := WithTop.coe_le_coe.mp (((P.mem_piece s x).mp hs).trans_eq vx)
  rcases hsr.eq_or_lt with rfl | hlt
  · exact ex.trans ey.symm
  · have h := WithTop.coe_lt_coe.mpr hlt
    rw [(P.ker_reduce s _).mpr (h.trans_eq vx.symm),
      (Q.ker_reduce s _).mpr (h.trans_eq vy.symm)]

variable {S : Set D.I} {X : ToralPoint D K} {Y : ToralPoint D L}
  {l m : ToralLabel D k} {r s : ℚ} {Z W : ToralPoint D k}

/-- Each root keeps its scalar value until the first step where its
graded coefficient is nonzero. -/
theorem ToralSteps.sameGradedTerm (hx : ToralSteps P S X l) (hy : ToralSteps Q S Y l)
    (i : D.I) (hi : i ∈ S) :
    SameGradedTerm P Q (X (D.datum.root i)) (Y (D.datum.root i)) := by
  induction l generalizing X Y S with
  | nil =>
    rw [ToralSteps] at hx
    simp [hx.2] at hi
  | cons z l ih =>
    obtain ⟨r, Z⟩ := z
    rw [ToralSteps] at hx hy
    obtain ⟨hX, U, hu, hU⟩ := hx
    obtain ⟨hY, V, hv, hV⟩ := hy
    by_cases hz : Z (D.datum.root i) = 0
    · have hi' : i ∈ remainingRoots S Z := ⟨hi, hz⟩
      rw [hu.1 i hi', hv.1 i hi']
      exact ih hU hV hi'
    · obtain ⟨_, ex⟩ := hX.2 (D.datum.root i)
      obtain ⟨_, ey⟩ := hY.2 (D.datum.root i)
      exact SameGradedTerm.of_nonzero hz ex ey

private theorem fixed_on_levi (h : ∀ i ∈ S, Z (D.datum.root i) = 0)
    (w : D.X ≃ₗ[ℤ] D.X) (hw : w ∈ leviWeyl D S) : ∀ χ, Z (w χ) = Z χ := by
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨i, hi, rfl⟩ := hw
    intro χ
    simp [RootPairing.reflection_apply, h i hi]
  | one => exact fun _ => rfl
  | mul x y _ _ hx hy => exact fun χ => (hx (y χ)).trans (hy χ)
  | inv x _ hx =>
    intro χ
    simpa using (hx (x.symm χ)).symm

/-- Detection by the active roots on the derived summand. -/
theorem derivedToral_eq_zero (hu : IsUnit (Nat.card D.datum.weylGroup : k))
    (hd : Z ∈ derivedToral S k) (h : ∀ i ∈ S, Z (D.datum.root i) = 0) : Z = 0 := by
  classical
  let W := leviWeyl D S
  let _ := Fintype.ofFinite W
  have hu' : IsUnit (Fintype.card W : k) := by
    rw [← Nat.card_eq_fintype_card]
    exact isUnit_of_dvd_unit (Nat.cast_dvd_cast (leviWeyl_card_dvd S)) hu
  ext χ
  have hz : Z (∑ w : W, w.val χ) = 0 := by
    apply hd
    intro i hi
    let a : W := ⟨D.datum.reflection i, Subgroup.subset_closure ⟨i, hi, rfl⟩⟩
    rw [map_sum]
    exact Equiv.sum_comp (Equiv.mulLeft a) (fun w : W => w.val χ)
  have hfix (w : W) : Z (w.val χ) = Z χ := fixed_on_levi h w.val w.property χ
  simp only [map_sum, hfix, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hu'.ne_zero

theorem derivedToral_ext (hu : IsUnit (Nat.card D.datum.weylGroup : k))
    (hz : Z ∈ derivedToral S k) (hw : W ∈ derivedToral S k)
    (h : ∀ i ∈ S, Z (D.datum.root i) = W (D.datum.root i)) : Z = W := by
  apply sub_eq_zero.mp
  apply derivedToral_eq_zero (S := S) hu
  · intro χ hχ
    rw [LinearMap.sub_apply, hz χ hχ, hw χ hχ, sub_zero]
  · intro i hi
    exact sub_eq_zero.mpr (h i hi)

theorem ToralLeading.mem_derivedToral (hx : ToralLeading P X r Z)
    (hd : X ∈ derivedToral S K) : Z ∈ derivedToral S k := by
  intro χ hχ
  obtain ⟨h, he⟩ := hx.2 χ
  have h0 : (⟨X χ, h⟩ : P.piece r) = 0 := Subtype.ext (hd χ hχ)
  rw [← he, h0, map_zero]

private theorem depth_le_of_roots (hu : IsUnit (Nat.card D.datum.weylGroup : k))
    (hx : ToralLeading P X r Z) (hy : ToralLeading Q Y s W) (hd : W ∈ derivedToral S k)
    (h : ∀ i ∈ S, P.val (X (D.datum.root i)) = Q.val (Y (D.datum.root i))) : r ≤ s := by
  by_contra! hlt
  apply hy.1
  apply derivedToral_eq_zero hu hd
  intro i hi
  obtain ⟨_, ey⟩ := hy.2 (D.datum.root i)
  rw [← ey, Q.ker_reduce, ← h i hi]
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt)
    ((P.mem_piece _ _).mp (hx.2 (D.datum.root i)).choose)

private theorem derived_steps_eq (hu : IsUnit (Nat.card D.datum.weylGroup : k))
    (hx : ToralSteps P S X l) (hy : ToralSteps Q S Y m)
    (dx : X ∈ derivedToral S K) (dy : Y ∈ derivedToral S L)
    (h : ∀ i ∈ S, SameGradedTerm P Q (X (D.datum.root i)) (Y (D.datum.root i))) :
    l = m := by
  induction l generalizing S X Y m with
  | nil =>
    rw [ToralSteps] at hx
    cases m with
    | nil => rfl
    | cons z m =>
      obtain ⟨s, W⟩ := z
      rw [ToralSteps] at hy
      exact False.elim (hy.1.1 (derivedToral_eq_zero hu (hy.1.mem_derivedToral dy)
        (by simp [hx.2])))
  | cons z l ih =>
    obtain ⟨r, Z⟩ := z
    rw [ToralSteps] at hx
    have dz := hx.1.mem_derivedToral dx
    cases m with
    | nil =>
      rw [ToralSteps] at hy
      exact False.elim (hx.1.1 (derivedToral_eq_zero hu dz (by simp [hy.2])))
    | cons z m =>
      obtain ⟨s, W⟩ := z
      rw [ToralSteps] at hy
      have dw := hy.1.mem_derivedToral dy
      have hrs := depth_le_of_roots hu hx.1 hy.1 dw (fun i hi => (h i hi).1)
      have hsr := depth_le_of_roots hu hy.1 hx.1 dz (fun i hi => (h i hi).1.symm)
      obtain rfl := le_antisymm hrs hsr
      have he : Z = W := by
        apply derivedToral_ext hu dz dw
        intro i hi
        obtain ⟨_, ex⟩ := hx.1.2 (D.datum.root i)
        obtain ⟨_, ey⟩ := hy.1.2 (D.datum.root i)
        exact ex.symm.trans (((h i hi).2 _ _ _).trans ey)
      subst W
      obtain ⟨U, hu', hU⟩ := hx.2
      obtain ⟨V, hv', hV⟩ := hy.2
      congr 1
      apply ih hU hV hu'.2 hv'.2
      intro i hi
      rw [← hu'.1 i hi, ← hv'.1 i hi]
      exact h i hi.1

private theorem leading_le (hx : ToralLeading P X r Z) (hy : ToralLeading P X s W) :
    r ≤ s := by
  by_contra! hlt
  apply hy.1
  ext χ
  obtain ⟨_, he⟩ := hy.2 χ
  rw [← he, LinearMap.zero_apply, P.ker_reduce]
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt) ((P.mem_piece _ _).mp (hx.2 χ).choose)

theorem ToralLeading.unique (hx : ToralLeading P X r Z) (hy : ToralLeading P X s W) :
    r = s ∧ Z = W := by
  obtain rfl := le_antisymm (leading_le hx hy) (leading_le hy hx)
  refine ⟨rfl, ?_⟩
  ext χ
  exact (hx.2 χ).choose_spec.symm.trans (hy.2 χ).choose_spec

private theorem no_leading_zero (hx : ToralLeading P X r Z) (h : X = 0) : False := by
  subst X
  apply hx.1
  ext χ
  obtain ⟨_, he⟩ := hx.2 χ
  exact he.symm.trans (map_zero (P.reduce r))

private theorem steps_eq_nil (hx : ToralSteps P S X l) (h : X = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l =>
    obtain ⟨r, Z⟩ := a
    rw [ToralSteps] at hx
    exact (no_leading_zero hx.1 h).elim

private theorem steps_of_leading (hx : ToralSteps P S X l) (h : ToralLeading P X r Z) :
    ∃ l' U, l = (r, Z) :: l' ∧ ToralProjection (remainingRoots S Z) X U ∧
      ToralSteps P (remainingRoots S Z) U l' := by
  cases l with
  | nil =>
    rw [ToralSteps] at hx
    exact (no_leading_zero h hx.1).elim
  | cons a l =>
    obtain ⟨s, W⟩ := a
    rw [ToralSteps] at hx
    obtain ⟨rfl, rfl⟩ := h.unique hx.1
    obtain ⟨U, hU⟩ := hx.2
    exact ⟨l, U, rfl, hU⟩

/-- An isomorphism on character lattices transports the entire initial
graded vector, even when the first coefficient is central. -/
theorem ToralLeading.precomp (hx : ToralLeading P X r Z) (e : H.X ≃ₗ[ℤ] D.X) :
    ToralLeading (D := H) P (X.comp e.toLinearMap) r (Z.comp e.toLinearMap) := by
  refine ⟨fun he => hx.1 ?_, fun χ => hx.2 (e χ)⟩
  ext χ
  simpa using LinearMap.congr_fun he (e.symm χ)

/-- Equality of ambient graded lists implies equality of the lists for
any root subsystem on an identified character lattice. The two scalar
fields need only share their graded coefficient field. -/
theorem HasToralLabel.restrict_eq (e : H.X ≃ₗ[ℤ] D.X)
    (hr : ∀ i, ∃ j, e (H.datum.root i) = D.datum.root j)
    (hu : IsUnit (Nat.card H.datum.weylGroup : k))
    (hx : HasToralLabel P X l) (hy : HasToralLabel Q Y l)
    {u v : ToralLabel H k} (hu' : HasToralLabel P (X.comp e.toLinearMap) u)
    (hv' : HasToralLabel Q (Y.comp e.toLinearMap) v) : u = v := by
  cases l with
  | nil =>
    have hX := hx.2
    have hY := hy.2
    rw [ToralSteps] at hX hY
    exact (steps_eq_nil hu'.2 (by rw [hX.1]; rfl)).trans
      (steps_eq_nil hv'.2 (by rw [hY.1]; rfl)).symm
  | cons a l =>
    have hroot := hx.2.sameGradedTerm hy.2
    obtain ⟨r, Z⟩ := a
    have hX := hx.2
    have hY := hy.2
    rw [ToralSteps] at hX hY
    obtain ⟨u', U, rfl, hU, su⟩ := steps_of_leading hu'.2 (hX.1.precomp e)
    obtain ⟨v', V, rfl, hV, sv⟩ := steps_of_leading hv'.2 (hY.1.precomp e)
    congr 1
    apply derived_steps_eq hu su sv hU.2 hV.2
    intro i hi
    rw [← hU.1 i hi, ← hV.1 i hi]
    change SameGradedTerm P Q (X (e (H.datum.root i))) (Y (e (H.datum.root i)))
    obtain ⟨j, hj⟩ := hr i
    rw [hj]
    exact hroot j (Set.mem_univ _)

end Langlands.Endoscopy.Weighted
