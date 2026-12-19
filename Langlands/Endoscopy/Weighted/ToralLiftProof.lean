import Langlands.Endoscopy.Weighted.StableLabel
import Langlands.Endoscopy.Weighted.TameEquivarianceProof

/-! # Lifting an admissible toral label together with its stabilizer -/

noncomputable section
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Endoscopy.Weighted

universe u v w s t

namespace ToralLift

variable {D : BasedDatum.{u,v,w}} {K : Type*} {k : Type*} [Field K] [Field k]
  {P : GradedField K k}

/-! ## Scalars of order prime to the residue characteristic -/

private theorem reduce_one_ne_zero (P : GradedField K k) :
    P.reduce 0 ⟨1, (P.mem_piece _ _).mpr (by simp)⟩ ≠ 0 := by
  rw [Ne, P.ker_reduce]
  change ¬ ((0 : ℚ) : WithTop ℚ) < P.val 1
  simp

private theorem val_natCast (P : GradedField K k) {n : ℕ} (hn : (n : k) ≠ 0) :
    P.val (n : K) = 0 := by
  have hge : ∀ m : ℕ, 0 ≤ P.val (m : K) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ]
      exact le_trans (le_min ih (by simp)) (P.val.map_add _ _)
  have hm : (n : K) ∈ P.piece 0 := (P.mem_piece _ _).mpr (by simpa using hge n)
  refine le_antisymm (le_of_not_gt fun hlt => ?_) (hge n)
  have h0 : P.reduce 0 ⟨n, hm⟩ = 0 := (P.ker_reduce _ _).mpr (by simpa using hlt)
  have he : (⟨n, hm⟩ : P.piece 0) = n • ⟨1, (P.mem_piece _ _).mpr (by simp)⟩ :=
    Subtype.ext (by simp)
  rw [he, map_nsmul, nsmul_eq_mul] at h0
  exact mul_ne_zero hn (reduce_one_ne_zero P) h0

private theorem cast_ne_zero (P : GradedField K k) {n : ℕ} (hn : (n : k) ≠ 0) :
    (n : K) ≠ 0 := by
  intro h
  have := val_natCast P hn
  rw [h, AddValuation.map_zero] at this
  exact WithTop.top_ne_coe this

/-- An additive endomorphism of a field commutes with division by a nonzero
integer. -/
private theorem map_inv_natCast_mul (f : K →ₗ[ℤ] K) {n : ℕ} (hn : (n : K) ≠ 0) (x : K) :
    f ((n : K)⁻¹ * x) = (n : K)⁻¹ * f x := by
  have h1 : (n : K) * f ((n : K)⁻¹ * x) = f x := by
    rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, mul_inv_cancel_left₀ hn]
  rw [← h1, inv_mul_cancel_left₀ hn]

/-! ## Lifts at a fixed depth -/

/-- All values of `Y` lie in the depth `r` piece and reduce to those of `Z`. -/
private def LiftsAt (P : GradedField K k) (r : ℚ) (Y : ToralPoint D K) (Z : ToralPoint D k) :
    Prop :=
  ∀ χ, ∃ h : Y χ ∈ P.piece r, P.reduce r ⟨Y χ, h⟩ = Z χ

private theorem LiftsAt.zero (r : ℚ) : LiftsAt (D := D) P r 0 0 :=
  fun _ => ⟨(P.piece r).zero_mem, map_zero (P.reduce r)⟩

private theorem LiftsAt.add {r : ℚ} {Y Y' : ToralPoint D K} {Z Z' : ToralPoint D k}
    (h : LiftsAt P r Y Z) (h' : LiftsAt P r Y' Z') : LiftsAt P r (Y + Y') (Z + Z') := by
  intro χ
  obtain ⟨hm, he⟩ := h χ
  obtain ⟨hm', he'⟩ := h' χ
  refine ⟨(P.piece r).add_mem hm hm', ?_⟩
  exact (map_add (P.reduce r) ⟨Y χ, hm⟩ ⟨Y' χ, hm'⟩).trans (by rw [he, he'])

private theorem LiftsAt.sub {r : ℚ} {Y Y' : ToralPoint D K} {Z Z' : ToralPoint D k}
    (h : LiftsAt P r Y Z) (h' : LiftsAt P r Y' Z') : LiftsAt P r (Y - Y') (Z - Z') := by
  intro χ
  obtain ⟨hm, he⟩ := h χ
  obtain ⟨hm', he'⟩ := h' χ
  refine ⟨(P.piece r).sub_mem hm hm', ?_⟩
  exact (map_sub (P.reduce r) ⟨Y χ, hm⟩ ⟨Y' χ, hm'⟩).trans (by rw [he, he'])

private theorem LiftsAt.sum {ι : Type*} {r : ℚ} (s : Finset ι) {Y : ι → ToralPoint D K}
    {Z : ι → ToralPoint D k} (h : ∀ i ∈ s, LiftsAt P r (Y i) (Z i)) :
    LiftsAt P r (∑ i ∈ s, Y i) (∑ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LiftsAt.zero r
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem LiftsAt.comp {r : ℚ} {Y : ToralPoint D K} {Z : ToralPoint D k}
    (h : LiftsAt P r Y Z) (f : D.X →ₗ[ℤ] D.X) : LiftsAt P r (Y.comp f) (Z.comp f) :=
  fun χ => h (f χ)

private theorem LiftsAt.weyl {r : ℚ} {Y : ToralPoint D K} {Z : ToralPoint D k}
    (h : LiftsAt P r Y Z) (a : D.X ≃ₗ[ℤ] D.X) : LiftsAt P r (weylPoint a Y) (weylPoint a Z) :=
  h.comp _

private theorem LiftsAt.inv_smul {r : ℚ} {Y : ToralPoint D K} {Z : ToralPoint D k} {n : ℕ}
    (hn : (n : k) ≠ 0) (h : LiftsAt P r Y Z) :
    LiftsAt P r ((n : K)⁻¹ • Y) ((n : k)⁻¹ • Z) := by
  intro χ
  obtain ⟨hm, he⟩ := h χ
  have hK := cast_ne_zero P hn
  have hv : P.val ((n : K)⁻¹ * Y χ) = P.val (Y χ) := by
    rw [AddValuation.map_mul, AddValuation.map_inv, val_natCast P hn, neg_zero, zero_add]
  have hm' : ((n : K)⁻¹ • Y) χ ∈ P.piece r := by
    rw [P.mem_piece]
    change (r : WithTop ℚ) ≤ P.val ((n : K)⁻¹ * Y χ)
    rw [hv]
    exact (P.mem_piece _ _).mp hm
  refine ⟨hm', ?_⟩
  have hs : n • (⟨((n : K)⁻¹ • Y) χ, hm'⟩ : P.piece r) = ⟨Y χ, hm⟩ := by
    apply Subtype.ext
    change n • ((n : K)⁻¹ * Y χ) = Y χ
    rw [nsmul_eq_mul, mul_inv_cancel_left₀ hK]
  have h2 := congrArg (P.reduce r) hs
  rw [map_nsmul, nsmul_eq_mul, he] at h2
  change _ = (n : k)⁻¹ * Z χ
  rw [← h2, inv_mul_cancel_left₀ hn]

private theorem LiftsAt.deep {r q : ℚ} {W : ToralPoint D K} {Z : ToralPoint D k}
    (h : LiftsAt P r W Z) (hq : q < r) : LiftsAt P q W 0 := by
  intro χ
  obtain ⟨hm, -⟩ := h χ
  have hv := (P.mem_piece _ _).mp hm
  refine ⟨(P.mem_piece _ _).mpr ((WithTop.coe_le_coe.mpr hq.le).trans hv), ?_⟩
  rw [LinearMap.zero_apply, P.ker_reduce]
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hq) hv

/-! ## The integral Weyl trace and the projection to derived spaces -/

private theorem order_ne_zero (hu : IsUnit (Nat.card D.datum.weylGroup : k)) (S : Set D.I) :
    (Nat.card (leviWeyl D S) : k) ≠ 0 := by
  obtain ⟨n, hn⟩ := leviWeyl_card_dvd S
  intro h
  apply hu.ne_zero
  rw [hn, Nat.cast_mul, h, zero_mul]

/-- Sum of the translates of a character under the reflections of `S`. -/
private def weylTrace (S : Set D.I) : D.X →ₗ[ℤ] D.X :=
  letI := Fintype.ofFinite (leviWeyl D S)
  ∑ w : leviWeyl D S, w.val.toLinearMap

private theorem weylTrace_apply (S : Set D.I) [Fintype (leviWeyl D S)] (χ : D.X) :
    weylTrace S χ = ∑ w : leviWeyl D S, w.val χ := by
  unfold weylTrace
  rw [Subsingleton.elim (Fintype.ofFinite (leviWeyl D S)) (inferInstance : Fintype (leviWeyl D S))]
  exact LinearMap.sum_apply _ _ _

private theorem trace_fixed {S : Set D.I} (χ : D.X) (i : D.I) (hi : i ∈ S) :
    D.datum.reflection i (weylTrace S χ) = weylTrace S χ := by
  let := Fintype.ofFinite (leviWeyl D S)
  let s : leviWeyl D S := ⟨D.datum.reflection i, Subgroup.subset_closure ⟨i, hi, rfl⟩⟩
  rw [weylTrace_apply, map_sum]
  exact Equiv.sum_comp (Equiv.mulLeft s) (fun w : leviWeyl D S => w.val χ)

private theorem trace_root {S : Set D.I} (i : D.I) (hi : i ∈ S) :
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

private theorem trace_of_fixed {S : Set D.I} (χ : D.X)
    (hf : ∀ i ∈ S, D.datum.reflection i χ = χ) :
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
  simp only [h _ (Subtype.property _), Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card]

/-- A vector vanishing on the roots of `S` is invariant under their reflections. -/
private theorem invariant_of_roots {S : Set D.I} {X : ToralPoint D K}
    (h : ∀ i ∈ S, X (D.datum.root i) = 0) {g : D.X ≃ₗ[ℤ] D.X} (hg : g ∈ leviWeyl D S) :
    ∀ x, X (g x) = X x := by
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

private theorem eval_trace {S : Set D.I} {X : ToralPoint D K}
    (h : ∀ g ∈ leviWeyl D S, ∀ x, X (g x) = X x) (χ : D.X) :
    X (weylTrace S χ) = (Nat.card (leviWeyl D S) : K) * X χ := by
  let := Fintype.ofFinite (leviWeyl D S)
  rw [weylTrace_apply, map_sum]
  simp only [h _ (Subtype.property _), Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, nsmul_eq_mul]

/-- A vector invariant under the reflections of `S` vanishes on their roots. -/
private theorem roots_of_invariant {S : Set D.I} {X : ToralPoint D K}
    (hn : (Nat.card (leviWeyl D S) : K) ≠ 0) (h : ∀ g ∈ leviWeyl D S, ∀ x, X (g x) = X x) :
    ∀ i ∈ S, X (D.datum.root i) = 0 := by
  intro i hi
  have he := eval_trace h (D.datum.root i)
  rw [trace_root i hi, map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hn

private theorem derived_eq_zero {S : Set D.I} {X : ToralPoint D K}
    (hn : (Nat.card (leviWeyl D S) : K) ≠ 0)
    (hd : X ∈ derivedToral S K) (h : ∀ i ∈ S, X (D.datum.root i) = 0) : X = 0 := by
  ext χ
  have he := hd (weylTrace S χ) (fun i hi => trace_fixed χ i hi)
  rw [eval_trace (fun _ hg => invariant_of_roots h hg)] at he
  exact (mul_eq_zero.mp he).resolve_left hn

private theorem derived_mono {S' S : Set D.I} (h : S' ⊆ S) {Y : ToralPoint D K}
    (hY : Y ∈ derivedToral S' K) : Y ∈ derivedToral S K :=
  fun χ hχ => hY χ (fun i hi => hχ i (h hi))

private theorem derived_add {S : Set D.I} {Y Y' : ToralPoint D K} (hY : Y ∈ derivedToral S K)
    (hY' : Y' ∈ derivedToral S K) : Y + Y' ∈ derivedToral S K := by
  intro χ hχ
  rw [LinearMap.add_apply, hY χ hχ, hY' χ hχ, add_zero]

/-- Subtract the normalized Weyl trace. -/
private def proj (S : Set D.I) (Y : ToralPoint D K) : ToralPoint D K :=
  Y - (Nat.card (leviWeyl D S) : K)⁻¹ • Y.comp (weylTrace S)

private theorem proj_root {S : Set D.I} (Y : ToralPoint D K) {i : D.I} (hi : i ∈ S) :
    proj S Y (D.datum.root i) = Y (D.datum.root i) := by
  simp [proj, trace_root i hi]

private theorem proj_derived {S : Set D.I} (hn : (Nat.card (leviWeyl D S) : K) ≠ 0)
    (Y : ToralPoint D K) : proj S Y ∈ derivedToral S K := by
  intro χ hχ
  rw [proj, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    trace_of_fixed χ hχ, map_nsmul, nsmul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hn,
    sub_self]

private theorem proj_spec {S : Set D.I} (hn : (Nat.card (leviWeyl D S) : K) ≠ 0)
    (Y : ToralPoint D K) : ToralProjection S Y (proj S Y) :=
  ⟨fun _ hi => (proj_root Y hi).symm, proj_derived hn Y⟩

private theorem projection_unique {S : Set D.I} {X Y Y' : ToralPoint D K}
    (h : ToralProjection S X Y) (h' : ToralProjection S X Y')
    (hn : (Nat.card (leviWeyl D S) : K) ≠ 0) : Y = Y' := by
  apply sub_eq_zero.mp
  refine derived_eq_zero hn ?_ ?_
  · intro χ hχ
    rw [LinearMap.sub_apply, h.2 χ hχ, h'.2 χ hχ, sub_zero]
  · intro i hi
    rw [LinearMap.sub_apply, ← h.1 i hi, ← h'.1 i hi, sub_self]

private theorem projection_map {S : Set D.I} {X Y : ToralPoint D K}
    (h : ToralProjection S X Y) (f : K →ₗ[ℤ] K) : ToralProjection S (f.comp X) (f.comp Y) :=
  ⟨fun i hi => congrArg f (h.1 i hi), fun χ hχ => (congrArg f (h.2 χ hχ)).trans (map_zero f)⟩

/-- The projection commutes with a lattice automorphism preserving `S` and any
additive change of values. -/
private theorem proj_change {S : Set D.I} (hn : (Nat.card (leviWeyl D S) : K) ≠ 0)
    (e : D.datum.Aut) (he : e.indexEquiv '' S = S) (f : K →ₗ[ℤ] K) (Y : ToralPoint D K) :
    changePoint e.weightEquiv f (proj S Y) = proj S (changePoint e.weightEquiv f Y) := by
  have h := projection_map ((proj_spec hn Y).weyl e) f
  rw [he] at h
  exact projection_unique h (proj_spec hn _) hn

private theorem proj_lifts {S : Set D.I} (hn : (Nat.card (leviWeyl D S) : k) ≠ 0) {r : ℚ}
    {Y : ToralPoint D K} {Z : ToralPoint D k} (h : LiftsAt P r Y Z)
    (hZ : Z ∈ derivedToral S k) : LiftsAt P r (proj S Y) Z := by
  have h1 : LiftsAt P r (Y.comp (weylTrace S)) 0 := by
    intro χ
    obtain ⟨hm, he⟩ := h (weylTrace S χ)
    exact ⟨hm, he.trans (hZ _ (fun i hi => trace_fixed χ i hi))⟩
  have h2 := h.sub (h1.inv_smul hn)
  rwa [smul_zero, sub_zero] at h2

/-! ## Averaged lifts of a single graded coefficient -/

/-- Lift the values on a fixed integral basis with a given set-theoretic section. -/
private def basisLift (P : GradedField K k) (r : ℚ) (sec : k → P.piece r)
    (Z : ToralPoint D k) : ToralPoint D K :=
  (P.piece r).subtype.toIntLinearMap.comp
    ((Module.finBasis ℤ D.X).constr ℤ fun j => sec (Z (Module.finBasis ℤ D.X j)))

private theorem basisLift_lifts {r : ℚ} {sec : k → P.piece r}
    (hsec : ∀ z, P.reduce r (sec z) = z) (Z : ToralPoint D k) :
    LiftsAt P r (basisLift P r sec Z) Z := by
  intro χ
  let f : D.X →ₗ[ℤ] P.piece r :=
    (Module.finBasis ℤ D.X).constr ℤ fun j => sec (Z (Module.finBasis ℤ D.X j))
  have hf : (P.reduce r).toIntLinearMap.comp f = Z := by
    refine (Module.finBasis ℤ D.X).ext fun j => ?_
    simp [f, hsec]
  exact ⟨(f χ).property, LinearMap.congr_fun hf χ⟩

private theorem basisLift_map {r : ℚ} {sec : k → P.piece r} (f : K →ₗ[ℤ] K) (g : k →ₗ[ℤ] k)
    (hs : ∀ z, f (sec z).val = (sec (g z)).val) (Z : ToralPoint D k) :
    f.comp (basisLift P r sec Z) = basisLift P r sec (g.comp Z) := by
  refine (Module.finBasis ℤ D.X).ext fun j => ?_
  simp [basisLift, hs]

/-- The lattice action of a group of root datum automorphisms. -/
private def latticeHom (H : Subgroup D.datum.Aut) : H →* (D.X ≃ₗ[ℤ] D.X) :=
  (RootPairing.Equiv.weightHom D.datum).comp H.subtype

private theorem latticeHom_apply (H : Subgroup D.datum.Aut) (h : H) :
    latticeHom H h = h.val.weightEquiv :=
  rfl

/-- Average the basis lift over `H` so that it becomes equivariant. -/
private def avgLift (P : GradedField K k) (H : Subgroup D.datum.Aut) [Fintype H] (r : ℚ)
    (sec : k → P.piece r) (Z : ToralPoint D k) : ToralPoint D K :=
  (Fintype.card H : K)⁻¹ • ∑ h : H,
    weylPoint (latticeHom H h) (basisLift P r sec (weylPoint (latticeHom H h)⁻¹ Z))

variable {H : Subgroup D.datum.Aut} [Fintype H]

private theorem avgLift_lifts {r : ℚ} {sec : k → P.piece r}
    (hn : (Fintype.card H : k) ≠ 0) (hsec : ∀ z, P.reduce r (sec z) = z) (Z : ToralPoint D k) :
    LiftsAt P r (avgLift P H r sec Z) Z := by
  have hterm : ∀ h : H, LiftsAt P r
      (weylPoint (latticeHom H h) (basisLift P r sec (weylPoint (latticeHom H h)⁻¹ Z))) Z := by
    intro h
    have := (basisLift_lifts hsec (weylPoint (latticeHom H h)⁻¹ Z)).weyl (latticeHom H h)
    rwa [← weylPoint_mul, mul_inv_cancel, weylPoint_one] at this
  have hsum := (LiftsAt.sum Finset.univ fun h _ => hterm h).inv_smul hn
  rwa [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ hn, one_smul] at hsum

private theorem avgLift_weyl {r : ℚ} {sec : k → P.piece r} (g : H) (Z : ToralPoint D k) :
    weylPoint (latticeHom H g) (avgLift P H r sec Z) =
      avgLift P H r sec (weylPoint (latticeHom H g) Z) := by
  have hlin : ∀ (c : K) (F : H → ToralPoint D K) (a : D.X ≃ₗ[ℤ] D.X),
      weylPoint a (c • ∑ h, F h) = c • ∑ h, weylPoint a (F h) := by
    intro c F a
    ext χ
    simp [weylPoint_apply, LinearMap.sum_apply]
  unfold avgLift
  rw [hlin]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
  simp only [Equiv.coe_mulLeft]
  rw [map_mul, mul_inv_rev, weylPoint_mul _ _ (weylPoint (latticeHom H g) Z),
    ← weylPoint_mul (latticeHom H g)⁻¹ (latticeHom H g) Z, inv_mul_cancel, weylPoint_one,
    weylPoint_mul]

private theorem avgLift_map {r : ℚ} {sec : k → P.piece r} (hn : (Fintype.card H : K) ≠ 0)
    (f : K →ₗ[ℤ] K) (g : k →ₗ[ℤ] k) (hs : ∀ z, f (sec z).val = (sec (g z)).val)
    (Z : ToralPoint D k) :
    f.comp (avgLift P H r sec Z) = avgLift P H r sec (g.comp Z) := by
  ext χ
  simp only [avgLift, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [map_inv_natCast_mul f hn, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [weylPoint_apply, weylPoint_apply, ← LinearMap.comp_apply f, basisLift_map f g hs]
  rfl

private theorem exists_weyl_preimage {S : Set D.I} {a : D.X ≃ₗ[ℤ] D.X}
    (ha : a ∈ leviWeyl D S) : ∃ e ∈ D.datum.weylGroup, e.weightEquiv = a := by
  have h := leviWeyl_le S ha
  rw [leviWeyl_univ] at h
  obtain ⟨e, rfl⟩ := h
  exact ⟨_, e.property, rfl⟩

/-- Invariance of a coefficient under the active reflections passes to its
averaged lift, which then vanishes on the active roots. -/
private theorem avgLift_root {r : ℚ} {sec : k → P.piece r} (hW : D.datum.weylGroup ≤ H)
    {S : Set D.I} (hn : (Nat.card (leviWeyl D S) : K) ≠ 0) {Z : ToralPoint D k}
    (hZ : ∀ i ∈ S, Z (D.datum.root i) = 0) :
    ∀ i ∈ S, avgLift P H r sec Z (D.datum.root i) = 0 := by
  apply roots_of_invariant hn
  intro a ha x
  obtain ⟨e, he, hea⟩ := exists_weyl_preimage ((leviWeyl D S).inv_mem ha)
  have hZ' : weylPoint a⁻¹ Z = Z := by
    ext y
    exact invariant_of_roots hZ ha y
  have h := avgLift_weyl (P := P) (sec := sec) (⟨e, hW he⟩ : H) Z
  rw [latticeHom_apply, hea, hZ'] at h
  exact LinearMap.congr_fun h x

/-! ## Summing the successive lifts -/

/-- Project each lifted coefficient to the derived space of the roots active
before it was read, and add the lifts of the later coefficients. -/
private def liftTail (Φ : ℚ → ToralPoint D k → ToralPoint D K) :
    Set D.I → ToralLabel D k → ToralPoint D K
  | _, [] => 0
  | S, (r, Z) :: l => proj S (Φ r Z) + liftTail Φ (remainingRoots S Z) l

/-- The first coefficient is lifted without projection. -/
private def liftLabel (Φ : ℚ → ToralPoint D k → ToralPoint D K) :
    ToralLabel D k → ToralPoint D K
  | [] => 0
  | (r, Z) :: l => Φ r Z + liftTail Φ (remainingRoots Set.univ Z) l

private theorem steps_cons {S : Set D.I} {r : ℚ} {Z : ToralPoint D k} {W Y : ToralPoint D K}
    {l : ToralLabel D k} (hZ : Z ≠ 0) (hW : LiftsAt P r W Z)
    (hWv : ∀ i ∈ remainingRoots S Z, W (D.datum.root i) = 0)
    (hYd : Y ∈ derivedToral (remainingRoots S Z) K) (hYr : LiftsAt P r Y 0)
    (hY : ToralSteps P (remainingRoots S Z) Y l) : ToralSteps P S (W + Y) ((r, Z) :: l) := by
  rw [ToralSteps]
  have hl := hW.add hYr
  rw [add_zero] at hl
  refine ⟨⟨hZ, hl⟩, Y, ⟨fun i hi => ?_, hYd⟩, hY⟩
  rw [LinearMap.add_apply, hWv i hi, zero_add]

private theorem regular_cons {S : Set D.I} {r : ℚ} {Z : ToralPoint D k} {W Y : ToralPoint D K}
    (hW : LiftsAt P r W Z) (hWv : ∀ i ∈ remainingRoots S Z, W (D.datum.root i) = 0)
    (hYr : LiftsAt P r Y 0) (hYreg : ∀ i ∈ remainingRoots S Z, Y (D.datum.root i) ≠ 0) :
    ∀ i ∈ S, (W + Y) (D.datum.root i) ≠ 0 := by
  intro i hi
  by_cases hz : Z (D.datum.root i) = 0
  · have hi' : i ∈ remainingRoots S Z := ⟨hi, hz⟩
    rw [LinearMap.add_apply, hWv i hi', zero_add]
    exact hYreg i hi'
  · intro h0
    have hl := hW.add hYr
    rw [add_zero] at hl
    obtain ⟨hm, he⟩ := hl (D.datum.root i)
    apply hz
    rw [← he, P.ker_reduce]
    change (r : WithTop ℚ) < P.val ((W + Y) (D.datum.root i))
    rw [h0, AddValuation.map_zero]
    exact WithTop.coe_lt_top r

section Recursion

variable (Φ : ℚ → ToralPoint D k → ToralPoint D K)

private theorem liftTail_spec (hu : IsUnit (Nat.card D.datum.weylGroup : k))
    (hΦ1 : ∀ r Z, ¬ ringChar k ∣ r.den → LiftsAt P r (Φ r Z) Z)
    (hΦ2 : ∀ r Z (S : Set D.I), (∀ i ∈ S, Z (D.datum.root i) = 0) →
      ∀ i ∈ S, Φ r Z (D.datum.root i) = 0)
    (l : ToralLabel D k) (S : Set D.I) (hf : ToralFlag S (derivedToral S k) l)
    (ht : ∀ z ∈ l, ¬ ringChar k ∣ z.1.den) (ho : l.Pairwise (fun x y => x.1 < y.1)) :
    ToralSteps P S (liftTail Φ S l) l ∧ liftTail Φ S l ∈ derivedToral S K ∧
      (∀ i ∈ S, liftTail Φ S l (D.datum.root i) ≠ 0) ∧
      ∀ q, (∀ p ∈ l, q < p.1) → LiftsAt P q (liftTail Φ S l) 0 := by
  induction l generalizing S with
  | nil =>
    rw [ToralFlag] at hf
    subst hf
    rw [liftTail, ToralSteps]
    exact ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun i hi => hi.elim, fun q _ => LiftsAt.zero q⟩
  | cons z l ih =>
    obtain ⟨r, Z⟩ := z
    rw [ToralFlag] at hf
    obtain ⟨hZ, hZV, -, hf'⟩ := hf
    have hpair := List.pairwise_cons.mp ho
    obtain ⟨hs, hd, hreg, hdeep⟩ := ih (remainingRoots S Z) hf'
      (fun z hz => ht z (List.mem_cons_of_mem _ hz)) hpair.2
    have hnK : ∀ T : Set D.I, (Nat.card (leviWeyl D T) : K) ≠ 0 :=
      fun T => cast_ne_zero P (order_ne_zero hu T)
    have hW : LiftsAt P r (proj S (Φ r Z)) Z :=
      proj_lifts (order_ne_zero hu S) (hΦ1 r Z (ht _ List.mem_cons_self)) hZV
    have hWv : ∀ i ∈ remainingRoots S Z, proj S (Φ r Z) (D.datum.root i) = 0 := by
      intro i hi
      rw [proj_root _ hi.1]
      exact hΦ2 r Z _ (fun j hj => hj.2) i hi
    have hYr : LiftsAt P r (liftTail Φ (remainingRoots S Z) l) 0 :=
      hdeep r (fun p hp => hpair.1 p hp)
    rw [liftTail]
    refine ⟨steps_cons hZ hW hWv hd hYr hs,
      derived_add (proj_derived (hnK S) _) (derived_mono (fun i hi => hi.1) hd),
      regular_cons hW hWv hYr hreg, fun q hq => ?_⟩
    have h := (hW.deep (hq _ List.mem_cons_self)).add
      (hdeep q (fun p hp => hq p (List.mem_cons_of_mem _ hp)))
    rwa [add_zero] at h

private theorem liftLabel_spec (hu : IsUnit (Nat.card D.datum.weylGroup : k))
    (hΦ1 : ∀ r Z, ¬ ringChar k ∣ r.den → LiftsAt P r (Φ r Z) Z)
    (hΦ2 : ∀ r Z (S : Set D.I), (∀ i ∈ S, Z (D.datum.root i) = 0) →
      ∀ i ∈ S, Φ r Z (D.datum.root i) = 0)
    (l : ToralLabel D k) (ha : ToralAdmissible l) : HasToralLabel P (liftLabel Φ l) l := by
  obtain ⟨ht, ho, hf⟩ := ha
  cases l with
  | nil =>
    rw [ToralFlag] at hf
    rw [liftLabel]
    refine ⟨fun i => absurd (hf ▸ Set.mem_univ i) (Set.notMem_empty i), ?_⟩
    rw [ToralSteps]
    exact ⟨rfl, hf⟩
  | cons z l =>
    obtain ⟨r, Z⟩ := z
    rw [ToralFlag] at hf
    obtain ⟨hZ, -, -, hf'⟩ := hf
    have hpair := List.pairwise_cons.mp ho
    obtain ⟨hs, hd, hreg, hdeep⟩ := liftTail_spec Φ hu hΦ1 hΦ2 l _ hf'
      (fun z hz => ht z (List.mem_cons_of_mem _ hz)) hpair.2
    have hW := hΦ1 r Z (ht _ List.mem_cons_self)
    have hWv : ∀ i ∈ remainingRoots Set.univ Z, Φ r Z (D.datum.root i) = 0 :=
      hΦ2 r Z _ (fun j hj => hj.2)
    have hYr := hdeep r (fun p hp => hpair.1 p hp)
    rw [liftLabel]
    exact ⟨fun i => regular_cons hW hWv hYr hreg i (Set.mem_univ i),
      steps_cons hZ hW hWv hd hYr hs⟩

private theorem changePoint_add (a : D.X ≃ₗ[ℤ] D.X) (f : K →ₗ[ℤ] K) (X Y : ToralPoint D K) :
    changePoint a f (X + Y) = changePoint a f X + changePoint a f Y := by
  ext χ
  simp [changePoint, weylPoint_apply]

private theorem remainingRoots_change (e : D.datum.Aut) {g : k →ₗ[ℤ] k}
    (hg : Function.Injective g) (S : Set D.I) (Z : ToralPoint D k) :
    remainingRoots (e.indexEquiv '' S) (changePoint e.weightEquiv g Z) =
      e.indexEquiv '' remainingRoots S Z := by
  rw [← remainingRoots_weyl]
  ext i
  simp only [remainingRoots, Set.mem_ofPred_eq, changePoint, LinearMap.comp_apply,
    map_eq_zero_iff _ hg]

private theorem liftTail_fixed (hn : ∀ T : Set D.I, (Nat.card (leviWeyl D T) : K) ≠ 0)
    (e : D.datum.Aut)
    (f : K →ₗ[ℤ] K) (g : ℚ → k →ₗ[ℤ] k) (hg : ∀ r, Function.Injective (g r))
    (hΦ : ∀ r Z, changePoint e.weightEquiv f (Φ r Z) = Φ r (changePoint e.weightEquiv (g r) Z))
    (l : ToralLabel D k) (S : Set D.I) (hS : e.indexEquiv '' S = S)
    (hl : changeLabel e.weightEquiv g l = l) :
    changePoint e.weightEquiv f (liftTail Φ S l) = liftTail Φ S l := by
  induction l generalizing S with
  | nil =>
    rw [liftTail]
    ext χ
    simp [changePoint, weylPoint_apply]
  | cons z l ih =>
    obtain ⟨r, Z⟩ := z
    obtain ⟨hz, hl'⟩ := List.cons.inj hl
    have hZ : changePoint e.weightEquiv (g r) Z = Z := (Prod.mk.inj hz).2
    have hS' : e.indexEquiv '' remainingRoots S Z = remainingRoots S Z := by
      rw [← remainingRoots_change e (hg r), hS, hZ]
    rw [liftTail, changePoint_add, ih _ hS' hl',
      proj_change (hn S) e hS, hΦ, hZ]

private theorem liftLabel_fixed (hn : ∀ T : Set D.I, (Nat.card (leviWeyl D T) : K) ≠ 0)
    (e : D.datum.Aut)
    (f : K →ₗ[ℤ] K) (g : ℚ → k →ₗ[ℤ] k) (hg : ∀ r, Function.Injective (g r))
    (hΦ : ∀ r Z, changePoint e.weightEquiv f (Φ r Z) = Φ r (changePoint e.weightEquiv (g r) Z))
    (l : ToralLabel D k) (hl : changeLabel e.weightEquiv g l = l) :
    changePoint e.weightEquiv f (liftLabel Φ l) = liftLabel Φ l := by
  cases l with
  | nil =>
    rw [liftLabel]
    ext χ
    simp [changePoint, weylPoint_apply]
  | cons z l =>
    obtain ⟨r, Z⟩ := z
    obtain ⟨hz, hl'⟩ := List.cons.inj hl
    have hZ : changePoint e.weightEquiv (g r) Z = Z := (Prod.mk.inj hz).2
    have hU : e.indexEquiv '' Set.univ = Set.univ := by
      rw [Set.image_univ, Equiv.range_eq_univ]
    have hS' : e.indexEquiv '' remainingRoots Set.univ Z = remainingRoots Set.univ Z := by
      rw [← remainingRoots_change e (hg r), hU, hZ]
    rw [liftLabel, changePoint_add, liftTail_fixed Φ hn e f g hg hΦ l _ hS' hl', hΦ, hZ]

end Recursion

end ToralLift

open ToralLift in
/-- Given the equivariance of the multiplicative sections of the graded lines,
every admissible flag has a lift fixed by every compatible pair of lattice and
field transformations fixing the flag. -/
theorem toralLift_of_tameEquivariance (hsec : TameEquivarianceStatement.{s,t}) :
    ToralLiftStatement.{u,v,w,s,t} := by
  intro D k _ _ F _ _ _ _ A B P H _ hW hu l ha
  classical
  let := Fintype.ofFinite H
  have hHk : (Fintype.card H : AlgebraicClosure k) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card]
    exact hu.ne_zero
  have hHK : (Fintype.card H : B.tameField) ≠ 0 := cast_ne_zero P.graded hHk
  have hWu : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k) := by
    obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le hW
    rw [hm, Nat.cast_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  have hchar : ringChar (AlgebraicClosure k) = ringChar k :=
    (Algebra.ringChar_eq k (AlgebraicClosure k)).symm
  let Φ : ℚ → ToralPoint D (AlgebraicClosure k) → ToralPoint D B.tameField := fun r Z =>
    if hr : ¬ ringChar k ∣ r.den then avgLift P.graded H r (P.sectionAt r hr) Z else 0
  have hΦ1 : ∀ r Z, ¬ ringChar (AlgebraicClosure k) ∣ r.den → LiftsAt P.graded r (Φ r Z) Z := by
    intro r Z hr
    rw [hchar] at hr
    simp only [Φ, hr, not_false_eq_true, ↓reduceDIte]
    exact avgLift_lifts hHk (P.reduce_sectionAt r hr) Z
  have hΦ2 : ∀ r Z (S : Set D.I), (∀ i ∈ S, Z (D.datum.root i) = 0) →
      ∀ i ∈ S, Φ r Z (D.datum.root i) = 0 := by
    intro r Z S hZ i hi
    by_cases hr : ¬ ringChar k ∣ r.den
    · simp only [Φ, hr, not_false_eq_true, ↓reduceDIte]
      exact avgLift_root hW (cast_ne_zero P.graded (order_ne_zero hWu S)) hZ i hi
    · simp only [Φ, hr, ↓reduceDIte, LinearMap.zero_apply]
  refine ⟨liftLabel Φ l, liftLabel_spec Φ hWu hΦ1 hΦ2 l ha, ?_⟩
  intro τ σ hσ e he hl
  refine liftLabel_fixed Φ (fun T => cast_ne_zero P.graded (order_ne_zero hWu T)) e
    (tameValues σ) τ.onGrade τ.onGrade_injective ?_ l hl
  intro r Z
  by_cases hr : ¬ ringChar k ∣ r.den
  · simp only [Φ, hr, not_false_eq_true, ↓reduceDIte]
    have h1 := avgLift_weyl (P := P.graded) (sec := P.sectionAt r hr) (⟨e, he⟩ : H) Z
    rw [latticeHom_apply] at h1
    change (tameValues σ).comp (weylPoint e.weightEquiv _) = _
    rw [h1, avgLift_map hHK (tameValues σ) (τ.onGrade r) (fun z => hsec P τ σ hσ r hr z)]
    rfl
  · simp only [Φ, hr, ↓reduceDIte]
    ext χ
    simp [changePoint, weylPoint_apply]

/-- Every admissible flag of toral labels has a lift fixed by every compatible
pair of lattice and field transformations fixing the flag. -/
theorem toralLift : ToralLiftStatement.{u,v,w,s,t} :=
  toralLift_of_tameEquivariance tameEquivariance.{s,t}

end Langlands.Endoscopy.Weighted
