import Langlands.Endoscopy.Weighted.DiagramActions
import Langlands.LinearAlgebra.RootDatumEllipticDescent

/-! # Proof that the diagram transport gives based, equivariant actions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard CentralProjection
open scoped TensorProduct

universe u v

namespace DiagramActionsProof

open Langlands.LinearAlgebra.RootDatumEllipticDescent

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}

/-! ### Automorphisms of a root datum -/

theorem idx_mul {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {Q : RootDatum ι M N}
    (x y : Q.Aut) (l : ι) : (x * y).indexEquiv l = x.indexEquiv (y.indexEquiv l) := rfl

theorem idx_one {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {Q : RootDatum ι M N}
    (l : ι) : (1 : Q.Aut).indexEquiv l = l := rfl

theorem cw_symm_mul {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {Q : RootDatum ι M N}
    (x y : Q.Aut) (v : N) :
    (x * y).coweightEquiv.symm v = x.coweightEquiv.symm (y.coweightEquiv.symm v) := by
  rw [LinearEquiv.symm_apply_eq, coweightEquiv_mul_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

theorem mem_of_image_eq {α : Type*} (e : α ≃ α) {S : Set α} (h : e '' S = S) (x : α) :
    e x ∈ S ↔ x ∈ S := by
  have := e.injective.mem_set_image (s := S) (a := x)
  rwa [h] at this

/-! ### The quotient map and the twist -/

/-- The quotient map is invariant under the twist: `y - θ y` lies in its kernel. -/
theorem π_twist (T : DiagramTorusMaps D D' E A B) (y : D.Y) :
    T.π (diagramTwist (D := D) T.θ y) = T.π y := by
  have h := (T.quotient.kernel (y - diagramTwist (D := D) T.θ y)).2 ⟨1, one_pos, y, one_smul _ _⟩
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

theorem π_twist_pow (T : DiagramTorusMaps D D' E A B) (l : ℕ) (y : D.Y) :
    T.π ((diagramTwist (D := D) T.θ ^ l) y) = T.π y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [pow_succ, LinearEquiv.mul_apply, ih, π_twist]

/-- The quotient map sends the norm of `x` over `m` twists to `m • π x`. -/
theorem π_norm (T : DiagramTorusMaps D D' E A B) (m : ℕ) (x : D.Y) :
    T.π (diagramNorm (D := D) T.θ m x) = m • T.π x := by
  simp only [diagramNorm, map_sum, π_twist_pow, Finset.sum_const, Finset.card_range]

theorem twist_pow_fixed (T : DiagramTorusMaps D D' E A B) (l : ℕ) (y : E.Y) :
    (diagramTwist (D := D) T.θ ^ l) (T.f y) = T.f y := by
  induction l with
  | zero => rfl
  | succ l ih => rw [pow_succ, LinearEquiv.mul_apply, T.fixed, ih]

/-! ### Coroot images and Cartan integers -/

variable (P : DiagramRootTable T)

theorem multiplier_pos (i : A.I) : 0 < P.multiplier i := by
  unfold DiagramRootTable.multiplier
  have : 0 < (P.row i).normFactor := by
    cases P.row i <;> simp [DiagramRootCase.normFactor]
  exact Nat.mul_pos this (P.positive i)

/-- The composite `π ∘ f ∘ e₂` sends the matched coroot to the multiplier times the
image of the coroot under `e₁`. -/
theorem coroot_image (i : A.I) :
    T.π (T.f (T.e₂ (B.datum.coroot (P.matchRoot i)))) =
      P.multiplier i • T.e₁ (A.datum.coroot i) := by
  rw [P.secondCoroot, map_nsmul, π_norm, P.firstCoroot, DiagramRootTable.multiplier]
  simp only [smul_smul]
  congr 1
  ring

/-- Evaluation of matched roots on vectors with the same image in the quotient torus. -/
theorem root_transfer (i : A.I) (y : A.Y) (y' : B.Y)
    (h : T.π (T.f (T.e₂ y')) = T.e₁ y) :
    A.datum.toLinearMap (A.datum.root i) y =
      (P.multiplier i : ℤ) * B.datum.toLinearMap (B.datum.root (P.matchRoot i)) y' := by
  have hsum : diagramRootSum (D := D) T.θ (P.d i) (P.ambient i) (T.f (T.e₂ y')) =
      (P.d i : ℤ) * D.datum.toLinearMap (D.datum.root (P.ambient i)) (T.f (T.e₂ y')) := by
    simp only [diagramRootSum, twist_pow_fixed, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [P.firstRoot i _ y h, hsum, P.secondRoot, DiagramRootTable.multiplier]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- Comparison of the Cartan integers of the two summands, weighted by multipliers. -/
theorem cartan (i l : A.I) :
    (P.multiplier l : ℤ) * A.datum.pairing i l =
      (P.multiplier i : ℤ) * B.datum.pairing (P.matchRoot i) (P.matchRoot l) := by
  have h := root_transfer P i (P.multiplier l • A.datum.coroot l)
    (B.datum.coroot (P.matchRoot l)) (by rw [coroot_image, map_nsmul])
  rw [map_nsmul] at h
  simpa only [RootPairing.root_coroot_eq_pairing, nsmul_eq_mul] using h

/-! ### Reducedness of coroots -/

/-- Positive multiples of two coroots of a reduced root datum agree only for equal
coroots and equal multiples. -/
theorem coroot_reduced (A : BasedDatum.{0,0,0}) {j l : A.I} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : p • A.datum.coroot j = q • A.datum.coroot l) : j = l ∧ p = q := by
  have hdep : ¬ LinearIndependent ℤ ![A.datum.flip.root j, A.datum.flip.root l] := by
    rw [LinearIndependent.pair_iff]
    push Not
    refine ⟨p, -q, ?_, fun h0 => by omega⟩
    change (p : ℤ) • A.datum.coroot j + (-(q : ℤ)) • A.datum.coroot l = 0
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, h]
  have hne : A.datum.coroot l ≠ 0 := A.datum.ne_zero' l
  rcases RootPairing.IsReduced.eq_or_eq_neg (P := A.datum.flip) j l hdep with h1 | h1
  · change A.datum.coroot j = A.datum.coroot l at h1
    have hjl : j = l := A.datum.coroot.injective h1
    refine ⟨hjl, ?_⟩
    rw [h1, ← Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℤ q, ← sub_eq_zero, ← sub_smul,
      smul_eq_zero] at h
    rcases h with h | h
    · omega
    · exact absurd h hne
  · change A.datum.coroot j = -A.datum.coroot l at h1
    rw [h1, smul_neg, neg_eq_iff_add_eq_zero, ← add_smul] at h
    rw [← Nat.cast_smul_eq_nsmul ℤ, smul_eq_zero] at h
    rcases h with h | h
    · omega
    · exact absurd h hne

/-- A positive multiple of `e₁ α∨_j` that is the image of a matched coroot
determines the index and the multiplier. -/
theorem coroot_match {l j : A.I} {c : ℕ} (hc : 0 < c)
    (h : T.π (T.f (T.e₂ (B.datum.coroot (P.matchRoot l)))) = c • T.e₁ (A.datum.coroot j)) :
    l = j ∧ P.multiplier l = c := by
  rw [coroot_image, ← map_nsmul T.e₁, ← map_nsmul T.e₁] at h
  exact coroot_reduced A (multiplier_pos P l) hc (T.inj₁ h)

/-- The root matching intertwines the reflection permutations and preserves multipliers. -/
theorem matchRoot_reflectionPerm (i l : A.I) :
    P.matchRoot (A.datum.reflectionPerm i l) =
        B.datum.reflectionPerm (P.matchRoot i) (P.matchRoot l) ∧
      P.multiplier (A.datum.reflectionPerm i l) = P.multiplier l := by
  set l' := P.matchRoot.symm (B.datum.reflectionPerm (P.matchRoot i) (P.matchRoot l)) with hl'
  have hF : T.π (T.f (T.e₂ (B.datum.coroot (P.matchRoot l')))) =
      P.multiplier l • T.e₁ (A.datum.coroot (A.datum.reflectionPerm i l)) := by
    rw [hl', Equiv.apply_symm_apply, ← B.datum.reflectionPerm_coroot,
      ← A.datum.reflectionPerm_coroot]
    simp only [map_sub, map_zsmul, coroot_image, RootPairing.root_coroot_eq_pairing, smul_sub]
    rw [sub_right_inj]
    simp only [← Nat.cast_smul_eq_nsmul ℤ, smul_smul]
    congr 1
    rw [mul_comm, ← cartan P i l]
  obtain ⟨h1, h2⟩ := coroot_match P (multiplier_pos P l) hF
  refine ⟨?_, ?_⟩
  · rw [← h1, hl', Equiv.apply_symm_apply]
  · rw [← h1]
    exact h2

/-! ### Weyl groups under the root matching -/

/-- Every Weyl element of the second datum is matched by one of the first. -/
theorem exists_weyl_conj {w : B.datum.Aut} (hw : w ∈ B.datum.weylGroup) :
    ∃ u ∈ A.datum.weylGroup, ∀ l, P.matchRoot (u.indexEquiv l) = w.indexEquiv (P.matchRoot l) := by
  induction hw using RootPairing.weylGroup.induction with
  | mem j =>
    refine ⟨RootPairing.Equiv.reflection A.datum (P.matchRoot.symm j),
      A.datum.reflection_mem_weylGroup _, fun l => ?_⟩
    simp only [RootPairing.Equiv.reflection_indexEquiv]
    rw [(matchRoot_reflectionPerm P _ l).1, Equiv.apply_symm_apply]
  | one => exact ⟨1, one_mem _, fun l => rfl⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨u, hu, hu'⟩ := ihx
    obtain ⟨u', hu'', hu'''⟩ := ihy
    exact ⟨u * u', mul_mem hu hu'', fun l => by rw [idx_mul, idx_mul, hu', hu''']⟩

/-- Multipliers are invariant under the Weyl group of the first datum. -/
theorem multiplier_weyl {u : A.datum.Aut} (hu : u ∈ A.datum.weylGroup) (l : A.I) :
    P.multiplier (u.indexEquiv l) = P.multiplier l := by
  induction hu using RootPairing.weylGroup.induction generalizing l with
  | mem i => exact (matchRoot_reflectionPerm P i l).2
  | one => rfl
  | mul x y hx hy ihx ihy => rw [idx_mul, ihx, ihy]

/-! ### The Weyl-corrected actions -/

/-- The transport identity for `π ∘ f ∘ e₂` derived from the lift. -/
theorem transport_lift {C : DiagramAmbient P H G} {a : A.datum.Aut} {b : B.datum.Aut}
    {d : D'.datum.Aut} {h : H.datum.Aut} {g : G.datum.Aut}
    (tr : DiagramTransport C a b d h g) (y : B.Y) :
    T.π (T.f (T.e₂ ((tr.w₂.val * b).coweightEquiv.symm y))) =
      (tr.w'.val * d).coweightEquiv.symm (T.π (T.f (T.e₂ y))) := by
  have h1 := tr.endoscopic (C.h.symm (T.e₂ y))
  rw [LinearEquiv.apply_symm_apply, tr.second, LinearEquiv.apply_symm_apply] at h1
  rw [← h1, tr.quotient]

/-- The Weyl-corrected actions are intertwined by the root matching and preserve multipliers. -/
theorem transport_matchRoot {C : DiagramAmbient P H G} {a : A.datum.Aut} {b : B.datum.Aut}
    {d : D'.datum.Aut} {h : H.datum.Aut} {g : G.datum.Aut}
    (tr : DiagramTransport C a b d h g) (l : A.I) :
    P.matchRoot ((tr.w₁.val * a).indexEquiv l) = (tr.w₂.val * b).indexEquiv (P.matchRoot l) ∧
      P.multiplier ((tr.w₁.val * a).indexEquiv l) = P.multiplier l := by
  set l' := P.matchRoot.symm ((tr.w₂.val * b).indexEquiv (P.matchRoot l)) with hl'
  have hk : T.π (T.f (T.e₂ (B.datum.coroot (P.matchRoot l')))) =
      P.multiplier l • T.e₁ (A.datum.coroot ((tr.w₁.val * a).indexEquiv l)) := by
    rw [hl', Equiv.apply_symm_apply, coroot_indexEquiv, transport_lift P tr, coroot_image,
      map_nsmul, tr.first, ← coroot_indexEquiv]
  obtain ⟨h1, h2⟩ := coroot_match P (multiplier_pos P l) hk
  refine ⟨?_, ?_⟩
  · rw [← h1, hl', Equiv.apply_symm_apply]
  · rw [← h1]
    exact h2

/-- Removing the Weyl corrections: the based actions are intertwined and preserve
multipliers. -/
theorem based_of_transport {C : DiagramAmbient P H G} {a : A.datum.Aut} {b : B.datum.Aut}
    {d : D'.datum.Aut} {h : H.datum.Aut} {g : G.datum.Aut}
    (ha : a.indexEquiv '' A.simple = A.simple) (hb : b.indexEquiv '' B.simple = B.simple)
    (tr : DiagramTransport C a b d h g) :
    (∀ i, P.matchRoot (a.indexEquiv i) = b.indexEquiv (P.matchRoot i)) ∧
      ∀ i, P.multiplier (a.indexEquiv i) = P.multiplier i := by
  obtain ⟨u, hu, hu'⟩ := exists_weyl_conj P (inv_mem tr.w₂.2)
  have hv : ∀ l, P.matchRoot ((u * tr.w₁.val).indexEquiv (a.indexEquiv l)) =
      b.indexEquiv (P.matchRoot l) := by
    intro l
    rw [idx_mul, hu', ← idx_mul tr.w₁.val a, (transport_matchRoot P tr l).1, idx_mul,
      ← idx_mul, inv_mul_cancel, idx_one]
  have hbased : u * tr.w₁.val ∈ basedAutomorphisms A.datum A.base := by
    intro i
    obtain ⟨j, rfl⟩ := a.indexEquiv.surjective i
    have hA : ∀ x, x ∈ A.base.support ↔ x ∈ A.simple := fun x => Iff.rfl
    rw [hA, hA, ← P.matchRoot.symm_apply_apply ((u * tr.w₁.val).indexEquiv (a.indexEquiv j)),
      hv, mem_of_image_eq _ ha]
    have hm : ∀ x, P.matchRoot x ∈ B.simple ↔ x ∈ A.simple := by
      intro x
      have := P.matchRoot.injective.mem_set_image (s := A.simple) (a := x)
      rwa [P.based] at this
    rw [← hm (P.matchRoot.symm _), Equiv.apply_symm_apply, mem_of_image_eq _ hb]
    exact (hm j).symm
  have hv1 : u * tr.w₁.val = 1 :=
    congrArg Subtype.val (weyl_eq_one_of_mem_based A.base ⟨_, mul_mem hu tr.w₁.2⟩ hbased)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := hv i
    rwa [hv1, idx_one] at this
  · rw [← multiplier_weyl P tr.w₁.2 (a.indexEquiv i), ← idx_mul, (transport_matchRoot P tr i).2]

/-- The first conclusion of `DiagramActionsStatement`. -/
theorem diagramBasedActions (C : DiagramAmbient P H G) {Γ : Type v} [Group Γ]
    (a : Γ →* A.datum.Aut) (b : Γ →* B.datum.Aut) (d : Γ →* D'.datum.Aut)
    (h : Γ →* H.datum.Aut) (g : Γ →* G.datum.Aut)
    (ha : ∀ σ, (a σ).indexEquiv '' A.simple = A.simple)
    (hb : ∀ σ, (b σ).indexEquiv '' B.simple = B.simple)
    (htr : ∀ σ, Nonempty (DiagramTransport C (a σ) (b σ) (d σ) (h σ) (g σ))) :
    DiagramBasedActions P a b where
  first := ha
  second := hb
  intertwine σ := (based_of_transport P (ha σ) (hb σ) (htr σ).some).1
  scale σ := (based_of_transport P (ha σ) (hb σ) (htr σ).some).2

/-! ### Scalar extension to a field of characteristic zero -/

section Field

variable (k : Type u) [Field k] [CharZero k]

theorem baseChange_injective {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →ₗ[ℤ] N) (hf : Function.Injective f) : Function.Injective (f.baseChange k) :=
  Module.Flat.lTensor_preserves_injective_linearMap f hf

/-- If the coroots span rationally, their scalar extensions span over any field of
characteristic zero. -/
theorem span_coroot_tmul {A : BasedDatum.{0,0,0}} (hA : DiagramSemisimple A) :
    Submodule.span k (Set.range fun i => (1 : k) ⊗ₜ[ℤ] A.datum.coroot i) = ⊤ := by
  set W := Submodule.span k (Set.range fun i => (1 : k) ⊗ₜ[ℤ] A.datum.coroot i)
  let φ : ℚ ⊗[ℤ] A.Y →ₗ[ℤ] k ⊗[ℤ] A.Y :=
    LinearMap.rTensor A.Y ((Algebra.linearMap ℚ k).restrictScalars ℤ)
  have hφ1 : ∀ y : A.Y, φ ((1 : ℚ) ⊗ₜ[ℤ] y) = (1 : k) ⊗ₜ[ℤ] y := by
    intro y
    change ((Algebra.linearMap ℚ k).restrictScalars ℤ (1 : ℚ)) ⊗ₜ[ℤ] y = _
    rw [LinearMap.restrictScalars_apply, Algebra.linearMap_apply, map_one]
  have hφ : ∀ v ∈ Submodule.span ℚ (A.coroots Set.univ), φ v ∈ W := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, -, rfl⟩ := hx
      apply Submodule.subset_span
      exact ⟨i, (hφ1 _).symm⟩
    | zero => simp [W.zero_mem]
    | add x y _ _ hx hy =>
      rw [map_add]
      exact W.add_mem hx hy
    | smul c x _ hx =>
      rw [map_rat_smul]
      exact W.smul_of_tower_mem c hx
  rw [eq_top_iff]
  rintro x -
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    have hy : (1 : ℚ) ⊗ₜ[ℤ] y ∈ Submodule.span ℚ (A.coroots Set.univ) := by
      rw [hA.2]
      trivial
    have h1 := hφ _ hy
    rw [hφ1] at h1
    have h2 : c ⊗ₜ[ℤ] y = c • ((1 : k) ⊗ₜ[ℤ] y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h2]
    exact W.smul_mem c h1
  | add x y hx hy => exact W.add_mem hx hy

omit [CharZero k] in
theorem tmul_nsmul' {M : Type*} [AddCommGroup M] (n : ℕ) (y : M) :
    (1 : k) ⊗ₜ[ℤ] (n • y) = n • ((1 : k) ⊗ₜ[ℤ] y) :=
  map_nsmul (TensorProduct.mk ℤ k M 1) n y

/-- Equivariance of the semisimple block of a splitting. -/
theorem semisimple_equivariant (C : DiagramAmbient P H G) (hA : DiagramSemisimple A)
    {s : (k ⊗[ℤ] A.Y) ≃ₗ[k] k ⊗[ℤ] B.Y}
    {z : DiagramCenter k D' ≃ₗ[k] DiagramCenter k H × DiagramCenter k G}
    (hs : IsDiagramSplitting k C s z) {a : A.datum.Aut} {b : B.datum.Aut}
    (hint : ∀ i, P.matchRoot (a.indexEquiv i) = b.indexEquiv (P.matchRoot i))
    (hsc : ∀ i, P.multiplier (a.indexEquiv i) = P.multiplier i) (x : k ⊗[ℤ] A.Y) :
    s (a.coweightEquiv.symm.baseChange ℤ k _ _ x) =
      b.coweightEquiv.symm.baseChange ℤ k _ _ (s x) := by
  let Φ : k ⊗[ℤ] B.Y →ₗ[k] k ⊗[ℤ] D'.Y := T.π.toIntLinearMap.baseChange k ∘ₗ
    C.g.baseChange k ∘ₗ (C.e.comp T.e₂.toIntLinearMap).baseChange k
  have hΦ : ∀ x, Φ (s x) = T.e₁.toIntLinearMap.baseChange k x := by
    intro x
    have := hs x 0
    simpa [Φ, diagramSecondCoordinates, diagramFirstCoordinates, LinearMap.coprod_apply]
      using this
  have hΦinj : Function.Injective Φ := by
    intro v w hvw
    obtain ⟨x, rfl⟩ := s.surjective v
    obtain ⟨x', rfl⟩ := s.surjective w
    rw [hΦ, hΦ] at hvw
    rw [baseChange_injective k T.e₁.toIntLinearMap T.inj₁ hvw]
  have hsα : ∀ i, P.multiplier i • s ((1 : k) ⊗ₜ[ℤ] A.datum.coroot i) =
      (1 : k) ⊗ₜ[ℤ] B.datum.coroot (P.matchRoot i) := by
    intro i
    apply hΦinj
    rw [map_nsmul, hΦ]
    simp only [Φ, LinearMap.comp_apply, LinearMap.baseChange_tmul,
      AddMonoidHom.coe_toIntLinearMap, C.lift, coroot_image P, tmul_nsmul']
  have hmult : ∀ i, ((P.multiplier i : ℕ) : k) ≠ 0 :=
    fun i => Nat.cast_ne_zero.mpr (multiplier_pos P i).ne'
  have key : s.toLinearMap ∘ₗ (a.coweightEquiv.symm.baseChange ℤ k _ _).toLinearMap =
      (b.coweightEquiv.symm.baseChange ℤ k _ _).toLinearMap ∘ₗ s.toLinearMap := by
    apply LinearMap.ext_on_range (span_coroot_tmul k hA)
    intro i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    apply smul_right_injective (k ⊗[ℤ] B.Y) (hmult i)
    simp only [Nat.cast_smul_eq_nsmul]
    rw [← map_nsmul (b.coweightEquiv.symm.baseChange ℤ k _ _), hsα, LinearEquiv.baseChange_tmul,
      LinearEquiv.baseChange_tmul, ← coroot_indexEquiv, ← coroot_indexEquiv, ← hint, ← hsc, hsα]
  exact LinearMap.congr_fun key x

/-! ### Weyl groups on connected centres -/

/-- Weyl elements fix the cocharacters of the connected centre. -/
theorem weyl_central {Q : BasedDatum.{0,0,0}} {w : Q.datum.Aut} (hw : w ∈ Q.datum.weylGroup)
    {x : Q.Y} (hx : x ∈ centralLattice Q) : w.coweightEquiv.symm x = x := by
  induction hw using RootPairing.weylGroup.induction with
  | mem i =>
    rw [LinearEquiv.symm_apply_eq, RootPairing.Equiv.reflection_coweightEquiv,
      RootPairing.coreflection_apply]
    have : Q.datum.root' i x = 0 := by
      rw [centralLattice, Submodule.mem_iInf] at hx
      exact LinearMap.mem_ker.mp (hx i)
    rw [this, zero_smul, sub_zero]
  | one =>
    rw [LinearEquiv.symm_apply_eq]
    rfl
  | mul a c _ _ iha ihc => rw [cw_symm_mul, ihc, iha]

theorem weyl_mul_central {Q : BasedDatum.{0,0,0}} {w : Q.datum.Aut} (hw : w ∈ Q.datum.weylGroup)
    (c : Q.datum.Aut) (x : centralLattice Q) :
    (w * c).coweightEquiv.symm (x : Q.Y) = (diagramCenterAction Q c x : Q.Y) := by
  rw [cw_symm_mul]
  exact weyl_central hw (diagramCenterAction Q c x).2

/-- Equivariance of the central block of a splitting. -/
theorem center_equivariant (C : DiagramAmbient P H G)
    {s : (k ⊗[ℤ] A.Y) ≃ₗ[k] k ⊗[ℤ] B.Y}
    {z : DiagramCenter k D' ≃ₗ[k] DiagramCenter k H × DiagramCenter k G}
    (hs : IsDiagramSplitting k C s z) {a : A.datum.Aut} {b : B.datum.Aut}
    {d : D'.datum.Aut} {h : H.datum.Aut} {g : G.datum.Aut}
    (tr : DiagramTransport C a b d h g) (y : DiagramCenter k D') :
    z ((diagramCenterAction D' d).baseChange k y) =
      ((diagramCenterAction H h).baseChange k (z y).1,
        (diagramCenterAction G g).baseChange k (z y).2) := by
  let W' := ((tr.w'.val * d).coweightEquiv.symm.toLinearMap.baseChange k :
    k ⊗[ℤ] D'.Y →ₗ[k] k ⊗[ℤ] D'.Y)
  let Ψ : DiagramCenter k H × DiagramCenter k G →ₗ[k] k ⊗[ℤ] D'.Y :=
    T.π.toIntLinearMap.baseChange k ∘ₗ C.g.baseChange k ∘ₗ diagramCentralSum k C
  have hΨ : ∀ y, Ψ (z y) = (centralLattice D').subtype.baseChange k y := by
    intro y
    have := hs 0 y
    simpa [Ψ, diagramSecondCoordinates, diagramFirstCoordinates, LinearMap.coprod_apply]
      using this
  have hΨinj : Function.Injective Ψ := by
    intro p q hpq
    obtain ⟨y, rfl⟩ := z.surjective p
    obtain ⟨y', rfl⟩ := z.surjective q
    rw [hΨ, hΨ] at hpq
    rw [baseChange_injective k _ (centralLattice D').injective_subtype hpq]
  have kH : ∀ m : centralLattice H,
      T.π (C.g (C.e (C.h (diagramCenterAction H h m : H.Y)))) =
        (tr.w'.val * d).coweightEquiv.symm (T.π (C.g (C.e (C.h (m : H.Y))))) := by
    intro m
    rw [C.lift, C.lift, ← weyl_mul_central tr.wH.2, ← tr.endoscopic, tr.quotient]
  have kG : ∀ m : centralLattice G,
      T.π (C.g (diagramCenterAction G g m : G.Y)) =
        (tr.w'.val * d).coweightEquiv.symm (T.π (C.g (m : G.Y))) := by
    intro m
    rw [← weyl_mul_central tr.wG.2, ← tr.fixed, tr.quotient]
  have kΨ : ∀ p : DiagramCenter k H × DiagramCenter k G,
      Ψ ((diagramCenterAction H h).baseChange k p.1, (diagramCenterAction G g).baseChange k p.2) =
        W' (Ψ p) := by
    rintro ⟨u, v⟩
    simp only [Ψ, LinearMap.comp_apply, diagramCentralSum, LinearMap.coprod_apply, map_add]
    congr 1
    · induction u using TensorProduct.inductionOn with
      | tmul c m =>
        simp only [W', LinearMap.baseChange_tmul, LinearMap.comp_apply,
          AddMonoidHom.coe_toIntLinearMap, Submodule.subtype_apply, LinearEquiv.coe_coe, kH]
      | add x x' hx hx' => simp only [map_add, hx, hx']
    · induction v using TensorProduct.inductionOn with
      | tmul c m =>
        simp only [W', LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
          Submodule.subtype_apply, LinearEquiv.coe_coe, kG]
      | add x x' hx hx' => simp only [map_add, hx, hx']
  have kD : ∀ y : DiagramCenter k D',
      (centralLattice D').subtype.baseChange k ((diagramCenterAction D' d).baseChange k y) =
        W' ((centralLattice D').subtype.baseChange k y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul c m =>
      simp only [W', LinearMap.baseChange_tmul, Submodule.subtype_apply, LinearEquiv.coe_coe,
        weyl_mul_central tr.w'.2]
    | add x x' hx hx' => simp only [map_add, hx, hx']
  apply hΨinj
  rw [hΨ, kD, ← hΨ, ← kΨ]

end Field

end DiagramActionsProof

open DiagramActionsProof in
/-- The diagram transport gives based actions on the matched roots and
equivariant blocks of every splitting in characteristic zero. -/
theorem diagramActions : DiagramActionsStatement.{u, v} := by
  intro D D' E A B H G T P C hA _ Γ _ a b d h g ha hb htr
  refine ⟨diagramBasedActions P C a b d h g ha hb htr, ?_⟩
  intro k _ _ s z hs σ
  have hσ := based_of_transport P (ha σ) (hb σ) (htr σ).some
  exact ⟨semisimple_equivariant P k C hA hs (hσ.1) (hσ.2),
    center_equivariant P k C hs (htr σ).some⟩

end Langlands.Endoscopy.Weighted
