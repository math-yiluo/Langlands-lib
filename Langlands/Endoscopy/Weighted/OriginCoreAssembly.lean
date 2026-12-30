import Langlands.Endoscopy.Weighted.OriginCoreDegree

/-! # The support property at the origin from the Iwasawa decomposition -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie Langlands.GroupScheme.Lie.FieldLie Matrix

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

attribute [local instance] affineBaseChange rootsFinite

/-- Some integral linear form on the characters vanishes on no root of the chart. -/
theorem Chart.exists_form_ne_zero (C : Chart R P) :
    ∃ τ : D.X →ₗ[ℤ] ℤ, ∀ a : R, τ (D.datum.root a) ≠ 0 := by
  obtain ⟨⟨_, _⟩, _, _⟩ := C.lattices
  have := C.p.toSplitPinning.isReduced
  set Q := C.p.toSplitPinning.rootDatum
  have hw (c : R) : C.L.weight (D.datum.root c) = Q.root (C.L.index.symm c) := by
    rw [← C.L.root, Equiv.apply_symm_apply]
  obtain ⟨ν, hν⟩ := ToralLeviDirection.exists_pairing_ne_zero Q.toLinearMap (S := R)
    (fun a => C.L.weight (D.datum.root a)) (fun a => by rw [hw]; exact Q.ne_zero _)
  refine ⟨(Q.toLinearMap.flip ν).comp C.L.weight.toLinearMap, fun a => ?_⟩
  simpa using hν a

open scoped Classical in
/-- **The support property at the origin from the Iwasawa decomposition.** -/
theorem Chart.originCore_of_iwasawa (e : C.RootElements) (he : e.Iwasawa) : C.OriginCore := by
  intro H H' θ₀ hH hH' hunit hθ₀ g hg
  obtain ⟨τ, hτ⟩ := C.exists_form_ne_zero
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℤ, 0 < N ∧ ∀ a : R, |τ (D.datum.root a)| < N := by
    have h0 : 0 ≤ ∑ a : R, |τ (D.datum.root a)| := Finset.sum_nonneg fun a _ => abs_nonneg _
    refine ⟨∑ a : R, |τ (D.datum.root a)| + 1, by omega, fun a => ?_⟩
    have h1 := Finset.single_le_sum (f := fun a : R => |τ (D.datum.root a)|)
      (fun a _ => abs_nonneg _) (Finset.mem_univ a)
    omega
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ a : R, θ₀ (D.datum.root a) < 1 + M := by
    refine ⟨(∑ a : R, |θ₀ (D.datum.root a)|).toNat, fun a => ?_⟩
    have h1 := Finset.single_le_sum (f := fun a : R => |θ₀ (D.datum.root a)|)
      (fun a _ => abs_nonneg _) (Finset.mem_univ a)
    have h2 := le_abs_self (θ₀ (D.datum.root a))
    omega
  -- a generic linear form refining `θ₀`
  have hθ (a : R) : (N • θ₀ + τ) (D.datum.root a) =
      N * θ₀ (D.datum.root a) + τ (D.datum.root a) := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have hne (a : R) : (N • θ₀ + τ) (D.datum.root a) ≠ 0 := by
    rw [hθ]
    obtain ⟨h1, h2⟩ := abs_lt.1 (hN a)
    rcases lt_trichotomy (θ₀ (D.datum.root a)) 0 with h | h | h
    · have := mul_le_mul_of_nonneg_left (show θ₀ (D.datum.root a) ≤ -1 by omega) hN0.le
      linarith
    · rw [h, mul_zero, zero_add]
      exact hτ a
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ θ₀ (D.datum.root a) by omega) hN0.le
      linarith
  have hpos (a : R) : 0 < (N • θ₀ + τ) (D.datum.root a) ↔
      (θ₀ (D.datum.root a) = 0 ∧ 0 < τ (D.datum.root a)) ∨ 0 < θ₀ (D.datum.root a) := by
    rw [hθ]
    obtain ⟨h1, h2⟩ := abs_lt.1 (hN a)
    rcases lt_trichotomy (θ₀ (D.datum.root a)) 0 with h | h | h
    · have := mul_le_mul_of_nonneg_left (show θ₀ (D.datum.root a) ≤ -1 by omega) hN0.le
      constructor
      · intro h'
        linarith
      · rintro (⟨h', -⟩ | h') <;> omega
    · rw [h, mul_zero, zero_add]
      constructor
      · intro h'
        exact Or.inl ⟨rfl, h'⟩
      · rintro (⟨-, h'⟩ | h')
        · exact h'
        · omega
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ θ₀ (D.datum.root a) by omega) hN0.le
      constructor
      · intro _
        exact Or.inr h
      · intro _
        linarith
  -- List the degree-zero roots positive for `τ`, then the roots of positive degree.
  obtain ⟨lM, hmemM, hnodupM⟩ : ∃ lM : List R,
      (∀ a, a ∈ lM ↔ θ₀ (D.datum.root a) = 0 ∧ 0 < τ (D.datum.root a)) ∧ lM.Nodup :=
    ⟨(Finset.univ.filter fun a : R => θ₀ (D.datum.root a) = 0 ∧ 0 < τ (D.datum.root a)).toList,
      fun a => by simp, Finset.nodup_toList _⟩
  have hnodup : (lM ++ bandList R θ₀ 1 M).Nodup := by
    refine List.Nodup.append hnodupM nodup_bandList ?_
    intro a h1 h2
    rw [hmemM] at h1
    rw [mem_bandList] at h2
    omega
  have hmem (a : R) : a ∈ lM ++ bandList R θ₀ 1 M ↔ 0 < (N • θ₀ + τ) (D.datum.root a) := by
    rw [List.mem_append, hmemM, mem_bandList, hpos a]
    have := hM a
    constructor
    · rintro (h | ⟨h1, -⟩)
      · exact Or.inl h
      · right
        omega
    · rintro (h | h)
      · exact Or.inl h
      · right
        omega
  obtain ⟨t, s, c, hc, hgeq⟩ := he (N • θ₀ + τ) hne (lM ++ bandList R θ₀ 1 M) hnodup hmem g
  rw [List.map_append, List.prod_append] at hgeq
  have hlM0 : ∀ a ∈ lM, θ₀ (D.datum.root a) = 0 := fun a ha => ((hmemM a).1 ha).1
  have hlN1 : ∀ a ∈ bandList R θ₀ 1 M, (1 : ℤ) ≤ θ₀ (D.datum.root a) := fun a ha => by
    have := (mem_bandList.1 ha).1
    push_cast at this
    exact this
  refine ⟨C.point t * (lM.map fun a => e.elem a (Multiplicative.ofAdd (s a))).prod, ?_, ?_⟩
  · rw [map_mul, Module.End.mul_apply,
      e.prod_adjoint_toral s lM (fun a ha => (hθ₀ a).1 (hlM0 a ha)), C.adjoint_point_toral]
  have e1 : (C.point t * (lM.map fun a => e.elem a (Multiplicative.ofAdd (s a))).prod)⁻¹ * g =
      ((bandList R θ₀ 1 M).map fun a => e.elem a (Multiplicative.ofAdd (s a))).prod * c := by
    rw [hgeq]
    group
  rw [e1]
  refine Subgroup.mul_mem _ ?_ hc
  -- the unipotent factor of positive degree carries `Y` to an integral vector
  have hx : adjoint C.G K (C.point t)⁻¹ (C.expand (H + H', 0)) = C.expand (H + H', 0) := by
    have h := C.adjoint_inv_apply_apply (C.point t) (C.expand (H + H', 0))
    rwa [C.adjoint_point_toral] at h
  have hg' : C.splitBound 0 0 (adjoint C.G K
      ((bandList R θ₀ 1 M).map fun a => e.elem a (Multiplicative.ofAdd (s a))).prod⁻¹
      (adjoint C.G K (lM.map fun a => e.elem a (Multiplicative.ofAdd (s a))).prod⁻¹
        (C.expand (H + H', 0)))) := by
    rw [hgeq] at hg
    simp only [mul_inv_rev, map_mul, Module.End.mul_apply, hx] at hg
    exact ((Subgroup.inv_mem _ hc) 0 _).1 hg
  set Y := adjoint C.G K (lM.map fun a => e.elem a (Multiplicative.ofAdd (s a))).prod⁻¹
    (C.expand (H + H', 0)) with hYdef
  have hY0 : Y ∈ C.deg θ₀ 0 := by
    have hx0 : C.expand (H + H', 0) ∈ C.deg θ₀ 0 := by
      have h := (C.hasWeight_toral (H + H')).mem_deg (θ := θ₀)
      rwa [map_zero] at h
    exact e.prod_inv_mem_deg s lM hlM0 hx0
  have hYint : C.splitBound 0 0 Y := by
    have h := e.prod_inv_sub_mem_above (m := 1) zero_le_one s (bandList R θ₀ 1 M) hlN1
      (C.deg_le_above (le_refl 0) hY0)
    rw [zero_add] at h
    exact C.splitBound_of_deg_zero hY0 h hg'
  have hdet : ∀ j : ℤ, 0 < j → ord (C.bracketMatrix θ₀ j Y).det = 0 := by
    intro j hj
    rw [hYdef, C.det_bracketMatrix_adjoint hj.ne' (H + H') _
      (fun X hX => e.prod_mem_deg s lM hlM0 hX)]
    refine Finset.prod_induction _ (fun z => ord z = 0) (fun a b ha hb => ?_) ?_ (fun b _ => ?_)
    · beta_reduce at ha hb ⊢
      rw [AddValuation.map_mul, ha, hb, add_zero]
    · exact AddValuation.map_one _
    · have hb0 : θ₀ (D.datum.root b.1) ≠ 0 := by
        rw [b.2]
        exact hj.ne'
      have hHb : H (D.datum.root b.1) ≠ 0 := fun h => hb0 ((hθ₀ b.1).2 h)
      have h1 := hunit b.1 hHb
      have h3 : ord (H (D.datum.root b.1)) < ord (H' (D.datum.root b.1)) := by
        rw [h1]
        exact hH' _
      rw [LinearMap.add_apply, AddValuation.map_add_eq_of_lt_left _ h3, h1]
  by_cases hd : e.degree = 0
  · refine Subgroup.list_prod_mem _ fun y hy => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
    exact e.elem_mem_of_degree_zero hd a _
  · have hσ := e.integral_of_band (by omega) hY0 hdet hYint M 1 le_rfl s hg'
    refine Subgroup.list_prod_mem _ fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact e.elem_mem a (hσ a ha)

/-- The support property at a good toral leading term follows from the Iwasawa decomposition of
charts at the origin. -/
theorem leadingAbsolute_of_originIwasawa (hI : OriginIwasawaStatement.{i,x,y,r,u}) :
    LeadingAbsoluteStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C W hW hu Z₀ X₀ d Z hL v g z x hg
  obtain ⟨e, he⟩ := hI C W hW
  exact C.leadingAbsolute_of_originCore (C.originCore_of_iwasawa e he) hu hL v g hg

end Langlands.Endoscopy.Weighted.Facet
