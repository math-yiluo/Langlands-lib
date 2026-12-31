import Langlands.Stabilization.Local.WeightedPadic.AdjacentIntegral

/-! # Transport along a wall on a common dense open set -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open WeightedReal.RegularWeight
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v r

variable {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} {P Q T : ↥(parabolics R a)} {v : a}

namespace RationalChambers

/-- A gallery through the middle chamber changes no root sign twice. -/
def Between (T P Q : ↥(parabolics R a)) : Prop :=
  ∀ β ∈ R, (β ∈ T.val ↔ β ∈ Q.val) → (β ∈ T.val ↔ β ∈ P.val)

private theorem between_pos {x : a} (hx : T.val = posSet R x)
    (hv : IsAdjacentAlong R a P.val Q.val v) (h : 0 < ⟪v, x⟫) : Between T P Q := by
  obtain ⟨_, y, hy, hp⟩ := Finset.mem_filter.mp P.prop
  let y' : a := ⟨y, hy.1⟩
  have hn := simpleRoot_pos (h := y') (hp ▸ hv.1)
  intro β hβ hb
  by_cases he : ∀ t : ℝ, restrictedRoot a β ≠ t • v
  · exact hb.trans (hv.2.2 β hβ he).symm
  push Not at he
  obtain ⟨t, ht⟩ := he
  have mem (z : a) : β ∈ posSet R z ↔ 0 < t * ⟪v, z⟫ := by
    rw [posSet, Finset.mem_filter, and_iff_right hβ, ← real_inner_smul_left, ← ht, restrictedRoot,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rw [hx, hp]
  exact (mem x).trans ((mul_pos_iff_of_pos_right h).trans
    ((mem y').trans (mul_pos_iff_of_pos_right hn)).symm)

theorem between_adjacent (T : ↥(parabolics R a)) (hv : IsAdjacentAlong R a P.val Q.val v) :
    Between T P Q ∨ Between T Q P := by
  obtain ⟨_, x, hx, ht⟩ := Finset.mem_filter.mp T.prop
  let x' : a := ⟨x, hx.1⟩
  have hn : ⟪v, x'⟫ ≠ 0 := by
    obtain ⟨β, hb, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv.1).1
    have hz : v ≠ 0 := by
      obtain ⟨_, y, hy, hp⟩ := Finset.mem_filter.mp P.prop
      have hh := simpleRoot_pos (h := ⟨y, hy.1⟩) (hp ▸ hv.1)
      exact fun h => by simp [h] at hh
    rw [← he, restrictedRoot, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact hx.2 β (Finset.mem_powerset.mp (Finset.mem_filter.mp P.prop).1 hb) (he ▸ hz)
  rcases hn.lt_or_gt with h | h
  · exact Or.inr (between_pos (x := x') ht hv.symm (by rw [inner_neg_left, neg_pos]; exact h))
  · exact Or.inl (between_pos (x := x') ht hv h)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {C : RationalChambers L e R a} {τ : TemperedOmega.{u} M}
  {N : OpenSubgroup (rationalPoints X.G)} {D : C.Block τ} {S : Set (RealTorus Λ)}

private theorem base_arrows (h : C.HasStandardPairs τ N D S) (T : ↥(parabolics R a)) :
    ∃ i : D.K T.val →ₗ[ℂ] sections (C.chart T) e τ 0,
      IsStandardFamily C.baseChart (C.chart T) e τ N S D.incl i (fun s => D.J s T.val 0) ∧
      IsStandardFamily (C.chart T) C.baseChart e τ N S i D.incl (fun s => D.opp s T.val 0) := by
  obtain ⟨_, i, m, n, J, O, hi, hj, ho, _, _, hr, he⟩ := h.2.2.2.2.2.1 T
  have hz : C.shift 0 = 0 := rfl
  refine ⟨i, ⟨h.2.1, hi, m, J, hj, fun _ hs => (hr hs).1, fun s _ => ?_⟩,
    hi, h.2.1, n, O, ho, fun _ hs => (hr hs).2, fun s _ => ?_⟩
  · simpa only [hz, add_zero] using (he s 0).1
  · simpa only [hz, add_zero] using (he s 0).2

private theorem restrict_family {P Q : SourceLevi X M} {H K : Type}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
    {i : H →ₗ[ℂ] sections P e τ 0} {j : K →ₗ[ℂ] sections Q e τ 0}
    {A : RealTorus Λ → H →L[ℂ] K} {U : Set (RealTorus Λ)}
    (h : IsStandardFamily P Q e τ N S i j A) (hu : U ⊆ S) :
    IsStandardFamily P Q e τ N U i j A := by
  obtain ⟨hi, hj, m, J, hc, hr, he⟩ := h
  exact ⟨hi, hj, m, J, hc, hu.trans hr, fun _ hs => he _ (hu hs)⟩

/-- Two parameters give the same transition on the left for the forward
operators and the same transition on the right for the return products. -/
def CommonTransition (D : C.Block τ) (P Q : ↥(parabolics R a)) (s t : RealTorus Λ) : Prop :=
  ∃ (A : D.K P.val →L[ℂ] D.K Q.val) (Z : D.H →L[ℂ] D.H), ∀ x, x = s ∨ x = t →
    D.J x Q.val 0 = A.comp (D.J x P.val 0) ∧
    product a (D.J x) (D.opp x) Q.val 0 = product a (D.J x) (D.opp x) P.val 0 * Z

set_option maxHeartbeats 1100000 in
/-- Common transitions at generic points follow from the two composition laws
and invariance of the adjacent pair on the wall. -/
theorem generic_wall [CharZero F] (hst : StandardIntertwiningStatement.{u,v,0,0,0})
    (hc : StandardCompositionStatement.{u,v,r}) (hr : StandardReturnStatement.{u,v,r})
    (hΛ : FullLattice Λ) (h : C.HasStandardPairs τ N D S)
    (hv : IsAdjacentAlong R a P.val Q.val v) (hb : Between C.A.base P Q) :
    ∃ U : Set (RealTorus Λ), IsOpen U ∧ Dense U ∧ ∀ s ∈ U, ∀ l : StrongDual ℝ a,
      l v = 0 → s + C.shift l ∈ U → CommonTransition D P Q s (s + C.shift l) := by
  have : FiniteDimensional ℂ (D.K P.val) := (h.2.2.2.2.2.1 P).1
  have : FiniteDimensional ℂ (D.K Q.val) := (h.2.2.2.2.2.1 Q).1
  obtain ⟨i, hf, hg⟩ := base_arrows h P
  obtain ⟨j, hf', hg'⟩ := base_arrows h Q
  obtain ⟨A, V, ov, dv, ha, wa⟩ := exists_wall hst hΛ h.1 hf.2.1 hf'.2.1 hv
  obtain ⟨B, W, ow, dw, hb', wb⟩ := exists_wall hst hΛ h.1 hf'.2.1 hf.2.1 hv.symm
  let U := S ∩ (V ∩ W)
  have hu : U ⊆ S := Set.inter_subset_left
  have hv' : U ⊆ V := fun _ hx => hx.2.1
  have hw : U ⊆ W := fun _ hx => hx.2.2
  have reverse : Between Q P C.A.base := fun β hβ ht => ht.trans (hb β hβ ht.symm)
  have f := restrict_family hf hu
  have g := restrict_family hg hu
  have a₁ := restrict_family ha hv'
  have a₂ := restrict_family hb' hw
  obtain ⟨c, hcn, hcf⟩ := hc C τ hΛ N h.1 U C.A.base P Q hb D.incl i j _ _ _ f a₁
    (restrict_family hf' hu)
  obtain ⟨d, hdn, hcg⟩ := hc C τ hΛ N h.1 U Q P C.A.base reverse j i D.incl _ _ _ a₂ g
    (restrict_family hg' hu)
  have hrt := hr C τ hΛ N h.1 U P Q C.A.base i j D.incl _ _ _ _ a₁ a₂ g f
  refine ⟨U, h.2.2.1.inter (ov.inter ow),
    h.2.2.2.1.inter_of_isOpen_right (dv.inter_of_isOpen_right dw ow) (ov.inter ow), ?_⟩
  intro s hs l hl ht
  obtain ⟨Z, hZ⟩ := hrt s hs
  refine ⟨c⁻¹ • A s, (d⁻¹ * c⁻¹) • Z, ?_⟩
  intro x hx
  have hx' : x ∈ U ∧ A x = A s ∧ B x = B s := by
    rcases hx with rfl | rfl
    · exact ⟨hs, rfl, rfl⟩
    · exact ⟨ht, wa s (hv' hs) l hl (hv' ht), wb s (hw hs) l (by rw [map_neg, hl, neg_zero]) (hw ht)⟩
  have hf₀ : D.J x Q.val 0 = c⁻¹ • (A s).comp (D.J x P.val 0) := by
    rw [← hx'.2.1, hcf x hx'.1, inv_smul_smul₀ hcn]
  have hg₀ : D.opp x Q.val 0 = d⁻¹ • (D.opp x P.val 0).comp (B s) := by
    rw [← hx'.2.2, hcg x hx'.1, inv_smul_smul₀ hdn]
  refine ⟨hf₀, ?_⟩
  unfold product
  rw [hf₀, hg₀]
  ext y
  have he := DFunLike.congr_fun (hZ x hx'.1).2 y
  simp only [ContinuousLinearMap.comp_apply] at he
  simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
    smul_apply, map_smul, he, mul_smul]
  exact smul_comm _ _ _

end RationalChambers
end Langlands.Stabilization.Local.WeightedPadic
