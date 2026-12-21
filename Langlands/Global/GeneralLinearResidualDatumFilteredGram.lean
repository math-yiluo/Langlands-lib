import Langlands.Global.GeneralLinearResidualDatumWallMultiplier

/-! # Products of height differences on packet Gram forms -/
noncomputable section
open Langlands.Analysis MeasureTheory NumberField
open scoped Classical InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ} {s : Fin b → ℂ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)
local notation "K" => ((Fin b → ℝ) → (Fin b → ℝ) → ℂ)
local notation "P" => (Fin b × Fin b)

/-- The first of the two differences induced on the Gram form. -/
def gramLeftDifference (u : Y) (c : ℂ) : K →ₗ[ℂ] K where
  toFun G y z := G (y + u) z - conj c * G y z
  map_add' G H := by funext y z; simp only [Pi.add_apply]; ring
  map_smul' a G := by funext y z; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- If the submodule is stable under translation in the second argument,
controlling just the first differences suffices to construct a new Gram
form in it that retains the given evaluation. -/
theorem exists_gram_of_left_differences {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (u : ι → Y) (c : ι → ℂ) (G : Finset ι → K)
    (hn : ∀ i ∈ J, heightShiftCharacter (u i) s ≠ c i)
    (hG : ∀ i ∈ J, ∀ I ⊆ J, i ∉ I → G (insert i I) = gramLeftDifference (u i) (c i) (G I))
    {v : Y → E} (w : E) (hp : ∀ y, ⟪w, v y⟫_ℂ = heightShiftCharacter y s)
    (he : (fun y z => ⟪v y, v z⟫_ℂ) = G ∅) (W : Submodule ℂ K)
    (hW : ∀ A ∈ W, ∀ t : Y, (fun y z => A y (z + t)) ∈ W) (hm : G J ∈ W) :
    ∃ (v' : Y → E) (w' : E), (∀ y, ⟪w', v' y⟫_ℂ = heightShiftCharacter y s) ∧
      (fun y z => ⟪v' y, v' z⟫_ℂ) ∈ W := by
  suffices h : ∀ I ⊆ J, ∀ W : Submodule ℂ K,
      (∀ A ∈ W, ∀ t : Y, (fun y z => A y (z + t)) ∈ W) → G I ∈ W →
      ∃ (v' : Y → E) (w' : E), (∀ y, ⟪w', v' y⟫_ℂ = heightShiftCharacter y s) ∧
        (fun y z => ⟪v' y, v' z⟫_ℂ) ∈ W from h _ Finset.Subset.rfl _ hW hm
  intro I
  induction I using Finset.induction_on with
  | empty => exact fun _ _ _ h => ⟨v, w, hp, he.symm ▸ h⟩
  | @insert i I hi ih =>
    intro hIJ U hU h
    have hiJ := hIJ (Finset.mem_insert_self i I)
    have hIJ' := (Finset.subset_insert i I).trans hIJ
    rw [hG i hiJ I hIJ' hi] at h
    let D := gramLeftDifference (u i) (c i)
    obtain ⟨V, a, hV, ha⟩ := ih hIJ' (U.comap D) (fun A hA t => hU (D A) hA t) h
    refine ⟨fun y => V (y + u i) - c i • V y,
      conj ((heightShiftCharacter (u i) s - c i)⁻¹) • a, ?_, ?_⟩
    · intro y
      rw [inner_smul_left, starRingEnd_self_apply, inner_sub_right, inner_smul_right, hV, hV,
        heightShiftCharacter_add, Pi.mul_apply, mul_comm (heightShiftCharacter y s), ← sub_mul,
        inv_mul_cancel_left₀ (sub_ne_zero.mpr (hn i hiJ))]
    · rw [← gramDifference_inner]
      exact U.sub_mem (hU (D (fun y z => ⟪V y, V z⟫_ℂ)) ha (u i)) (U.smul_mem (c i) ha)

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {C : DatumGramContour F a d hd} {g : Fin C.l → (Fin b → ℂ) → ℂ}
    {f : (Fin b → ℝ) → ℂ} {B : HeightIntervalChart b} {x : B.Centre}

theorem integrable_blockSum_plane (hc : C.HasCorootChart)
    (hB : B.MatchesRanks d) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hg : ∀ i, IsPolynomiallyBoundedCoefficient (fun v => g i (B.planeParameter x v)))
    (y z : Y) : Integrable (fun v => C.blockSum hc f g y z (B.planeParameter x v)) := by
  unfold blockSum
  apply integrable_finsetSum
  intro i _
  obtain ⟨hm, M, N, hM, hn⟩ := hg i
  have hi := C.integrable_weightedPlaneKernel hf hs i B hB x hm.aestronglyMeasurable hM N hn
  have ht := (weylHeightTest_differentiable (C.weylOrder hc i) y z).continuous.comp
    (B.continuous_planeParameter x)
  apply hi.mul_bdd ht.aestronglyMeasurable (c := ‖weylHeightTest (C.weylOrder hc i) y z (B.planeParameter x 0)‖)
  filter_upwards with v
  apply le_of_eq
  apply norm_weylHeightTest_eq
  intro j
  rw [B.planeParameter_re_realSlots, B.planeParameter_re_realSlots]

theorem groupedEntry_leftDifference (hc : C.HasCorootChart)
    (hB : B.MatchesRanks d) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hg : ∀ i, IsPolynomiallyBoundedCoefficient (fun v => g i (B.planeParameter x v)))
    (u : Y) (c : ℂ) :
    B.groupedEntry x (C.blockSum hc f (fun i z => (heightShiftCharacter u z - c) * g i z)) =
      gramLeftDifference u c (B.groupedEntry x (C.blockSum hc f g)) := by
  have hi := integrable_blockSum_plane hc hB hf hs hg
  have he (y z : Y) (s : Z) :
      C.blockSum hc f (fun i w => (heightShiftCharacter u w - c) * g i w) y z s =
      C.blockSum hc f g (y + u) z s - c * C.blockSum hc f g y z s := by
    simp only [blockSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [weylHeightTest, heightShiftCharacter_add, Pi.mul_apply]
    ring
  funext y z
  change conj (∫ v, C.blockSum hc f _ y z (B.planeParameter x v)) = _
  simp_rw [he]
  rw [integral_sub (hi _ _) ((hi _ _).const_mul c), integral_const_mul, map_sub, map_mul]
  rfl

/-- Pass from a bound on a multiplied integral to a Gram form with the
same evaluation. Only the original plane needs estimates for partial
products of the multiplier. -/
theorem exists_gram_of_wallMultiplier (hc : C.HasCorootChart)
    (hB : B.MatchesRanks d) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    {J : Finset (Fin b × Fin b)} {t : Fin b × Fin b → ℝ}
    (hn : wallMultiplier J t s ≠ 0)
    (hg : ∀ I ⊆ J, ∀ i, IsPolynomiallyBoundedCoefficient (fun v =>
      wallMultiplier I t (B.planeParameter x v) * g i (B.planeParameter x v)))
    {V : Y → E} (w : E) (hp : ∀ y, ⟪w, V y⟫_ℂ = heightShiftCharacter y s)
    {m : ℂ} (he : (fun y z => ⟪V y, V z⟫_ℂ) = m • B.groupedEntry x (C.blockSum hc f g))
    (W : Submodule ℂ K) (hW : ∀ A ∈ W, ∀ t : Y, (fun y z => A y (z + t)) ∈ W)
    (hm : B.groupedEntry x (C.blockSum hc f (fun i z => wallMultiplier J t z * g i z)) ∈ W) :
    ∃ (V' : Y → E) (w' : E), (∀ y, ⟪w', V' y⟫_ℂ = heightShiftCharacter y s) ∧
      (fun y z => ⟪V' y, V' z⟫_ℂ) ∈ W := by
  let u : P → Y := fun p : P => Pi.single p.1 (t p) - Pi.single p.2 (t p)
  let c := fun p : P => Complex.exp (-(t p : ℂ))
  let R := fun (I : Finset P) (i : Fin C.l) (z : Z) => wallMultiplier I t z * g i z
  let G := fun I => m • B.groupedEntry x (C.blockSum hc f (R I))
  refine exists_gram_of_left_differences J u c G ?_ ?_ w hp ?_ W hW (W.smul_mem m hm)
  · intro p hp
    unfold u
    rw [heightShiftCharacter_pair]
    exact sub_ne_zero.mp (Finset.prod_ne_zero_iff.mp hn p hp)
  · intro p hp I hi hpi
    have hstep : R (insert p I) = fun i z => (heightShiftCharacter (u p) z - c p) * R I i z := by
      funext i z
      simp only [R, wallMultiplier, Finset.prod_insert hpi, u, c, heightShiftCharacter_pair, mul_assoc]
    unfold G
    rw [hstep, groupedEntry_leftDifference hc hB hf hs (g := R I) (hg I hi), map_smul]
  · simpa only [G, R, wallMultiplier, Finset.prod_empty, one_mul] using he

theorem HasDominantBounds.exists_gram_of_segment {α : Type*} {L : Fin b → α}
    (H : C.HasDominantBounds g L) (hc : C.HasCorootChart)
    (hB : B.MatchesRanks d) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    {y : B.Centre} {δ : ℝ} (hδ : 0 < δ)
    (hx : Antitone (B.realSlots x)) (hy : Antitone (B.realSlots y))
    (hxl : ∀ p ∈ dominantPairs L, s p.1 - s p.2 = 1 → 1 + δ ≤ B.realSlots x p.1 - B.realSlots x p.2)
    (hyl : ∀ p ∈ dominantPairs L, 1 + δ ≤ B.realSlots y p.1 - B.realSlots y p.2)
    {V : Y → E} (w : E) (hp : ∀ z, ⟪w, V z⟫_ℂ = heightShiftCharacter z s)
    {m : ℂ} (he : (fun u v => ⟪V u, V v⟫_ℂ) = m • B.groupedEntry y (C.blockSum hc f g))
    (W : Submodule ℂ K) (hW : ∀ A ∈ W, ∀ t : Y, (fun u v => A u (v + t)) ∈ W)
    (hm : ∀ G, C.HasRegularPlaneSegment G x y → B.groupedEntry x (C.blockSum hc f G) ∈ W) :
    ∃ (V' : Y → E) (w' : E), (∀ z, ⟪w', V' z⟫_ℂ = heightShiftCharacter z s) ∧
      (fun u v => ⟪V' u, V' v⟫_ℂ) ∈ W := by
  let J := (dominantPairs L).filter fun p => s p.1 - s p.2 ≠ 1
  have hJ : J ⊆ dominantPairs L := Finset.filter_subset _ _
  obtain ⟨t, ht⟩ := exists_wallMultiplier_ne_zero (J := J) (s := s)
    (fun _ h => (Finset.mem_filter.mp h).2)
  refine exists_gram_of_wallMultiplier hc hB hf hs ht ?_ w hp he W hW ?_
  · intro I hi i
    obtain ⟨G, hreg, hG⟩ := H.multiplier_segment hδ hy hy (hi.trans hJ) t
      (fun p h => hyl p (Finset.mem_sdiff.mp h).1) hyl
    simpa only [hG] using hreg.left i
  · have hgap (p) (h : p ∈ dominantPairs L \ J) : 1 + δ ≤ B.realSlots x p.1 - B.realSlots x p.2 := by
      obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp h
      exact hxl p hp (Classical.byContradiction fun h => hn (Finset.mem_filter.mpr ⟨hp, h⟩))
    obtain ⟨G, hreg, hG⟩ := H.multiplier_segment hδ hx hy hJ t hgap hyl
    have hh := hm G hreg
    rw [← hreg.entry_eq hc hB hf hs] at hh
    simpa only [HeightIntervalChart.groupedEntry, blockSum, hG] using hh

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
