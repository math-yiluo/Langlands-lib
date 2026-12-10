import Langlands.Cohomology.ArtinComparison.ComplexChartHullApproximation
import Langlands.Cohomology.AnalyticCoefficientSeries
import Langlands.Cohomology.IncreasingOpenCohomology

/-! # The difference equation for sections along a holomorphic hull exhaustion -/

noncomputable section

open CategoryTheory Opposite Set TopologicalSpace Topology
open Langlands.AlgebraicGeometry.CoherentSheaves
open Langlands.Cohomology.OpenMayerVietoris (exhaustionInterior monotone_exhaustionInterior)
open Stacks.SheafOfModules

namespace Langlands.Cohomology.ArtinComparison

variable {X : TopCat.{0}} {d : ℕ} {e : X → Fin d → ℂ} {O : X.Sheaf CommRingCat.{0}}
  (C : AnalyticSectionCoordinates O e)

local notation "Rings" => LocallyFreeRank.toRingSheaf X O

local instance (M : SheafOfModules.{0} Rings) (U : Opens X) :
    Module (O.obj.obj (op U)) (ToType (M.val.obj (op U))) :=
  inferInstanceAs (Module (ToType ((Rings).obj.obj (op U))) (ToType (M.val.obj (op U))))

private theorem res_add (M : SheafOfModules.{0} Rings) {U V : Opens X} (f : V ⟶ U)
    (s t : ToType (M.val.obj (op U))) :
    res M f (s + t) = res M f s + res M f t :=
  map_add (M.val.map f.op).hom s t

private theorem res_sub (M : SheafOfModules.{0} Rings) {U V : Opens X} (f : V ⟶ U)
    (s t : ToType (M.val.obj (op U))) :
    res M f (s - t) = res M f s - res M f t :=
  map_sub (M.val.map f.op).hom s t

private theorem res_res_le (M : SheafOfModules.{0} Rings) {U V W : Opens X}
    (h : V ≤ U) (g : W ≤ V) (s : ToType (M.val.obj (op U))) :
    res M (homOfLE g) (res M (homOfLE h) s) = res M (homOfLE (g.trans h)) s :=
  res_res M (homOfLE h) (homOfLE g) s

private theorem resR_resR_le {U V W : Opens X} (h : V ≤ U) (g : W ≤ V)
    (s : O.obj.obj (op U)) :
    resR Rings (homOfLE g) (resR Rings (homOfLE h) s) = resR Rings (homOfLE (g.trans h)) s :=
  resR_resR Rings (homOfLE h) (homOfLE g) s

set_option backward.isDefEq.respectTransparency false in
private theorem exists_transition_matrix (M : SheafOfModules.{0} Rings) [IsCoherent M]
    {G J A : Opens X} {K : Set X}
    (hK : IsCompact K) (hfixed : coordinateHolomorphicHull e K = K)
    (hKG : K ⊆ (G : Set X)) (hKJ : K ⊆ (J : Set X)) (hAK : (A : Set X) ⊆ K)
    {m p : Type} [Fintype m] [Fintype p] (u : m → ToType (M.val.obj (op G)))
    [Epi (freeToOver M u)] (z : p → ToType (M.val.obj (op J))) :
    ∃ T : Matrix m p (O.obj.obj (op A)),
      (fun j => res M (homOfLE (hAK.trans hKJ)) (z j)) =
        moduleRowMul (fun i => res M (homOfLE (hAK.trans hKG)) (u i)) T ∧
      ∃ B > (0 : ℝ), ∀ (x : A) (i : m), ∑ j, ‖C.atPoint x (T i j)‖ ≤ B := by
  have hKW : K ⊆ ((G ⊓ J : Opens X) : Set X) := fun _ hx => ⟨hKG hx, hKJ hx⟩
  have hlift (j : p) :
      ∃ c : m → O.obj.obj (op A), res M (homOfLE (hAK.trans hKJ)) (z j) =
        ∑ i, c i • res M (homOfLE (hAK.trans hKG)) (u i) ∧
      ∀ i, ∃ b ≥ (0 : ℝ), ∀ x : A, ‖C.atPoint x (c i)‖ ≤ b := by
    obtain ⟨L, hLW, hKL, c, hc⟩ := exists_freeToOver_coefficients_near_hull C M
      (inf_le_left : G ⊓ J ≤ G) u hK hfixed hKW
      (res M (homOfLE (inf_le_right : G ⊓ J ≤ J)) (z j))
    have hAL : A ≤ L := hAK.trans hKL
    refine ⟨fun i => resR Rings (homOfLE hAL) (c i), ?_, fun i => ?_⟩
    · have h := congrArg (res M (homOfLE hAL)) hc
      simpa only [res_res_le, res_sum_smul] using h
    · obtain ⟨f, hf, he⟩ := C.exists_analytic (U := L) (c i)
      obtain ⟨b, hb⟩ := (hK.image C.isOpenEmbedding.continuous).exists_bound_of_continuousOn
        (hf.continuousOn.mono (image_mono hKL))
      refine ⟨max b 0, le_max_right _ _, fun x => ?_⟩
      change ‖C.eval A (O.obj.map (homOfLE hAL).op (c i)) x‖ ≤ _
      rw [C.eval_res, ← he]
      exact (hb (e x) ⟨x, hAK x.2, rfl⟩).trans (le_max_left _ _)
  choose c hc hb using hlift
  choose b hb₀ hb₁ using hb
  refine ⟨Matrix.of fun i j => c j i, funext hc, 1 + ∑ j, ∑ i, b j i, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => hb₀ j i)
  · intro x i
    calc
      _ ≤ ∑ j, ∑ l, b j l := Finset.sum_le_sum fun j _ =>
        (hb₁ j i x).trans (Finset.single_le_sum (fun l _ => hb₀ j l) (Finset.mem_univ i))
      _ ≤ _ := le_add_of_nonneg_left zero_le_one

set_option backward.isDefEq.respectTransparency false in
private theorem exists_section_with_small_coefficients (M : SheafOfModules.{0} Rings) [IsCoherent M]
    {G W A : Opens X} {K : Set X} (hK : IsCompact K) (hfixed : coordinateHolomorphicHull e K = K)
    (hWG : W ≤ G) (hKW : K ⊆ (W : Set X)) (hAK : (A : Set X) ⊆ K)
    {m : Type} [Fintype m] (u : m → ToType (M.val.obj (op G))) [Epi (freeToOver M u)]
    (s : ToType (M.val.obj (op W))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : ToType (M.val.obj (op G))) (v : Matrix m Unit (O.obj.obj (op A))),
      res M (homOfLE (hAK.trans hKW)) s - res M (homOfLE ((hAK.trans hKW).trans hWG)) t =
        moduleRowMul (fun i => res M (homOfLE ((hAK.trans hKW).trans hWG)) (u i)) v () ∧
      ∀ (x : A) (i : m) (j : Unit), ‖C.atPoint x (v i j)‖ ≤ ε := by
  obtain ⟨L, hLW, hKL, c, hc⟩ :=
    exists_freeToOver_coefficients_near_hull C M hWG u hK hfixed hKW s
  have hAL : A ≤ L := hAK.trans hKL
  have hAG : A ≤ G := (hAK.trans hKW).trans hWG
  have hcA : res M (homOfLE (hAK.trans hKW)) s =
      ∑ i, resR Rings (homOfLE hAL) (c i) • res M (homOfLE hAG) (u i) := by
    simpa only [res_res_le, res_sum_smul] using congrArg (res M (homOfLE hAL)) hc
  choose p hp using fun i => exists_global_scalar_approximation C hK hfixed hKL (c i) hε
  let t := ∑ i, resR Rings (homOfLE (le_top : G ≤ ⊤)) (p i) • u i
  let v : Matrix m Unit (O.obj.obj (op A)) := Matrix.of fun i _ =>
    resR Rings (homOfLE hAL) (c i) - resR Rings (homOfLE (le_top : A ≤ ⊤)) (p i)
  refine ⟨t, v, ?_, fun x i j => ?_⟩
  · rw [hcA]
    simp only [t, res_sum_smul, resR_resR_le, moduleRowMul, v, Matrix.of_apply, sub_smul,
      Finset.sum_sub_distrib]
  · change ‖C.eval A (O.obj.map (homOfLE hAL).op (c i) -
        O.obj.map (homOfLE (le_top : A ≤ ⊤)).op (p i)) x‖ ≤ ε
    rw [map_sub, Pi.sub_apply, C.eval_res, C.eval_res]
    exact (hp i ⟨x, hAL x.2⟩ (hAK x.2)).le

include C in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The difference map on sections of a coherent module along the interiors of
an exhaustion by compact holomorphic hulls is surjective. -/
theorem exists_sections_sub_of_hullExhaustion (M : SheafOfModules.{0} Rings) [IsCoherent M]
    (K : CompactExhaustion X) (hfixed : ∀ n, coordinateHolomorphicHull e (K n) = K n)
    (a : ∀ n, ToType (M.val.obj (op (exhaustionInterior K n)))) :
    ∃ b : ∀ n, ToType (M.val.obj (op (exhaustionInterior K n))),
      ∀ n, b n - res M (homOfLE (monotone_exhaustionInterior K (Nat.le_succ n))) (b (n + 1)) = a n := by
  let A := exhaustionInterior K
  have hA := monotone_exhaustionInterior K
  have hAK (n : ℕ) : (A n : Set X) ⊆ K n := interior_subset
  choose G hKG m hm u hu using fun n =>
    hasFiniteGeneratorsNear_coordinateHolomorphicHull C M (K.isCompact n) (hfixed n)
  let _ : ∀ n, Fintype (m n) := hm
  have hAG (n : ℕ) : A n ≤ G n := (hAK n).trans (hKG n)
  have hAG' (n : ℕ) : A n ≤ G (n + 1) := (hA (Nat.le_succ n)).trans (hAG (n + 1))
  let row (n : ℕ) (i : m n) := res M (homOfLE (hAG n)) (u n i)
  let nextRow (n : ℕ) (j : m (n + 1)) := res M (homOfLE (hAG' n)) (u (n + 1) j)
  have htrans (n : ℕ) :
      ∃ T : Matrix (m n) (m (n + 1)) (O.obj.obj (op (A n))),
        nextRow n = moduleRowMul (row n) T ∧
        ∃ B > (0 : ℝ), ∀ (x : A n) (i : m n), ∑ j, ‖C.atPoint x (T i j)‖ ≤ B := by
    have : Epi (freeToOver M (u n)) := hu n
    exact exists_transition_matrix C M (K.isCompact n) (hfixed n) (hKG n)
      ((K.subset (Nat.le_succ n)).trans (hKG (n + 1))) (hAK n) (u n) (u (n + 1))
  choose T hT B hB hbound using htrans
  let w : ℕ → ℝ := Nat.rec 1 (fun n r => r / B n)
  have hw (n : ℕ) : 0 < w n := by
    induction n with
    | zero => exact zero_lt_one
    | succ n ih => exact div_pos ih (hB n)
  have hBw (n : ℕ) : B n * w (n + 1) = w n := by
    change B n * (w n / B n) = w n
    rw [mul_comm, div_mul_cancel₀ _ (hB n).ne']
  let down (n : ℕ) := res M (homOfLE (hA (Nat.le_succ n)))
  have hstep (n : ℕ) (s : ToType (M.val.obj (op (G n)))) :
      ∃ (t : ToType (M.val.obj (op (G (n + 1)))))
        (v : Matrix (m (n + 1)) Unit (O.obj.obj (op (A n)))),
        res M (homOfLE (hAG n)) s - down n (a (n + 1)) - res M (homOfLE (hAG' n)) t =
          moduleRowMul (nextRow n) v () ∧
        ∀ (x : A n) (i : m (n + 1)) (j : Unit),
          ‖C.atPoint x (v i j)‖ ≤ (1 / 2 : ℝ) ^ n * w (n + 1) := by
    let W := (G n ⊓ A (n + 1)) ⊓ G (n + 1)
    have hWn : W ≤ G n := inf_le_left.trans inf_le_left
    have hWA : W ≤ A (n + 1) := inf_le_left.trans inf_le_right
    have hWG : W ≤ G (n + 1) := inf_le_right
    have hKW : K n ⊆ (W : Set X) := fun _ hx =>
      ⟨⟨hKG n hx, K.subset_interior_succ n hx⟩, hKG (n + 1) (K.subset (Nat.le_succ n) hx)⟩
    have : Epi (freeToOver M (u (n + 1))) := hu (n + 1)
    have hε : 0 < (1 / 2 : ℝ) ^ n * w (n + 1) :=
      mul_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n) (hw (n + 1))
    obtain ⟨t, v, hv, hsmall⟩ := exists_section_with_small_coefficients C M (K.isCompact n) (hfixed n)
      hWG hKW (hAK n) (u (n + 1))
      (res M (homOfLE hWn) s - res M (homOfLE hWA) (a (n + 1))) hε
    exact ⟨t, v, by simpa only [res_sub, res_res_le] using hv, hsmall⟩
  choose t v hstep_eq hsmall using hstep
  let s : ∀ n, ToType (M.val.obj (op (G n))) := Nat.rec 0 t
  let err (n : ℕ) := v n (s n)
  obtain ⟨c, hc⟩ := exists_coefficients_eq_transfer C hA
    (T := T) (v := err) B w (fun n => (hw n).le) hBw hbound (fun n => hsmall n (s n))
  let b (n : ℕ) := moduleRowMul (row n) (c n) ()
  have hnext (n : ℕ) : (fun i => down n (row (n + 1) i)) = nextRow n :=
    funext fun i => res_res_le M (hAG (n + 1)) (hA (Nat.le_succ n)) (u (n + 1) i)
  have hcorrect (n : ℕ) : b n - down n (b (n + 1)) = moduleRowMul (nextRow n) (err n) () := by
    let c' := (c (n + 1)).map (O.obj.map (homOfLE (hA (Nat.le_succ n))).op)
    have hrestrict : down n (b (n + 1)) = moduleRowMul (nextRow n) c' () := by
      have h := res_moduleRowMul M (homOfLE (hA (Nat.le_succ n))) (row (n + 1)) (c (n + 1))
      change (fun j => down n (moduleRowMul (row (n + 1)) (c (n + 1)) j)) =
        moduleRowMul (fun i => down n (row (n + 1) i)) c' at h
      rw [hnext] at h
      exact congrFun h ()
    have hb : b n = moduleRowMul (nextRow n) (err n + c') () := by
      change moduleRowMul (row n) (c n) () = _
      rw [hc n, ← moduleRowMul_assoc, ← hT n]
    rw [hrestrict, hb]
    simp only [moduleRowMul, Matrix.add_apply, add_smul, Finset.sum_add_distrib, add_sub_cancel_right]
  let sA (n : ℕ) := res M (homOfLE (hAG n)) (s n)
  have herr (n : ℕ) : sA n - down n (a (n + 1)) - down n (sA (n + 1)) =
      moduleRowMul (nextRow n) (err n) () := by
    change _ - _ - res M (homOfLE (hA (Nat.le_succ n)))
      (res M (homOfLE (hAG (n + 1))) (s (n + 1))) = _
    rw [res_res_le]
    exact hstep_eq n (s n)
  refine ⟨fun n => a n + sA n - b n, fun n => ?_⟩
  change a n + sA n - b n - res M (homOfLE (hA (Nat.le_succ n)))
    (a (n + 1) + sA (n + 1) - b (n + 1)) = a n
  rw [res_sub, res_add]
  change a n + sA n - b n - (down n (a (n + 1)) + down n (sA (n + 1)) - down n (b (n + 1))) = a n
  calc
    _ = a n + (sA n - down n (a (n + 1)) - down n (sA (n + 1)) -
        (b n - down n (b (n + 1)))) := by abel
    _ = a n := by rw [herr, hcorrect, sub_self, add_zero]

end Langlands.Cohomology.ArtinComparison
