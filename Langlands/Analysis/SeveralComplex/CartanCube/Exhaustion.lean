import Langlands.Analysis.SeveralComplex.CartanCube.LiftStep

/-! # Lifting sections over a union of cubes

Let `Y ⊆ σ → ℂ` be open and the union of closed cubes `C 0, C 1, …` with `C m` contained in the
interior of `C (m + 1)`. For a locally surjective morphism `p : G → F` of coherent sheaves over
`Y` (assuming Oka's coherence of the structure sheaf), every section of `F` over `Y` lifts to a
section of `G` over `Y` (`exists_lift_of_exhaustion`).

The proof follows the classical route through Theorems A' and B on the cubes (`cube_engine`),
arranged so that no closure-of-modules theorem is needed:

1. choose generators `ν m` of the kernel `N` of `p` near `C (m + 1)`, and transition matrices
   `a m` with `ν (m + 1) = ν m · a m` near `C (m + 1)` (Theorem B for `N`); their products
   `transProd k a j m = a j ⋯ a (m - 1)` (for `j ≤ m`) are exactly compatible:
   `a j · transProd k a (j + 1) m = transProd k a j m` for `j < m`;
2. construct recursively lifts `T m` near `C m` with `T (m + 1) - T m = ν m · d m` near `C m`
   and `transProd k a j m · d m` of size at most `2⁻ᵐ` on `C j` for all `j ≤ m`
   (`exists_next_stage`);
3. on the interior of `C j` put `B j = ∑_{m ≥ j} transProd k a j m · d m`, a uniformly
   convergent series of holomorphic maps, and `S j = T j + ν j · B j`. The compatibility of the
   transition products gives `B j = d j + a j · B (j + 1)`, hence `S (j + 1) = S j` on the
   interior of `C j`, and the `S j` glue to the required lift. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open Set TopologicalSpace Filter

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- **Lifting of sections over a union of cubes.** -/
theorem exists_lift_of_exhaustion (hOka : OkaProperty (stdHol (σ → ℂ))) {Y : Opens (σ → ℂ)}
    (C : ℕ → Cube σ) (hC : ∀ m, (C m).toSet ⊆ interior (C (m + 1)).toSet)
    (hCY : ∀ m, (C m).toSet ⊆ Y) (hYC : ∀ x ∈ Y, ∃ m, x ∈ (C m).toSet)
    {G F : CSheaf (stdHol (σ → ℂ))} (p : G.Hom F) (hG : Coherent G Y) (hF : Coherent F Y)
    (hp : LocSurj p Y) (t : F.M Y) : ∃ s : G.M Y, p.app Y s = t := by
  classical
  have hN : Coherent (CSheaf.ker p) Y := coherent_ker p hG hF
  have eng : ∀ {H : CSheaf (stdHol (σ → ℂ))}, Coherent H Y → ∀ m,
      HasGens H (C m).toSet ∧ HasSyz H (C m).toSet :=
    fun hH m => cube_engine hOka _ Y _ hH (C m) le_rfl (hCY m)
  have hmono1 : ∀ m, (C m).toSet ⊆ (C (m + 1)).toSet := fun m => (hC m).trans interior_subset
  have hmono : ∀ {j m : ℕ}, j ≤ m → (C j).toSet ⊆ (C m).toSet := by
    intro j m hjm
    induction m, hjm using Nat.le_induction with
    | base => exact subset_rfl
    | succ m _ ih => exact ih.trans (hmono1 m)
  /- generators of the kernel near `C (m + 1)` -/
  choose U hU k ν hν using fun m => (eng hN (m + 1)).1
  /- transition matrices -/
  have htr : ∀ m, ∃ (O : Opens (σ → ℂ)) (h₁ : O ≤ U m) (h₂ : O ≤ U (m + 1)),
      (C (m + 1)).toSet ⊆ O ∧
        ∃ A : Matrix (Fin (k m)) (Fin (k (m + 1))) ((stdHol (σ → ℂ)).sec O),
        ∀ l, G.res h₂ (kerVal p _ (ν (m + 1) l)) = ∑ i, A i l • G.res h₁ (kerVal p _ (ν m i)) := by
    intro m
    have hUU : U m ⊓ U (m + 1) ≤ U m := inf_le_left
    have hUU' : U m ⊓ U (m + 1) ≤ U (m + 1) := inf_le_right
    obtain ⟨O, hO', hCO, A, hA⟩ := (eng hN (m + 1)).2.tuple
      (show (C (m + 1)).toSet ⊆ (U m ⊓ U (m + 1) : Opens (σ → ℂ)) from
        fun x hx => ⟨hU m hx, hU (m + 1) (hmono1 (m + 1) hx)⟩) ((hν m).resT hUU)
      ((CSheaf.ker p).resT hUU' (ν (m + 1)))
    refine ⟨O, hO'.trans hUU, hO'.trans hUU', hCO, A, fun l => ?_⟩
    have := congrArg (kerVal p O) (congrFun hA l)
    simpa [CSheaf.resT, CSheaf.tupMul, map_sum, map_smul, G.res_res] using this
  choose O hO₁ hO₂ hCO Asec hAsec using htr
  let a : ∀ m, (σ → ℂ) → Fin (k m) → Fin (k (m + 1)) → ℂ :=
    fun m z i l => extFun (O m) (Asec m i l) z
  have ha : ∀ m, DifferentiableOn ℂ (a m) (O m) := fun m =>
    differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun l => differentiableOn_extFun _
  have hAd : ∀ j m, j ≤ m → DifferentiableOn ℂ (transProd k a j m) (C j).toSet :=
    fun j m hjm => differentiableOn_transProd k a (fun m' h1 _ => (ha m').mono
      ((hmono (show j ≤ m' + 1 by omega)).trans (hCO m'))) hjm
  /- bounds for the transition products -/
  have hbd : ∀ j m, ∃ M : ℝ, 0 ≤ M ∧
      (j ≤ m → ∀ z ∈ (C j).toSet, ‖transProd k a j m z‖ ≤ M) := by
    intro j m
    by_cases hjm : j ≤ m
    · obtain ⟨M, hM⟩ := (C j).isCompact_toSet.exists_bound_of_continuousOn
        (hAd j m hjm).continuousOn
      exact ⟨max M 0, le_max_right _ _, fun _ z hz => (hM z hz).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun h => absurd h hjm⟩
  choose M hM0 hM using hbd
  have hsum0 : ∀ m, 0 ≤ ∑ j ∈ Finset.range (m + 1), M j m :=
    fun m => Finset.sum_nonneg fun j _ => hM0 j m
  have hden : ∀ m, 0 < ((k m : ℝ) + 1) * (1 + ∑ j ∈ Finset.range (m + 1), M j m) :=
    fun m => mul_pos (by positivity) (by linarith [hsum0 m])
  let ε : ℕ → ℝ := fun m =>
    (1 / 2 : ℝ) ^ m / (((k m : ℝ) + 1) * (1 + ∑ j ∈ Finset.range (m + 1), M j m))
  have hε : ∀ m, 0 < ε m := fun m => div_pos (by positivity) (hden m)
  have hεmul : ∀ m, ((k m : ℝ) + 1) * (1 + ∑ j ∈ Finset.range (m + 1), M j m) * ε m =
      (1 / 2 : ℝ) ^ m := fun m => by
    simp only [ε]
    rw [mul_div_assoc', mul_div_cancel_left₀ _ (hden m).ne']
  /- the recursion -/
  have hstep : ∀ m (S : LiftStage C p t m), ∃ (S' : LiftStage C p t (m + 1))
      (D : Opens (σ → ℂ)) (h₁ : D ≤ S.W) (h₂ : D ≤ S'.W) (h₃ : D ≤ U m)
      (d : (σ → ℂ) → Fin (k m) → ℂ) (hd : DifferentiableOn ℂ d D),
      (C m).toSet ⊆ D ∧ (∀ z ∈ (C m).toSet, ‖d z‖ ≤ ε m) ∧
      G.res h₂ S'.T - G.res h₁ S.T = ∑ i, vecOfFun D d hd i • G.res h₃ (kerVal p _ (ν m i)) :=
    fun m S => exists_next_stage hp (hmono1 m) (hCY (m + 1)) (eng hG (m + 1)).1
      (eng hF (m + 1)).2 (eng hN m).2 (hU m) (hν m) (hε m) S
  choose next D hD₁ hD₂ hD₃ d hd hCD hdε hDeq using hstep
  obtain ⟨W0, hW0, hCW0, -, T0, hT0⟩ :=
    exists_lift_near p hp (hCY 0) (eng hG 0).1 (eng hF 0).2 (hCY 0) t
  let S0 : LiftStage C p t 0 := ⟨W0, hCW0, hW0, T0, hT0⟩
  let st : ∀ m, LiftStage C p t m := fun m =>
    Nat.rec (motive := fun m => LiftStage C p t m) S0 (fun m S => next m S) m
  let dd : ∀ m, (σ → ℂ) → Fin (k m) → ℂ := fun m => d m (st m)
  have hdd_diff : ∀ m, DifferentiableOn ℂ (dd m) (D m (st m)) := fun m => hd m (st m)
  have hdd_bd : ∀ m, ∀ z ∈ (C m).toSet, ‖dd m z‖ ≤ ε m := fun m => hdε m (st m)
  /- the correction series -/
  let e : ∀ j, ℕ → (σ → ℂ) → Fin (k j) → ℂ := fun j m z =>
    if j ≤ m then mv (transProd k a j m z) (dd m z) else 0
  have he_bd : ∀ j m, ∀ z ∈ (C j).toSet, ‖e j m z‖ ≤ (1 / 2 : ℝ) ^ m := by
    intro j m z hz
    by_cases hjm : j ≤ m
    · simp only [e, ite_eq_left hjm]
      have h1 := hM j m hjm z hz
      have h2 := hdd_bd m z (hmono hjm hz)
      have h3 : M j m ≤ ∑ j' ∈ Finset.range (m + 1), M j' m :=
        Finset.single_le_sum (fun j' _ => hM0 j' m) (Finset.mem_range.2 (by omega))
      calc ‖mv (transProd k a j m z) (dd m z)‖
          ≤ k m * ‖transProd k a j m z‖ * ‖dd m z‖ := norm_mv_le _ _
        _ ≤ ((k m : ℝ) + 1) * (1 + ∑ j' ∈ Finset.range (m + 1), M j' m) * ε m := by
          refine mul_le_mul ?_ h2 (norm_nonneg _) (hden m).le
          exact mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) ^ m := hεmul m
    · simp only [e, ite_eq_right hjm, norm_zero]
      positivity
  have hgeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) := summable_geometric_two
  have hsumm : ∀ j, ∀ z ∈ (C j).toSet, Summable (fun m => e j m z) := fun j z hz =>
    Summable.of_norm_bounded hgeom (fun m => he_bd j m z hz)
  let B : ∀ j, (σ → ℂ) → Fin (k j) → ℂ := fun j z => ∑' m, e j m z
  let V : ℕ → Opens (σ → ℂ) := fun j => ⟨interior (C j).toSet, isOpen_interior⟩
  have hVC : ∀ j, (V j : Set (σ → ℂ)) ⊆ (C j).toSet := fun j => interior_subset
  have hB : ∀ j, DifferentiableOn ℂ (B j) (V j) := by
    intro j
    refine differentiableOn_of_tendstoUniformlyOn (V j).isOpen
      (f := fun N z => ∑ m ∈ Finset.range N, e j m z) (l := atTop) (fun N => ?_) ?_
    · refine DifferentiableOn.fun_sum fun m _ => ?_
      by_cases hjm : j ≤ m
      · simp only [e, ite_eq_left hjm]
        exact differentiableOn_mv ((hAd j m hjm).mono (hVC j))
          ((hdd_diff m).mono ((hVC j).trans ((hmono hjm).trans (hCD m (st m)))))
      · simp only [e, ite_eq_right hjm]
        exact differentiableOn_const _
    · exact tendstoUniformlyOn_tsum_nat hgeom fun m z hz => he_bd j m z (hVC j hz)
  /- the telescoping identity -/
  have htel : ∀ j, ∀ z ∈ (C j).toSet, B j z = dd j z + mv (a j z) (B (j + 1) z) := by
    intro j z hz
    have hz1 : z ∈ (C (j + 1)).toSet := hmono1 j hz
    simp only [B]
    rw [mv_tsum _ (hsumm (j + 1) z hz1), (hsumm j z hz).tsum_eq_add_tsum_ite j]
    congr 1
    · simp [e, transProd_self, idLike_mv]
    · congr 1
      funext m
      simp only [e]
      by_cases h1 : m = j
      · subst h1
        simp [mv_zero]
      · by_cases h2 : j + 1 ≤ m
        · rw [ite_eq_right h1, ite_eq_left (by omega : j ≤ m), ite_eq_left h2, ← mv_mm, mm_transProd k a h2]
        · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ j ≤ m), ite_eq_right h2, mv_zero]
  /- the corrected lifts on the interiors of the cubes -/
  have hVW : ∀ j, V j ≤ (st j).W := fun j x hx => (st j).sub (hVC j hx)
  have hVU : ∀ j, V j ≤ U j := fun j x hx => hU j (hmono1 j (hVC j hx))
  have hVV : ∀ j, V j ≤ V (j + 1) := fun j x hx => hC j (hVC j hx)
  have hVD : ∀ j, V j ≤ D j (st j) := fun j x hx => hCD j (st j) (hVC j hx)
  have hVO : ∀ j, V j ≤ O j := fun j x hx => hCO j (hmono1 j (hVC j hx))
  have hVY : ∀ j, V j ≤ Y := fun j x hx => hCY j (hVC j hx)
  let S : ∀ j, G.M (V j) := fun j => G.res (hVW j) (st j).T +
    ∑ i, vecOfFun (V j) (B j) (hB j) i • G.res (hVU j) (kerVal p _ (ν j i))
  have hkey : ∀ j, G.res (hVV j) (S (j + 1)) = S j := by
    intro j
    have hstep := hDeq j (st j)
    have h1 : G.res (hVD j) (G.res (hD₂ j (st j)) (next j (st j)).T) =
        G.res (hVW j) (st j).T + ∑ i, vecOfFun (V j) (dd j) ((hdd_diff j).mono (hVD j)) i •
          G.res (hVU j) (kerVal p _ (ν j i)) := by
      rw [← sub_eq_iff_eq_add', ← G.res_res (hD₁ j (st j)) (hVD j), ← map_sub, hstep,
        G.res_sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [G.res_res]
      rfl
    rw [G.res_res] at h1
    have h1' : G.res ((hVV j).trans (hVW (j + 1))) (st (j + 1)).T =
        G.res (hVW j) (st j).T + ∑ i, vecOfFun (V j) (dd j) ((hdd_diff j).mono (hVD j)) i •
          G.res (hVU j) (kerVal p _ (ν j i)) := h1
    have h2 : ∀ l, G.res ((hVV j).trans (hVU (j + 1))) (kerVal p _ (ν (j + 1) l)) =
        ∑ i, (stdHol (σ → ℂ)).resAlg (hVO j) (Asec j i l) •
          G.res (hVU j) (kerVal p _ (ν j i)) := by
      intro l
      rw [← G.res_res (hO₂ j) (hVO j), hAsec j l, G.res_sum_smul]
      simp only [G.res_res]
    simp only [S]
    rw [map_add, G.res_res, G.res_sum_smul, h1']
    simp only [G.res_res, h2]
    rw [add_assoc]
    congr 1
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul, ← add_smul]
    congr 1
    refine HolStructure.ext_eval _ fun x => ?_
    have hx := congrFun (htel j x (hVC j x.2)) i
    simp only [Pi.add_apply, mv] at hx
    simp only [map_add, map_sum, map_mul, HolStructure.evalAlg_resAlg, vecOfFun,
      evalAlg_ofFun]
    rw [hx]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
    congr 1
    simp only [a, extFun_eq_evalAlg _ (hVO j x.2)]
  have hVle : ∀ {i j : ℕ}, i ≤ j → V i ≤ V j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact ih.trans (hVV j)
  have hcompat : ∀ i j (h : i ≤ j), G.res (hVle h) (S j) = S i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact G.res_self _ _
    | succ j hij ih =>
      rw [← ih, ← hkey j, G.res_res]
  have hcov : ∀ x ∈ Y, ∃ j, x ∈ V j := fun x hx => by
    obtain ⟨m, hm⟩ := hYC x hx
    exact ⟨m + 1, hC m hm⟩
  have hglue : ∀ i j, G.res (inf_le_left : V i ⊓ V j ≤ V i) (S i) =
      G.res (inf_le_right : V i ⊓ V j ≤ V j) (S j) := by
    intro i j
    rcases le_total i j with hij | hji
    · rw [← hcompat i j hij, G.res_res]
    · rw [← hcompat j i hji, G.res_res]
  obtain ⟨s, hs⟩ := G.glue V hVY hcov S hglue
  have hpS : ∀ j, p.app (V j) (S j) = F.res (hVY j) t := by
    intro j
    simp only [S, map_add, CSheaf.Hom.app_sum_smul, ← p.naturality, app_kerVal, map_zero,
      smul_zero, Finset.sum_const_zero, add_zero, (st j).lift, F.res_res]
  refine ⟨s, F.ext_of_local _ _ fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hYC x hx
  refine ⟨V (m + 1), hVY (m + 1), hC m hm, ?_⟩
  rw [p.naturality, hs, hpS]

end Langlands.Analysis.SeveralComplex.CartanCube
