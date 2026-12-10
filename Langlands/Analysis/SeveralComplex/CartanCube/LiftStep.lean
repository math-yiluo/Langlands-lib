import Langlands.Analysis.SeveralComplex.CartanCube.CubeEngine

/-! # Lifting sections near cubes

For a morphism `p : G → F` of sheaves of modules which is locally surjective over `Y`:

* `exists_lift_near`: if Theorem A' holds for `G` and Theorem B for `F` near a set `K ⊆ Y`, then
  every section of `F` near `K` lifts to a section of `G` near `K`;
* `exists_next_stage`: given a lift `T` near the cube `C m` of a section `t` of `F` over `Y`,
  and generators `ν` of the kernel of `p` near the larger cube `C (m + 1)`, there is a lift `T'`
  near `C (m + 1)` with `T' - T = ∑ dᵢ νᵢ` near `C m`, where the coefficients `d` are as small
  as required on `C m`. The coefficients are obtained from Theorem B for the kernel, and their
  size is made small by subtracting a Runge approximation (`exists_differentiable_approx`).

The file also contains the elementary algebra of arrays used as rectangular matrices (`mm`,
`mv`, `idLike`), and the products `transProd` of a sequence of rectangular matrices. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open Set TopologicalSpace

section General

variable {X : Type} [TopologicalSpace X] {𝒪 : HolStructure X} {G F : CSheaf 𝒪}

/-- The morphism `p` is locally surjective over `Y`: every section of `F` over an open subset of
`Y` lifts to `G` near every point. -/
def LocSurj (p : G.Hom F) (Y : Opens X) : Prop :=
  ∀ (V : Opens X), V ≤ Y → ∀ (f : F.M V) (x : X), x ∈ V →
    ∃ (W : Opens X) (hW : W ≤ V), x ∈ W ∧ ∃ s : G.M W, p.app W s = F.res hW f

lemma CSheaf.Hom.app_sum_smul (p : G.Hom F) {V : Opens X} {ι : Type} [Fintype ι]
    (a : ι → 𝒪.sec V) (s : ι → G.M V) :
    p.app V (∑ i, a i • s i) = ∑ i, a i • p.app V (s i) := by
  simp [map_sum, map_smul]

/-- The images of generators under a locally surjective morphism generate. -/
lemma Generates.map (p : G.Hom F) {Y U : Opens X} (hUY : U ≤ Y) (hp : LocSurj p Y) {ι : Type}
    [Fintype ι] {g : ι → G.M U} (hg : Generates G g) : Generates F (fun i => p.app U (g i)) := by
  intro V hV f x hx
  obtain ⟨W, hW, hxW, s, hs⟩ := hp V (hV.trans hUY) f x hx
  obtain ⟨W', hW', hxW', a, ha⟩ := hg W (hW.trans hV) s x hxW
  refine ⟨W', hW'.trans hW, hxW', a, ?_⟩
  rw [← F.res_res hW hW', ← hs, p.naturality, ha, CSheaf.Hom.app_sum_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (p.naturality _ _).symm

/-- A section of `F` near `K` lifts to `G` near `K`, if Theorem A' holds for `G` and Theorem B
for `F` near `K`. -/
theorem exists_lift_near (p : G.Hom F) {Y : Opens X} (hp : LocSurj p Y) {K : Set X}
    (hKY : K ⊆ Y) (hG : HasGens G K) (hF : HasSyz F K) {V : Opens X} (hKV : K ⊆ V)
    (t : F.M V) :
    ∃ (W : Opens X) (hW : W ≤ V), K ⊆ W ∧ W ≤ Y ∧ ∃ s : G.M W, p.app W s = F.res hW t := by
  obtain ⟨U, hKU, m, g, hg⟩ := hG
  have h1 : U ⊓ V ⊓ Y ≤ U := inf_le_left.trans inf_le_left
  have h2 : U ⊓ V ⊓ Y ≤ V := inf_le_left.trans inf_le_right
  have h3 : U ⊓ V ⊓ Y ≤ Y := inf_le_right
  have hKU' : K ⊆ (U ⊓ V ⊓ Y : Opens X) := fun x hx => ⟨⟨hKU hx, hKV hx⟩, hKY hx⟩
  obtain ⟨W, hW, hKW, a, ha⟩ := hF _ hKU' m _ ((hg.resT h1).map p h3 hp) (F.res h2 t)
  refine ⟨W, hW.trans h2, hKW, hW.trans h3, ∑ i, a i • G.res hW (G.resT h1 g i), ?_⟩
  rw [← F.res_res h2 hW, ha, CSheaf.Hom.app_sum_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (p.naturality _ _).symm

/-- The inclusion of the kernel of `p` into `G`. -/
def kerVal (p : G.Hom F) (V : Opens X) : (CSheaf.ker p).M V →ₗ[𝒪.sec V] G.M V :=
  G.subVal (fun V => LinearMap.ker (p.app V)) (fun h s hs => CSheaf.ker_res p h s hs)
    (fun s hs => CSheaf.ker_loc p s hs) V

/-- A section of `G` killed by `p`, as a section of the kernel. -/
def kerMk (p : G.Hom F) {V : Opens X} (s : G.M V) (hs : p.app V s = 0) : (CSheaf.ker p).M V :=
  G.subMk (fun V => LinearMap.ker (p.app V)) (fun h s hs => CSheaf.ker_res p h s hs)
    (fun s hs => CSheaf.ker_loc p s hs) s (LinearMap.mem_ker.2 hs)

@[simp] lemma kerVal_kerMk (p : G.Hom F) {V : Opens X} (s : G.M V) (hs : p.app V s = 0) :
    kerVal p V (kerMk p s hs) = s := rfl

@[simp] lemma app_kerVal (p : G.Hom F) {V : Opens X} (s : (CSheaf.ker p).M V) :
    p.app V (kerVal p V s) = 0 :=
  LinearMap.mem_ker.1 (G.subVal_mem _ _ _ V s)

@[simp] lemma kerVal_res (p : G.Hom F) {V V' : Opens X} (h : V' ≤ V)
    (s : (CSheaf.ker p).M V) : kerVal p V' ((CSheaf.ker p).res h s) = G.res h (kerVal p V s) :=
  rfl

/-- A combination in the kernel is a combination in `G`. -/
lemma InSpan.kerVal {p : G.Hom F} {U : Opens X} {ι : Type} [Fintype ι]
    {ν : ι → (CSheaf.ker p).M U} {s : (CSheaf.ker p).M U} {K : Set X}
    (h : InSpan (CSheaf.ker p) ν s K) :
    InSpan G (fun i => CartanCube.kerVal p U (ν i)) (CartanCube.kerVal p U s) K := by
  obtain ⟨W, hW, hKW, a, ha⟩ := h
  refine ⟨W, hW, hKW, a, ?_⟩
  have := congrArg (CartanCube.kerVal p W) ha
  simpa [map_sum, map_smul] using this

end General

/-! ### Arrays as rectangular matrices -/

section Arrays

/-- The product of two arrays, as matrices. -/
def mm {a b c : ℕ} (A : Fin a → Fin b → ℂ) (B : Fin b → Fin c → ℂ) : Fin a → Fin c → ℂ :=
  fun i l => ∑ r, A i r * B r l

/-- An array acting on a vector, as a matrix. -/
def mv {a b : ℕ} (A : Fin a → Fin b → ℂ) (v : Fin b → ℂ) : Fin a → ℂ :=
  fun i => ∑ r, A i r * v r

/-- The array with ones on the diagonal; the identity matrix when `a = b`. -/
def idLike {a b : ℕ} : Fin a → Fin b → ℂ :=
  fun i l => if (i : ℕ) = l then 1 else 0

variable {a b c d : ℕ}

lemma mm_assoc (A : Fin a → Fin b → ℂ) (B : Fin b → Fin c → ℂ) (C : Fin c → Fin d → ℂ) :
    mm (mm A B) C = mm A (mm B C) := by
  funext i l
  simp only [mm, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma mv_mm (A : Fin a → Fin b → ℂ) (B : Fin b → Fin c → ℂ) (v : Fin c → ℂ) :
    mv (mm A B) v = mv A (mv B v) := by
  funext i
  simp only [mv, mm, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma idLike_mm (B : Fin a → Fin c → ℂ) : mm (idLike : Fin a → Fin a → ℂ) B = B := by
  funext i l
  simp [mm, idLike, Fin.val_inj]

lemma mm_idLike (A : Fin a → Fin b → ℂ) : mm A (idLike : Fin b → Fin b → ℂ) = A := by
  funext i l
  simp [mm, idLike, Fin.val_inj]

lemma idLike_mv (v : Fin a → ℂ) : mv (idLike : Fin a → Fin a → ℂ) v = v := by
  funext i
  simp [mv, idLike, Fin.val_inj]

lemma mv_zero (A : Fin a → Fin b → ℂ) : mv A 0 = 0 := by
  funext i
  simp [mv]

lemma mv_tsum (A : Fin a → Fin b → ℂ) {f : ℕ → Fin b → ℂ} (hf : Summable f) :
    mv A (∑' m, f m) = ∑' m, mv A (f m) := by
  let L : (Fin b → ℂ) →L[ℂ] (Fin a → ℂ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Matrix.of A))
  have hL : ∀ v, mv A v = L v := fun v => rfl
  simp only [hL]
  exact L.map_tsum hf

lemma norm_mv_le (A : Fin a → Fin b → ℂ) (v : Fin b → ℂ) : ‖mv A v‖ ≤ b * ‖A‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  calc ‖∑ r, A i r * v r‖ ≤ ∑ r, ‖A i r * v r‖ := norm_sum_le _ _
    _ ≤ ∑ _r : Fin b, ‖A‖ * ‖v‖ := Finset.sum_le_sum fun r _ => by
        rw [norm_mul]
        exact mul_le_mul ((norm_le_pi_norm (A i) r).trans (norm_le_pi_norm A i))
          (norm_le_pi_norm v r) (norm_nonneg _) (norm_nonneg _)
    _ = b * ‖A‖ * ‖v‖ := by simp [mul_assoc]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma differentiableOn_mm {f : E → Fin a → Fin b → ℂ} {g : E → Fin b → Fin c → ℂ} {s : Set E}
    (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s) :
    DifferentiableOn ℂ (fun z => mm (f z) (g z)) s := by
  refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun l => ?_
  simp only [mm]
  exact DifferentiableOn.fun_sum fun r _ =>
    (differentiableOn_pi.1 (differentiableOn_pi.1 hf i) r).mul
      (differentiableOn_pi.1 (differentiableOn_pi.1 hg r) l)

lemma differentiableOn_mv {f : E → Fin a → Fin b → ℂ} {g : E → Fin b → ℂ} {s : Set E}
    (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s) :
    DifferentiableOn ℂ (fun z => mv (f z) (g z)) s := by
  refine differentiableOn_pi.2 fun i => ?_
  simp only [mv]
  exact DifferentiableOn.fun_sum fun r _ =>
    (differentiableOn_pi.1 (differentiableOn_pi.1 hf i) r).mul (differentiableOn_pi.1 hg r)

/-- For `j ≤ m`, the product `a j * a (j + 1) * ⋯ * a (m - 1)` of a sequence of rectangular
matrix-valued functions `a m : E → Fin (k m) → Fin (k (m + 1)) → ℂ`; the identity for `m = j`.
For `m < j` the value is not used. -/
def transProd (k : ℕ → ℕ) (a : ∀ m, E → Fin (k m) → Fin (k (m + 1)) → ℂ) (j : ℕ) :
    ∀ m, E → Fin (k j) → Fin (k m) → ℂ
  | 0 => fun _ => idLike
  | m + 1 => if j = m + 1 then fun _ => idLike else fun z => mm (transProd k a j m z) (a m z)

variable (k : ℕ → ℕ) (a : ∀ m, E → Fin (k m) → Fin (k (m + 1)) → ℂ)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
lemma transProd_self (j : ℕ) : transProd k a j j = fun _ => idLike := by
  cases j with
  | zero => rfl
  | succ j => simp [transProd]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
lemma transProd_succ {j m : ℕ} (h : j ≤ m) :
    transProd k a j (m + 1) = fun z => mm (transProd k a j m z) (a m z) := by
  simp [transProd, show j ≠ m + 1 by omega]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
lemma mm_transProd {j m : ℕ} (h : j + 1 ≤ m) (z : E) :
    mm (a j z) (transProd k a (j + 1) m z) = transProd k a j m z := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [transProd_self, transProd_succ k a le_rfl, transProd_self]
    simp only [mm_idLike, idLike_mm]
  | succ m hm ih =>
    simp only [transProd_succ k a hm, transProd_succ k a (show j ≤ m by omega)]
    rw [← mm_assoc, ih]

lemma differentiableOn_transProd {s : Set E} {j m : ℕ}
    (ha : ∀ m', j ≤ m' → m' < m → DifferentiableOn ℂ (a m') s) (h : j ≤ m) :
    DifferentiableOn ℂ (transProd k a j m) s := by
  induction m, h using Nat.le_induction with
  | base => rw [transProd_self]; exact differentiableOn_const _
  | succ m hm ih =>
    rw [transProd_succ k a hm]
    exact differentiableOn_mm (ih fun m' h1 h2 => ha m' h1 (by omega)) (ha m hm (by omega))

end Arrays

/-! ### One step of the lifting along an exhaustion -/

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- A lift near the `m`-th cube `C m` of a section `t` of `F` over `Y`. -/
structure LiftStage (C : ℕ → Cube σ) {Y : Opens (σ → ℂ)} {G F : CSheaf (stdHol (σ → ℂ))}
    (p : G.Hom F) (t : F.M Y) (m : ℕ) where
  /-- The open neighbourhood of `C m` carrying the lift. -/
  W : Opens (σ → ℂ)
  sub : (C m).toSet ⊆ W
  le : W ≤ Y
  /-- The lift. -/
  T : G.M W
  lift : p.app W T = F.res le t

omit [DecidableEq σ] in
lemma resAlg_ofFun {U V : Opens (σ → ℂ)} (h : V ≤ U) (g : (σ → ℂ) → ℂ)
    (hg : DifferentiableOn ℂ g U) :
    (stdHol (σ → ℂ)).resAlg h (ofFun U g hg) = ofFun V g (hg.mono h) := rfl

/-- The step of the lifting along an exhaustion by cubes. -/
theorem exists_next_stage {C : ℕ → Cube σ} {Y : Opens (σ → ℂ)}
    {G F : CSheaf (stdHol (σ → ℂ))} {p : G.Hom F} (hp : LocSurj p Y) {t : F.M Y} {m : ℕ}
    (hmono : (C m).toSet ⊆ (C (m + 1)).toSet) (hY : (C (m + 1)).toSet ⊆ Y)
    (hG : HasGens G (C (m + 1)).toSet) (hF : HasSyz F (C (m + 1)).toSet)
    (hN : HasSyz (CSheaf.ker p) (C m).toSet)
    {U : Opens (σ → ℂ)} (hU : (C (m + 1)).toSet ⊆ U) {k : ℕ}
    {ν : Fin k → (CSheaf.ker p).M U} (hν : Generates (CSheaf.ker p) ν) {ε : ℝ} (hε : 0 < ε)
    (S : LiftStage C p t m) :
    ∃ (S' : LiftStage C p t (m + 1)) (D : Opens (σ → ℂ)) (h₁ : D ≤ S.W) (h₂ : D ≤ S'.W)
      (h₃ : D ≤ U) (d : (σ → ℂ) → Fin k → ℂ) (hd : DifferentiableOn ℂ d D),
      (C m).toSet ⊆ D ∧ (∀ z ∈ (C m).toSet, ‖d z‖ ≤ ε) ∧
      G.res h₂ S'.T - G.res h₁ S.T = ∑ i, vecOfFun D d hd i • G.res h₃ (kerVal p U (ν i)) := by
  obtain ⟨W'', hW''Y, hCW'', -, s, hs⟩ := exists_lift_near p hp hY hG hF hY t
  have hZU : U ⊓ S.W ⊓ W'' ≤ U := inf_le_left.trans inf_le_left
  have hZS : U ⊓ S.W ⊓ W'' ≤ S.W := inf_le_left.trans inf_le_right
  have hZW : U ⊓ S.W ⊓ W'' ≤ W'' := inf_le_right
  have hCZ : (C m).toSet ⊆ (U ⊓ S.W ⊓ W'' : Opens (σ → ℂ)) :=
    fun x hx => ⟨⟨hU (hmono hx), S.sub hx⟩, hCW'' (hmono hx)⟩
  set δ := G.res hZW s - G.res hZS S.T with hδ
  have hδ0 : p.app _ δ = 0 := by
    rw [hδ, map_sub, ← p.naturality, ← p.naturality, hs, S.lift, F.res_res, F.res_res, sub_self]
  obtain ⟨O, hOZ, hCO, c, hc⟩ := (hN _ hCZ k _ (hν.resT hZU) (kerMk p δ hδ0)).kerVal
  have hc' : G.res hOZ δ = ∑ i, c i • G.res (hOZ.trans hZU) (kerVal p U (ν i)) := by
    simpa [CSheaf.resT, G.res_res] using hc
  obtain ⟨g, hg, hgc⟩ := exists_differentiable_approx (C m) O.isOpen hCO
    (differentiableOn_vecFun O c) hε
  have hW'W : W'' ⊓ U ≤ W'' := inf_le_left
  have hW'U : W'' ⊓ U ≤ U := inf_le_right
  let T' : G.M (W'' ⊓ U) := G.res hW'W s -
    ∑ i, vecOfFun (W'' ⊓ U) g hg.differentiableOn i • G.res hW'U (kerVal p U (ν i))
  have hT' : p.app _ T' = F.res (hW'W.trans hW''Y) t := by
    simp only [T', map_sub, CSheaf.Hom.app_sum_smul, ← p.naturality, app_kerVal, map_zero,
      smul_zero, Finset.sum_const_zero, sub_zero, hs, F.res_res]
  let S' : LiftStage C p t (m + 1) :=
    ⟨W'' ⊓ U, fun x hx => ⟨hCW'' hx, hU hx⟩, hW'W.trans hW''Y, T', hT'⟩
  have hOW' : O ≤ W'' ⊓ U := fun x hx => ⟨hZW (hOZ hx), hZU (hOZ hx)⟩
  refine ⟨S', O, hOZ.trans hZS, hOW', hOZ.trans hZU, fun z => vecFun O c z - g z,
    (differentiableOn_vecFun O c).sub hg.differentiableOn, hCO, fun z hz => hgc z hz, ?_⟩
  have e1 : G.res hOW' T' = G.res (hOW'.trans hW'W) s -
      ∑ i, vecOfFun O g hg.differentiableOn i • G.res (hOZ.trans hZU) (kerVal p U (ν i)) := by
    simp only [T', map_sub, G.res_sum_smul, G.res_res]
    rfl
  have e2 : G.res hOZ δ = G.res (hOW'.trans hW'W) s - G.res (hOZ.trans hZS) S.T := by
    rw [hδ, map_sub, G.res_res, G.res_res]
  change G.res hOW' T' - _ = _
  rw [e1, sub_right_comm, ← e2, hc', ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul]
  congr 1
  refine HolStructure.ext_eval _ fun x => ?_
  simp [vecOfFun, vecFun, extFun_eq_evalAlg _ x.2]
