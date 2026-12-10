import Langlands.Analysis.SeveralComplex.CartanCube.HolSheaf

/-! # Coherence of free sheaves, relation sheaves and kernels

Assuming Oka's property for the function sheaf `𝒪` (relation sheaves of finitely many functions
are locally finitely generated), this file proves:

* `locFinGen_rel_free`: the relation sheaf of finitely many sections of `𝒪^m` is locally finitely
  generated, by induction on `m` (the vector form of Oka's theorem);
* `coherent_free`: `𝒪^m` is coherent;
* `coherent_rel`: the relation sheaf of finitely many sections of a coherent sheaf is coherent;
* `coherent_ker`: the kernel of a morphism of coherent sheaves is coherent. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open TopologicalSpace

variable {X : Type} [TopologicalSpace X] {𝒪 : HolStructure X}

/-- Oka's property of `𝒪`: the sheaf of relations of finitely many holomorphic functions over
`U` is locally finitely generated over `U`. -/
def OkaProperty (𝒪 : HolStructure X) : Prop :=
  ∀ (U : Opens X) (k : ℕ) (f : Fin k → (free 𝒪 1).M U), LocFinGen (rel (free 𝒪 1) f) U

lemma sum_sum_mul_comm {R : Type} [CommRing R] {p k : ℕ} (w : Fin p → R) (t : Fin p → Fin k → R)
    (F : Fin k → R) : ∑ j, (∑ l, w l * t l j) * F j = ∑ l, w l * ∑ j, t l j * F j := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma sum_sum_smul_comm {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {p k : ℕ}
    (w : Fin p → R) (t : Fin p → Fin k → R) (v : Fin k → M) :
    ∑ j, (∑ l, w l * t l j) • v j = ∑ l, w l • ∑ j, t l j • v j := by
  simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

/-- Equality with a linear combination in a relation sheaf, read componentwise. -/
lemma rel_eq_sum_iff (F : CSheaf 𝒪) {U V : Opens X} {m n : ℕ} (ν : Fin m → F.M U)
    (s : (rel F ν).M V) (c : Fin n → 𝒪.sec V) (t : Fin n → (rel F ν).M V) :
    s = ∑ l, c l • t l ↔ ∀ j, relVal F ν V s j = ∑ l, c l * relVal F ν V (t l) j := by
  rw [← (relVal_injective F ν V).eq_iff, map_sum, funext_iff]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

lemma mem_relSub_free_iff {m k : ℕ} {U V : Opens X} (f : Fin k → (free 𝒪 m).M U) (hVU : V ≤ U)
    (g : Fin k → 𝒪.sec V) :
    g ∈ relSub (free 𝒪 m) f V ↔ ∀ i, ∑ j, g j * 𝒪.resAlg hVU (f j i) = 0 := by
  rw [mem_relSub_iff _ f hVU, funext_iff]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact Iff.rfl

lemma resAlg_single {U V : Opens X} (h : V ≤ U) {m : ℕ} (i j : Fin m) :
    𝒪.resAlg h ((Pi.single j (1 : 𝒪.sec U) : Fin m → 𝒪.sec U) i) =
      (Pi.single j (1 : 𝒪.sec V) : Fin m → 𝒪.sec V) i := by
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

lemma sum_mul_single {R : Type} [CommRing R] {m : ℕ} (s : Fin m → R) (i : Fin m) :
    ∑ j, s j * (Pi.single j (1 : R) : Fin m → R) i = s i := by
  simp [Pi.single_apply]

/-- The standard basis generates `𝒪^m`. -/
lemma generates_basis (m : ℕ) (U : Opens X) : Generates (free 𝒪 m) (free.basis 𝒪 m U) := by
  intro V hV s x hx
  refine ⟨V, le_rfl, hx, s, ?_⟩
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, free.basis,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, resAlg_single, sum_mul_single]
  rfl

lemma locFinGen_free (m : ℕ) (Y : Opens X) : LocFinGen (free 𝒪 m) Y :=
  fun _x hx => ⟨Y, le_rfl, hx, m, free.basis 𝒪 m Y, generates_basis m Y⟩

/-- Restrictions of generators generate. -/
lemma Generates.res {F : CSheaf 𝒪} {U U' : Opens X} {ι : Type} [Fintype ι] {ν : ι → F.M U}
    (hν : Generates F ν) (h : U' ≤ U) : Generates F (fun i => F.res h (ν i)) := by
  intro V hV s x hx
  obtain ⟨W, hW, hxW, a, ha⟩ := hν V (hV.trans h) s x hx
  refine ⟨W, hW, hxW, a, ?_⟩
  simp only [F.res_res]
  exact ha

lemma LocFinGen.mono {F : CSheaf 𝒪} {Y Y' : Opens X} (hF : LocFinGen F Y) (h : Y' ≤ Y) :
    LocFinGen F Y' := by
  intro x hx
  obtain ⟨U, hU, hxU, m, ν, hν⟩ := hF x (h hx)
  exact ⟨U ⊓ Y', inf_le_right, Opens.mem_inf.2 ⟨hxU, hx⟩, m, _, hν.res inf_le_left⟩

lemma Coherent.mono {F : CSheaf 𝒪} {Y Y' : Opens X} (hF : Coherent F Y) (h : Y' ≤ Y) :
    Coherent F Y' :=
  ⟨hF.1.mono h, fun U hU m ν => hF.2 U (hU.trans h) m ν⟩

/-- A locally finitely generated subsheaf of a coherent sheaf is coherent. -/
lemma Coherent.sub {G : CSheaf 𝒪} {Y : Opens X} (hG : Coherent G Y)
    (P : ∀ V : Opens X, Submodule (𝒪.sec V) (G.M V)) (hres) (hloc)
    (hP : LocFinGen (G.sub P hres hloc) Y) : Coherent (G.sub P hres hloc) Y :=
  ⟨hP, fun U hU k ρ => by rw [rel_sub]; exact hG.2 U hU k _⟩

/-- The vector form of Oka's theorem: relation sheaves of finitely many sections of `𝒪^m` are
locally finitely generated. -/
theorem locFinGen_rel_free (hO : OkaProperty 𝒪) :
    ∀ (m : ℕ) (U : Opens X) (k : ℕ) (f : Fin k → (free 𝒪 m).M U),
      LocFinGen (rel (free 𝒪 m) f) U
  | 0, U, k, f => by
    intro x hx
    have hmem : ∀ j : Fin k, free.basis 𝒪 k U j ∈ relSub (free 𝒪 0) f U := fun j =>
      (mem_relSub_free_iff f le_rfl _).2 fun i => i.elim0
    refine ⟨U, le_rfl, hx, k, fun j => relMk _ f (free.basis 𝒪 k U j) (hmem j), ?_⟩
    intro V hV s y hy
    refine ⟨V, le_rfl, hy, relVal _ f V s, ?_⟩
    rw [rel_eq_sum_iff]
    intro j
    simp only [relVal_res_apply, relVal_relMk, free.basis, resAlg_single, sum_mul_single]
    rfl
  | m + 1, U, k, f => by
    intro x hx
    -- first coordinates and remaining coordinates
    let a : Fin k → (free 𝒪 1).M U := fun j _ => f j 0
    let f' : Fin k → (free 𝒪 m).M U := fun j i => f j i.succ
    have hsplit : ∀ {V : Opens X} (hVU : V ≤ U) (g : Fin k → 𝒪.sec V),
        g ∈ relSub (free 𝒪 (m + 1)) f V ↔
          g ∈ relSub (free 𝒪 1) a V ∧ g ∈ relSub (free 𝒪 m) f' V := by
      intro V hVU g
      rw [mem_relSub_free_iff f hVU, mem_relSub_free_iff a hVU, mem_relSub_free_iff f' hVU,
        Fin.forall_fin_succ, Fin.forall_fin_one]
    obtain ⟨U₁, hU₁, hx₁, p, τ, hτ⟩ := hO U k a x hx
    let t : Fin p → Fin k → 𝒪.sec U₁ := fun l => relVal _ a U₁ (τ l)
    let μ : Fin p → (free 𝒪 m).M U₁ := fun l i => ∑ j, t l j * 𝒪.resAlg hU₁ (f' j i)
    obtain ⟨U₂, hU₂, hx₂, q, ω, hω⟩ := locFinGen_rel_free hO m U₁ p μ x hx₁
    let w : Fin q → Fin p → 𝒪.sec U₂ := fun r => relVal _ μ U₂ (ω r)
    have hτrel : ∀ (l : Fin p) {W : Opens X} (hW : W ≤ U₁),
        ∑ j, 𝒪.resAlg hW (t l j) * 𝒪.resAlg (hW.trans hU₁) (f j 0) = 0 := by
      intro l W hW
      have := (mem_relSub_free_iff a hU₁ _).1 (relVal_mem _ a U₁ (τ l)) 0
      have := congrArg (𝒪.resAlg hW) this
      simpa only [map_sum, map_mul, map_zero, 𝒪.resAlg_resAlg] using this
    let θ : Fin q → Fin k → 𝒪.sec U₂ := fun r j => ∑ l, w r l * 𝒪.resAlg hU₂ (t l j)
    have hθmem : ∀ r, θ r ∈ relSub (free 𝒪 (m + 1)) f U₂ := by
      intro r
      rw [mem_relSub_free_iff f (hU₂.trans hU₁)]
      refine Fin.cases ?_ (fun i => ?_)
      · simp only [θ]
        rw [sum_sum_mul_comm]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [hτrel l hU₂, mul_zero]
      · simp only [θ]
        rw [sum_sum_mul_comm]
        have := (mem_relSub_free_iff μ hU₂ _).1 (relVal_mem _ μ U₂ (ω r)) i
        simpa only [μ, f', map_sum, map_mul, 𝒪.resAlg_resAlg] using this
    refine ⟨U₂, hU₂.trans hU₁, hx₂, q, fun r => relMk _ f (θ r) (hθmem r), ?_⟩
    intro V hV s y hy
    let sv : Fin k → 𝒪.sec V := relVal _ f V s
    have hVU : V ≤ U := hV.trans (hU₂.trans hU₁)
    have hsa : sv ∈ relSub (free 𝒪 1) a V := ((hsplit hVU sv).1 (relVal_mem _ f V s)).1
    have hsf' : sv ∈ relSub (free 𝒪 m) f' V := ((hsplit hVU sv).1 (relVal_mem _ f V s)).2
    obtain ⟨W, hW, hyW, c, hc⟩ := hτ V (hV.trans hU₂) (relMk _ a sv hsa) y hy
    rw [rel_eq_sum_iff] at hc
    simp only [relVal_res_apply, relVal_relMk] at hc
    have hcmem : c ∈ relSub (free 𝒪 m) μ W := by
      rw [mem_relSub_free_iff μ ((hW.trans hV).trans hU₂)]
      intro i
      have h1 := (mem_relSub_free_iff f' hVU _).1 hsf' i
      have h2 := congrArg (𝒪.resAlg hW) h1
      simp only [map_sum, map_mul, map_zero, 𝒪.resAlg_resAlg, hc] at h2
      rw [sum_sum_mul_comm] at h2
      simpa only [μ, map_sum, map_mul, 𝒪.resAlg_resAlg] using h2
    obtain ⟨W', hW', hyW', d, hd⟩ := hω W (hW.trans hV) (relMk _ μ c hcmem) y hyW
    rw [rel_eq_sum_iff] at hd
    simp only [relVal_res_apply, relVal_relMk] at hd
    refine ⟨W', hW'.trans hW, hyW', d, ?_⟩
    rw [rel_eq_sum_iff]
    intro j
    simp only [relVal_res_apply, relVal_relMk, θ, map_sum, map_mul, 𝒪.resAlg_resAlg]
    have h3 := congrArg (𝒪.resAlg hW') (hc j)
    simp only [map_sum, map_mul, 𝒪.resAlg_resAlg, hd] at h3
    rw [sum_sum_mul_comm] at h3
    exact h3

/-- Free sheaves are coherent. -/
theorem coherent_free (hO : OkaProperty 𝒪) (m : ℕ) (Y : Opens X) : Coherent (free 𝒪 m) Y :=
  ⟨locFinGen_free m Y, fun U _ k f => locFinGen_rel_free hO m U k f⟩

/-- The relation sheaf of finitely many sections of a coherent sheaf is coherent. -/
theorem coherent_rel (hO : OkaProperty 𝒪) {F : CSheaf 𝒪} {Y U : Opens X} (hF : Coherent F Y)
    (hU : U ≤ Y) {m : ℕ} (ν : Fin m → F.M U) : Coherent (rel F ν) U :=
  (coherent_free hO m U).sub _ _ _ (hF.2 U hU m ν)

/-- The kernel of a morphism of coherent sheaves is coherent. -/
theorem coherent_ker {G F : CSheaf 𝒪} {Y : Opens X} (p : G.Hom F) (hG : Coherent G Y)
    (hF : Coherent F Y) : Coherent (CSheaf.ker p) Y := by
  refine Coherent.sub hG (fun V => LinearMap.ker (p.app V))
    (fun h s hs => CSheaf.ker_res p h s hs) (fun s hs => CSheaf.ker_loc p s hs) ?_
  intro x hx
  obtain ⟨U₁, hU₁, hx₁, m, g, hg⟩ := hG.1 x hx
  obtain ⟨U₂, hU₂, hx₂, q, τ, hτ⟩ := hF.2 U₁ hU₁ m (fun j => p.app U₁ (g j)) x hx₁
  have hτrel : ∀ l, ∑ j, relVal F _ U₂ (τ l) j • F.res hU₂ (p.app U₁ (g j)) = 0 := fun l =>
    (mem_relSub_iff F _ hU₂ _).1 (relVal_mem F _ U₂ (τ l))
  let n : Fin q → G.M U₂ := fun l => ∑ j, relVal F _ U₂ (τ l) j • G.res hU₂ (g j)
  have hn : ∀ l, n l ∈ LinearMap.ker (p.app U₂) := by
    intro l
    rw [LinearMap.mem_ker]
    simp only [n, map_sum, map_smul, ← p.naturality]
    exact hτrel l
  refine ⟨U₂, hU₂.trans hU₁, hx₂, q, fun l => G.subMk _ _ _ (n l) (hn l), ?_⟩
  intro V hV s y hy
  obtain ⟨W, hW, hyW, a, ha⟩ := hg V (hV.trans hU₂) (G.subVal _ _ _ V s) y hy
  have hamem : a ∈ relSub F (fun j => p.app U₁ (g j)) W := by
    rw [mem_relSub_iff F _ ((hW.trans hV).trans hU₂)]
    have h1 := congrArg (p.app W) ha
    rw [← p.naturality, LinearMap.mem_ker.1 (G.subVal_mem _ _ _ V s), map_zero, map_sum] at h1
    simp only [map_smul, ← p.naturality] at h1
    exact h1.symm
  obtain ⟨W', hW', hyW', c, hc⟩ := hτ W (hW.trans hV) (relMk F _ a hamem) y hyW
  rw [rel_eq_sum_iff] at hc
  simp only [relVal_res_apply, relVal_relMk] at hc
  refine ⟨W', hW'.trans hW, hyW', c, ?_⟩
  apply CSheaf.subVal_injective
  rw [map_sum]
  simp only [map_smul, CSheaf.subVal_res, CSheaf.subVal_subMk, n, map_sum, G.res_smul, G.res_res]
  rw [← G.res_res hW hW', ha, G.res_sum_smul]
  simp only [G.res_res, hc]
  rw [sum_sum_smul_comm]

end Langlands.Analysis.SeveralComplex.CartanCube
