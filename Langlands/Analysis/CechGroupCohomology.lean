import Langlands.Analysis.ConvexCoverCechStatement
import Langlands.Representation.Homological.GroupCohomologyDimensionShift

/-! # Group cohomology computed by an equivariant Čech cover

Let a group `Γ` index a family of sets `U : Γ → Set X` whose ordered nerve is stable under
left translation of the indices (`IsCechTranslationInvariant`). For a representation `ρ` of
`Γ` on `W`, the ordered Čech cochains `CechSimplex U p → W` carry the action
`(g · c)(σ) = ρ g (c (g⁻¹ σ))` (`cechCochainRep`), and the Čech differential is equivariant.
The group acts freely on the vertices, so each cochain representation is a retract of a
representation coinduced from the trivial subgroup and is acyclic in positive degrees. If the
augmented Čech complex is exact, its cocycle representations form short exact sequences
`Zᵖ → Cᵖ → Zᵖ⁺¹` with `Z⁰ ≅ W`, and `H^{q+1}(Γ; W)` is the space of invariant
`(q + 1)`-cocycles modulo differentials of invariant `q`-cochains
(`nonempty_groupCohomologyEquivCechInvariants`). When `U 1` meets only finitely many of the
sets and `W` is finite-dimensional, an invariant cochain is determined by its values on the
finitely many simplices with first vertex `1`, and every `H^q(Γ; W)` is finite-dimensional
(`finite_groupCohomology_of_cechCover`). See `CechGroupCohomology.md`. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

set_option autoImplicit false

namespace Langlands.Analysis

universe u

/-! ## The ordered Čech complex is a complex -/

private theorem succAbove_succAbove_of_le {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j)
    (k : Fin (n + 1)) :
    j.succ.succAbove (i.succAbove k) = i.castSucc.succAbove (j.succAbove k) := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  rw [Fin.mk_le_mk] at h
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

namespace CechSimplex

variable {X : Type u} {S : Type*} {U : S → Set X}

/-- The simplicial identity for the faces of the ordered nerve: for `i ≤ j`, deleting
vertex `j + 1` and then vertex `i` is the same as deleting vertex `i` and then vertex `j`. -/
theorem face_face_of_le {p : ℕ} (σ : CechSimplex U (p + 2)) {i j : Fin (p + 2)} (h : i ≤ j) :
    (σ.face j.succ).face i = (σ.face i.castSucc).face j :=
  Subtype.ext (funext fun k => congrArg σ.1 (succAbove_succAbove_of_le h k))

end CechSimplex

/-- The ordered Čech differential squares to zero. -/
theorem cechDifferential_cechDifferential {X : Type u} {S : Type*} {U : S → Set X}
    {W : Type*} [AddCommGroup W] (p : ℕ) (c : CechSimplex U p → W) :
    cechDifferential U W (p + 1) (cechDifferential U W p c) = 0 := by
  funext σ
  simp only [cechDifferential, Finset.smul_sum, Pi.zero_apply]
  rw [← Finset.sum_product']
  let P := Fin (p + 3) × Fin (p + 2)
  let T : Finset P := {x : P | (x.1 : ℕ) ≤ (x.2 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl T, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ x : P, x ∈ T → P := fun x hx =>
    (x.2.succ, Fin.castLT x.1 (lt_of_le_of_lt (Finset.mem_filter.mp hx).2 x.2.is_lt))
  apply Finset.sum_bij φ
  · intro x hx
    simp only [T, φ, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_succ, Fin.val_castLT, not_le] at hx ⊢
    omega
  · intro x hx y hy h
    have h1 : x.2.succ = y.2.succ := congrArg Prod.fst h
    have h2 : (x.1 : ℕ) = y.1 := congrArg (fun z : P => (z.2 : ℕ)) h
    exact Prod.ext (Fin.ext h2) (Fin.succ_injective _ h1)
  · rintro ⟨a1, b'⟩ hx
    simp only [T, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      not_le] at hx
    have ha : a1 ≠ 0 := by
      rintro rfl
      simp at hx
    refine ⟨(Fin.castSucc b', a1.pred ha), ?_, ?_⟩
    · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
        Fin.val_pred]
      omega
    · simp only [φ, Fin.succ_pred, Fin.castLT_castSucc]
  · rintro ⟨b, a⟩ hx
    have hba : (b : ℕ) ≤ a := (Finset.mem_filter.mp hx).2
    let b' : Fin (p + 2) := Fin.castLT b (lt_of_le_of_lt hba a.is_lt)
    have hb : b'.castSucc = b := Fin.castSucc_castLT _ _
    have hle : b' ≤ a := by
      rw [Fin.le_def]
      exact hba
    have hface := CechSimplex.face_face_of_le σ hle
    rw [hb] at hface
    change (-1 : ℤ) ^ (b : ℕ) • (-1 : ℤ) ^ (a : ℕ) • c ((σ.face b).face a) =
      -((-1 : ℤ) ^ (a.succ : ℕ) • (-1 : ℤ) ^ (b' : ℕ) • c ((σ.face a.succ).face b'))
    rw [hface, smul_smul, smul_smul, ← neg_smul]
    congr 1
    simp only [b', Fin.val_castLT, Fin.val_succ, pow_succ]
    ring

/-! ## Equivariant covers -/

variable {X : Type u} {Γ : Type} [Group Γ]

/-- The ordered nerve of a family of sets indexed by a group is stable under left translation
of the indices: if `U σ₀, …, U σ_p` have a common point, so have `U (g σ₀), …, U (g σ_p)`. -/
def IsCechTranslationInvariant (U : Γ → Set X) : Prop :=
  ∀ (g : Γ) (p : ℕ) (σ : Fin (p + 1) → Γ), (⋂ i, U (σ i)).Nonempty → (⋂ i, U (g * σ i)).Nonempty

variable {U : Γ → Set X} (hU : IsCechTranslationInvariant U)

namespace CechSimplex

/-- Left translation `(g σ₀, …, g σ_p)` of an ordered simplex `(σ₀, …, σ_p)`. -/
def translate (g : Γ) {p : ℕ} (σ : CechSimplex U p) : CechSimplex U p :=
  ⟨fun i => g * σ.1 i, hU g p σ.1 σ.2⟩

@[simp]
theorem translate_val (g : Γ) {p : ℕ} (σ : CechSimplex U p) (i : Fin (p + 1)) :
    (translate hU g σ).1 i = g * σ.1 i := rfl

theorem translate_one {p : ℕ} (σ : CechSimplex U p) : translate hU 1 σ = σ :=
  Subtype.ext (funext fun i => one_mul (σ.1 i))

theorem translate_translate (g h : Γ) {p : ℕ} (σ : CechSimplex U p) :
    translate hU g (translate hU h σ) = translate hU (g * h) σ :=
  Subtype.ext (funext fun i => (mul_assoc g h (σ.1 i)).symm)

theorem face_translate (g : Γ) {p : ℕ} (σ : CechSimplex U (p + 1)) (j : Fin (p + 2)) :
    (translate hU g σ).face j = translate hU g (σ.face j) := rfl

end CechSimplex

open CechSimplex

variable (k : Type) [Field k] {W : Type} [AddCommGroup W] [Module k W]
variable (ρ : Representation k Γ W)

/-- The representation of `Γ` on ordered Čech `p`-cochains with coefficients in `ρ`:
`(g · c)(σ) = ρ g (c (g⁻¹ σ))`. -/
def cechCochainRep (p : ℕ) : Representation k Γ (CechSimplex U p → W) where
  toFun g :=
    { toFun := fun c σ => ρ g (c (translate hU g⁻¹ σ))
      map_add' := fun c c' => by
        funext σ
        simp only [Pi.add_apply, map_add]
      map_smul' := fun a c => by
        funext σ
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply] }
  map_one' := by
    apply LinearMap.ext
    intro c
    funext σ
    change ρ 1 (c (translate hU 1⁻¹ σ)) = c σ
    rw [inv_one, translate_one, map_one, Module.End.one_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro c
    funext σ
    change ρ (g * h) (c (translate hU (g * h)⁻¹ σ)) =
      ρ g (ρ h (c (translate hU h⁻¹ (translate hU g⁻¹ σ))))
    rw [translate_translate, mul_inv_rev, map_mul, Module.End.mul_apply]

theorem cechCochainRep_apply (p : ℕ) (g : Γ) (c : CechSimplex U p → W) (σ : CechSimplex U p) :
    cechCochainRep hU k ρ p g c σ = ρ g (c (translate hU g⁻¹ σ)) := rfl

variable (U W) in
/-- The ordered Čech differential as a `k`-linear map. -/
def cechDifferentialLinear (p : ℕ) :
    (CechSimplex U p → W) →ₗ[k] (CechSimplex U (p + 1) → W) where
  toFun := cechDifferential U W p
  map_add' c c' := by
    funext σ
    simp only [cechDifferential, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    funext σ
    simp only [cechDifferential, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

omit [Group Γ] in
theorem cechDifferentialLinear_apply (p : ℕ) (c : CechSimplex U p → W) :
    cechDifferentialLinear U k W p c = cechDifferential U W p c := rfl

/-- The Čech differential commutes with the action. -/
theorem cechDifferential_cechCochainRep (p : ℕ) (g : Γ) (c : CechSimplex U p → W) :
    cechDifferential U W p (cechCochainRep hU k ρ p g c) =
      cechCochainRep hU k ρ (p + 1) g (cechDifferential U W p c) := by
  funext σ
  simp only [cechDifferential, cechCochainRep_apply, map_sum, map_zsmul, face_translate]

variable (U W) in
/-- The ordered Čech `p`-cocycles. -/
def cechCocycles (p : ℕ) : Submodule k (CechSimplex U p → W) :=
  LinearMap.ker (cechDifferentialLinear U k W p)

omit [Group Γ] in
variable {k} in
theorem mem_cechCocycles {p : ℕ} {c : CechSimplex U p → W} :
    c ∈ cechCocycles U k W p ↔ cechDifferential U W p c = 0 :=
  LinearMap.mem_ker

theorem cechCochainRep_mem_cechCocycles {p : ℕ} (g : Γ) {c : CechSimplex U p → W}
    (hc : c ∈ cechCocycles U k W p) : cechCochainRep hU k ρ p g c ∈ cechCocycles U k W p := by
  rw [mem_cechCocycles] at hc ⊢
  rw [cechDifferential_cechCochainRep, hc, map_zero]

/-- The representation of `Γ` on ordered Čech `p`-cocycles. -/
def cechCocycleRep (p : ℕ) : Representation k Γ (cechCocycles U k W p) where
  toFun g := (cechCochainRep hU k ρ p g).restrict fun _ hc =>
    cechCochainRep_mem_cechCocycles hU k ρ g hc
  map_one' := by
    apply LinearMap.ext
    intro c
    exact Subtype.ext (LinearMap.congr_fun ((cechCochainRep hU k ρ p).map_one) c.1)
  map_mul' g h := by
    apply LinearMap.ext
    intro c
    exact Subtype.ext (LinearMap.congr_fun ((cechCochainRep hU k ρ p).map_mul g h) c.1)

/-- The inclusion of cocycles into cochains. -/
def cechCocycleInclusion (p : ℕ) :
    Rep.of (cechCocycleRep hU k ρ p) ⟶ Rep.of (cechCochainRep hU k ρ p) :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (cechCocycles U k W p).subtype fun _ _ => rfl)

/-- The Čech differential from `p`-cochains to `(p + 1)`-cocycles. -/
def cechDifferentialHom (p : ℕ) :
    Rep.of (cechCochainRep hU k ρ p) ⟶ Rep.of (cechCocycleRep hU k ρ (p + 1)) :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((cechDifferentialLinear U k W p).codRestrict (cechCocycles U k W (p + 1)) fun c =>
      mem_cechCocycles.mpr (cechDifferential_cechDifferential p c))
    fun g c => Subtype.ext (cechDifferential_cechCochainRep hU k ρ p g c))

theorem cechCocycleInclusion_comp_cechDifferentialHom (p : ℕ) :
    cechCocycleInclusion hU k ρ p ≫ cechDifferentialHom hU k ρ p = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  exact mem_cechCocycles.mp c.2

/-- If every `(p + 1)`-cocycle is a coboundary, the cocycles, cochains and next cocycles form
a short exact sequence. -/
theorem cechResolution_shortExact (p : ℕ)
    (hex : ∀ c : CechSimplex U (p + 1) → W, cechDifferential U W (p + 1) c = 0 →
      ∃ b : CechSimplex U p → W, cechDifferential U W p b = c) :
    (ShortComplex.mk (cechCocycleInclusion hU k ρ p) (cechDifferentialHom hU k ρ p)
      (cechCocycleInclusion_comp_cechDifferentialHom hU k ρ p)).ShortExact where
  exact := (forget₂ (Rep k Γ) (ModuleCat k)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff _).2 fun c hc => by
      have hz : cechDifferential U W p c = 0 := congrArg Subtype.val hc
      exact ⟨⟨c, mem_cechCocycles.mpr hz⟩, rfl⟩
  mono_f := (Rep.mono_iff_injective _).2 fun _ _ h => Subtype.ext h
  epi_g := (Rep.epi_iff_surjective _).2 fun z => by
    let z' : cechCocycles U k W (p + 1) := z
    obtain ⟨b, hb⟩ := hex z'.1 (mem_cechCocycles.mp z'.2)
    exact ⟨b, Subtype.ext hb⟩

/-! ## Acyclicity of the cochain representations -/

/-- The cochain representations are acyclic in positive degrees: they are retracts of
representations coinduced from the trivial subgroup. -/
theorem groupCohomology_isZero_cechCochainRep (p n : ℕ) :
    IsZero (groupCohomology (Rep.of (cechCochainRep hU k ρ p)) (n + 1)) := by
  let B : Rep k (⊥ : Subgroup Γ) := Rep.trivial k (⊥ : Subgroup Γ) (CechSimplex U p → W)
  let C := Rep.coind (⊥ : Subgroup Γ).subtype B
  have hmem (c : CechSimplex U p → W) :
      (fun x : Γ => cechCochainRep hU k ρ p x c) ∈
        Representation.coindV (⊥ : Subgroup Γ).subtype B.ρ := by
    rintro ⟨g, hg⟩ h
    rw [Subgroup.mem_bot] at hg
    subst hg
    show cechCochainRep hU k ρ p (1 * h) c = cechCochainRep hU k ρ p h c
    rw [one_mul]
  let jl : (CechSimplex U p → W) →ₗ[k] C :=
    { toFun := fun c => ⟨fun x => cechCochainRep hU k ρ p x c, hmem c⟩
      map_add' := fun c c' => Subtype.ext (funext fun x => map_add _ c c')
      map_smul' := fun a c => Subtype.ext (funext fun x => map_smul _ a c) }
  let j : Rep.of (cechCochainRep hU k ρ p) ⟶ C :=
    Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ jl fun g c => by
      apply Subtype.ext
      funext x
      change cechCochainRep hU k ρ p x (cechCochainRep hU k ρ p g c) =
        cechCochainRep hU k ρ p (x * g) c
      rw [map_mul, Module.End.mul_apply])
  let πl : C →ₗ[k] (CechSimplex U p → W) :=
    { toFun := fun f σ => ρ (σ.1 0) (f.1 (σ.1 0)⁻¹ (translate hU (σ.1 0)⁻¹ σ))
      map_add' := fun f f' => by
        funext σ
        exact map_add (ρ (σ.1 0)) (f.1 (σ.1 0)⁻¹ (translate hU (σ.1 0)⁻¹ σ))
          (f'.1 (σ.1 0)⁻¹ (translate hU (σ.1 0)⁻¹ σ))
      map_smul' := fun a f => by
        funext σ
        exact map_smul (ρ (σ.1 0)) a (f.1 (σ.1 0)⁻¹ (translate hU (σ.1 0)⁻¹ σ)) }
  let π : C ⟶ Rep.of (cechCochainRep hU k ρ p) :=
    Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ πl fun h f => by
      funext σ
      have h0 : (translate hU h⁻¹ σ).1 0 = h⁻¹ * σ.1 0 := rfl
      change ρ (σ.1 0) (f.1 ((σ.1 0)⁻¹ * h) (translate hU (σ.1 0)⁻¹ σ)) =
        ρ h (ρ ((translate hU h⁻¹ σ).1 0) (f.1 ((translate hU h⁻¹ σ).1 0)⁻¹
          (translate hU ((translate hU h⁻¹ σ).1 0)⁻¹ (translate hU h⁻¹ σ))))
      rw [h0, translate_translate, mul_inv_rev, inv_inv, mul_inv_cancel_right,
        ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left])
  refine groupCohomology_isZero_succ_of_coinduced_retract B j π ?_ n
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro c
  funext σ
  change ρ (σ.1 0) (cechCochainRep hU k ρ p (σ.1 0)⁻¹ c (translate hU (σ.1 0)⁻¹ σ)) = c σ
  rw [cechCochainRep_apply, inv_inv, translate_translate, mul_inv_cancel, translate_one,
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-! ## Constants -/

/-- The constant `0`-cochains. -/
def cechConstant : W →ₗ[k] cechCocycles U k W 0 where
  toFun w := ⟨fun _ => w, mem_cechCocycles.mpr (funext fun σ => by
    simp [cechDifferential, Fin.sum_univ_two])⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- If `U 1` is nonempty and every `0`-cocycle is constant, the constant cochains are exactly
the `0`-cocycles, each given by a unique constant. -/
theorem cechConstant_bijective (hne : (U 1).Nonempty)
    (h0 : ∀ c : CechSimplex U 0 → W, cechDifferential U W 0 c = 0 → ∃ x : W, ∀ σ, c σ = x) :
    Function.Bijective (cechConstant k (U := U) (W := W)) := by
  refine ⟨fun w w' h => ?_, fun c => ?_⟩
  · obtain ⟨x, hx⟩ := hne
    let σ : CechSimplex U 0 := ⟨fun _ => 1, ⟨x, Set.mem_iInter.2 fun _ => hx⟩⟩
    exact congrFun (congrArg Subtype.val h) σ
  · obtain ⟨x, hx⟩ := h0 c.1 (mem_cechCocycles.mp c.2)
    exact ⟨x, Subtype.ext (funext fun σ => (hx σ).symm)⟩

/-- The coefficients are isomorphic to the `0`-cocycles. -/
def cechConstantIso (hne : (U 1).Nonempty)
    (h0 : ∀ c : CechSimplex U 0 → W, cechDifferential U W 0 c = 0 → ∃ x : W, ∀ σ, c σ = x) :
    Rep.of ρ ≅ Rep.of (cechCocycleRep hU k ρ 0) :=
  Rep.mkIso (Representation.Equiv.mk
    (LinearEquiv.ofBijective (cechConstant k) (cechConstant_bijective k hne h0)) fun g => by
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      funext σ
      rfl)

/-! ## Invariant cochains and finiteness -/

/-- An invariant cochain is determined by its values on the simplices with first vertex `1`. -/
theorem eq_zero_of_mem_invariants {p : ℕ} {c : CechSimplex U p → W}
    (hc : c ∈ (cechCochainRep hU k ρ p).invariants)
    (h1 : ∀ σ : CechSimplex U p, σ.1 0 = 1 → c σ = 0) : c = 0 := by
  funext σ
  have hσ := congrFun ((Representation.mem_invariants _ c).mp hc (σ.1 0)) σ
  rw [cechCochainRep_apply, h1 _ (by simp), map_zero] at hσ
  exact hσ.symm

/-- If `U 1` meets only finitely many `U γ` and `W` is finite-dimensional, the invariant
`p`-cochains form a finite-dimensional space. -/
theorem finite_invariants_cechCochainRep [Module.Finite k W]
    (hfin : {γ : Γ | (U 1 ∩ U γ).Nonempty}.Finite) (p : ℕ) :
    Module.Finite k (cechCochainRep hU k ρ p).invariants := by
  let T := {γ : Γ | (U 1 ∩ U γ).Nonempty}
  have : Finite T := hfin.to_subtype
  let N := {σ : CechSimplex U p // σ.1 0 = 1}
  have hN : Finite N := by
    refine Finite.of_injective (fun σ : N => fun i => (⟨σ.1.1 i, ?_⟩ : T)) ?_
    · obtain ⟨x, hx⟩ := σ.1.2
      have hx0 := Set.mem_iInter.1 hx 0
      rw [σ.2] at hx0
      exact ⟨x, hx0, Set.mem_iInter.1 hx i⟩
    · intro σ τ h
      apply Subtype.ext
      apply Subtype.ext
      funext i
      exact congrArg Subtype.val (congrFun h i)
  let res : (cechCochainRep hU k ρ p).invariants →ₗ[k] (N → W) :=
    LinearMap.funLeft k W (fun σ : N => σ.1) ∘ₗ (cechCochainRep hU k ρ p).invariants.subtype
  refine Module.Finite.of_injective res ((injective_iff_map_eq_zero res).2 fun c hc => ?_)
  apply Subtype.ext
  exact eq_zero_of_mem_invariants hU k ρ c.2 fun σ hσ => congrFun hc ⟨σ, hσ⟩

/-- Positive-degree group cohomology is computed by invariant Čech cochains. -/
theorem nonempty_groupCohomologyEquivCechInvariants (hne : (U 1).Nonempty)
    (h0 : ∀ c : CechSimplex U 0 → W, cechDifferential U W 0 c = 0 → ∃ x : W, ∀ σ, c σ = x)
    (hex : ∀ (p : ℕ) (c : CechSimplex U (p + 1) → W), cechDifferential U W (p + 1) c = 0 →
      ∃ b : CechSimplex U p → W, cechDifferential U W p b = c) (q : ℕ) :
    Nonempty (groupCohomology (Rep.of ρ) (q + 1) ≃ₗ[k]
      (cechCocycleRep hU k ρ (q + 1)).invariants ⧸
        LinearMap.range ((Rep.invariantsFunctor k Γ).map (cechDifferentialHom hU k ρ q)).hom) := by
  obtain ⟨e⟩ := nonempty_groupCohomologyEquivInvariantResolution
    (fun i => Rep.of (cechCocycleRep hU k ρ i)) (fun i => Rep.of (cechCochainRep hU k ρ i))
    (fun i => cechCocycleInclusion hU k ρ i) (fun i => cechDifferentialHom hU k ρ i)
    (fun i => cechCocycleInclusion_comp_cechDifferentialHom hU k ρ i)
    (fun i => cechResolution_shortExact hU k ρ i (hex i))
    (fun i n => groupCohomology_isZero_cechCochainRep hU k ρ i n) q
  exact ⟨((groupCohomology.functor k Γ (q + 1)).mapIso
    (cechConstantIso hU k ρ hne h0)).toLinearEquiv.trans e⟩

include hU in
/-- Finiteness of group cohomology from an equivariant Čech cover: if the ordered nerve of
`U : Γ → Set X` is stable under left translation, `U 1` is nonempty and meets only finitely
many `U γ`, and the augmented ordered Čech complex with coefficients in `W` is exact, then
`H^q(Γ; W)` is finite-dimensional for every finite-dimensional representation `ρ` on `W`. -/
theorem finite_groupCohomology_of_cechCover [Module.Finite k W] (hne : (U 1).Nonempty)
    (hfin : {γ : Γ | (U 1 ∩ U γ).Nonempty}.Finite)
    (h0 : ∀ c : CechSimplex U 0 → W, cechDifferential U W 0 c = 0 → ∃ x : W, ∀ σ, c σ = x)
    (hex : ∀ (p : ℕ) (c : CechSimplex U (p + 1) → W), cechDifferential U W (p + 1) c = 0 →
      ∃ b : CechSimplex U p → W, cechDifferential U W p b = c) (q : ℕ) :
    Module.Finite k (groupCohomology (Rep.of ρ) q) := by
  cases q with
  | zero =>
    exact Module.Finite.equiv (groupCohomology.H0Iso (Rep.of ρ)).toLinearEquiv.symm
  | succ q =>
    obtain ⟨e⟩ := nonempty_groupCohomologyEquivCechInvariants hU k ρ hne h0 hex q
    have hinv : Module.Finite k (cechCocycleRep hU k ρ (q + 1)).invariants := by
      have := finite_invariants_cechCochainRep hU k ρ hfin (q + 1)
      let f : (cechCocycleRep hU k ρ (q + 1)).invariants →ₗ[k]
          (cechCochainRep hU k ρ (q + 1)).invariants :=
        { toFun := fun z => ⟨z.1.1, fun g => congrArg Subtype.val (z.2 g)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      refine Module.Finite.of_injective f fun z z' h => ?_
      exact Subtype.ext (Subtype.ext (congrArg (fun x => x.1) h))
    have hquot := Module.Finite.of_surjective (hM := hinv)
      (LinearMap.range ((Rep.invariantsFunctor k Γ).map
        (cechDifferentialHom hU k ρ q)).hom).mkQ (Submodule.mkQ_surjective _)
    exact Module.Finite.of_surjective (hM := hquot) e.symm.toLinearMap e.symm.surjective

end Langlands.Analysis
