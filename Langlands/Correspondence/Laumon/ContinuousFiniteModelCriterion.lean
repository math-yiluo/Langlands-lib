import Langlands.Correspondence.Laumon.NearbyCycleContinuity
import Langlands.Correspondence.HenniartLadicTransport
import WeilConjectures.CategoryTheory.RingObjects.Condensed.PadicAlgClGlobalSections
import WeilConjectures.TraceFormula.PointFiberFunctorIntegral

/-!
# A criterion for continuous finite models of `ℚ̄_ℓ`-stalks

A module `M` over the global sections `Γ ℚ̲̄_ℓ` of the condensed ring `ℚ̲̄_ℓ`, with a family of
endomorphisms `ρ g` indexed by a compact topological group `G` satisfying the laws of an action,
is a continuous ℓ-adic representation defined over a finite extension of `ℚ_ℓ`
(`IsContinuousFiniteModelStalk`) as soon as it is spanned by the image of a finitely generated
integral model on which `G` acts continuously for the `ℓ`-adic topology.
-/

noncomputable section

universe u v

open CategoryTheory

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

namespace Langlands.Henniart.Laumon

open LocalNumerical

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The norm of `ℓ` in `ℚ̄_ℓ` is `ℓ⁻¹ < 1`. -/
lemma norm_natCast_padicAlgCl_lt_one : ‖(ℓ : PadicAlgCl ℓ)‖ < 1 := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p ℓ]
  have h : (1 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  push_cast
  rw [one_div]
  exact inv_lt_one_of_one_lt₀ h

/-- **Continuous finite models from an integral model.** Let `M` be a `Γ ℚ̲̄_ℓ`-module with
endomorphisms `ρ g` (`g ∈ G`, a compact topological group) satisfying `ρ 1 = 1` and
`ρ (g * h) = ρ g ∘ ρ h`. Suppose given a finitely generated module `M₀` over a ring `R₀`, a ring
map `ψ : R₀ → Γ ℚ̲̄_ℓ` with values constants of norm at most `1`, a `ψ`-semilinear additive map
`φ : M₀ → M` whose image spans `M`, and maps `ρ₀ g : M₀ → M₀` with `φ ∘ ρ₀ g = ρ g ∘ φ` such
that each set `{g | ρ₀ g x - w ∈ ℓ^m M₀}` is open. Then `M` with `ρ` is a continuous ℓ-adic
representation defined over a finite extension of `ℚ_ℓ`. -/
theorem isContinuousFiniteModelStalk_of_semilinear {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    {R₀ : Type v} [CommRing R₀] (M₀ : ModuleCat.{v} R₀) [Module.Finite R₀ M₀]
    (M : ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)))
    (ψ : R₀ →+* MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ))
    (hψ : ∀ a : R₀, ∃ c : PadicAlgCl ℓ, ‖c‖ ≤ 1 ∧ ψ a = Profinite.PadicAlgCl.constRingHom ℓ c)
    (φ : M₀ →+ M) (hφ : ∀ (a : R₀) (x : M₀), φ (a • x) = ψ a • φ x)
    (hspan : ∀ v : M, ∃ (t : Finset M₀) (c : M₀ → MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)),
      v = ∑ y ∈ t, c y • φ y)
    (ρ₀ : G → M₀ → M₀) (ρ : G → (M ⟶ M))
    (hρ : ∀ g x, φ (ρ₀ g x) = (ρ g).hom (φ x))
    (hcont : ∀ (x w : M₀) (m : ℕ), IsOpen {g : G | ∃ y : M₀, ρ₀ g x - w = ((ℓ : R₀) ^ m) • y})
    (hone : ρ 1 = 𝟙 M) (hmul : ∀ g h, ρ (g * h) = ρ h ≫ ρ g) :
    IsContinuousFiniteModelStalk ℓ M ρ := by
  classical
  let κ := Profinite.PadicAlgCl.constRingHom.{u} ℓ
  let _ : Module (PadicAlgCl ℓ) M := Module.compHom M κ
  have hsmul : ∀ (c : PadicAlgCl ℓ) (v : M), c • v = κ c • v := fun _ _ => rfl
  -- generators of `M₀`
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule R₀ M₀).FG)
  -- the image of `φ` lies in the `ℚ̄_ℓ`-span of the images of the generators
  have hrange : ∀ x : M₀, φ x ∈ Submodule.span (PadicAlgCl ℓ) (φ '' (s : Set M₀)) := by
    intro x
    have hx : x ∈ Submodule.span R₀ (s : Set M₀) := hs ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul a y _ hy =>
      obtain ⟨c, -, hc⟩ := hψ a
      rw [hφ, hc, ← hsmul]
      exact Submodule.smul_mem _ c hy
  have htop : Submodule.span (PadicAlgCl ℓ) (φ '' (s : Set M₀)) = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    obtain ⟨t, c, rfl⟩ := hspan v
    refine Submodule.sum_mem _ fun y _ ↦ ?_
    obtain ⟨c', hc'⟩ := Profinite.PadicAlgCl.constRingHom_surjective ℓ (c y)
    rw [← hc', ← hsmul]
    exact Submodule.smul_mem _ c' (hrange y)
  have hfin : Module.Finite (PadicAlgCl ℓ) M := by
    refine ⟨⟨(s.image φ), ?_⟩⟩
    rw [Finset.coe_image]
    exact htop
  let ρV : Representation (PadicAlgCl ℓ) G M :=
    { toFun g :=
        { toFun := (ρ g).hom
          map_add' := map_add _
          map_smul' c x := (ρ g).hom.map_smul (κ c) x }
      map_one' := by
        ext x
        change (ρ 1).hom x = x
        rw [hone]
        rfl
      map_mul' g h := by
        ext x
        change (ρ (g * h)).hom x = (ρ g).hom ((ρ h).hom x)
        rw [hmul]
        rfl }
  let V : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) G := FiniteRepresentation.of ρV
  have hV : IsLadicContinuous ℓ V := by
    rw [isLadicContinuous_iff]
    intro φ' v
    change Continuous fun g => φ' ((ρ g).hom v)
    -- a uniform bound for `φ' ∘ φ`
    let C : ℝ := ∑ x ∈ s, ‖φ' (φ x)‖
    have hC : ∀ y : M₀, ‖φ' (φ y)‖ ≤ C := by
      intro y
      have hy : y ∈ Submodule.span R₀ (s : Set M₀) := hs ▸ Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem x hx =>
        exact Finset.single_le_sum (f := fun x => ‖φ' (φ x)‖) (fun _ _ => norm_nonneg _) hx
      | zero =>
        rw [map_zero, map_zero, norm_zero]
        exact Finset.sum_nonneg fun _ _ => norm_nonneg _
      | add y z _ _ hy hz =>
        rw [map_add, map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy hz)
      | smul a y _ hy =>
        obtain ⟨c, hc1, hc⟩ := hψ a
        rw [hφ, hc, ← hsmul, map_smul, smul_eq_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans hy
    have hgen : ∀ x : M₀, Continuous fun g => φ' ((ρ g).hom (φ x)) := by
      intro x
      rw [Metric.continuous_iff']
      intro g₀ ε hε
      have hε' : 0 < ε / (C + 1) :=
        div_pos hε (by have := Finset.sum_nonneg (s := s) fun x _ => norm_nonneg (φ' (φ x)); linarith)
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε' (norm_natCast_padicAlgCl_lt_one (ℓ := ℓ))
      have hU := hcont x (ρ₀ g₀ x) m
      have hg₀ : g₀ ∈ {g : G | ∃ y : M₀, ρ₀ g x - ρ₀ g₀ x = ((ℓ : R₀) ^ m) • y} :=
        ⟨0, by rw [sub_self, smul_zero]⟩
      filter_upwards [hU.mem_nhds hg₀] with g hg
      obtain ⟨y, hy⟩ := hg
      rw [dist_eq_norm, ← map_sub, ← hρ, ← hρ, ← map_sub, hy, hφ, map_pow, map_natCast]
      have hκ : ((ℓ : MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) ^ m) =
          κ ((ℓ : PadicAlgCl ℓ) ^ m) := by rw [map_pow, map_natCast]
      rw [hκ, ← hsmul, map_smul, smul_eq_mul, norm_mul, norm_pow]
      have hCnn : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
      calc ‖(ℓ : PadicAlgCl ℓ)‖ ^ m * ‖φ' (φ y)‖ ≤ ‖(ℓ : PadicAlgCl ℓ)‖ ^ m * C :=
            mul_le_mul_of_nonneg_left (hC y) (pow_nonneg (norm_nonneg _) _)
        _ ≤ ‖(ℓ : PadicAlgCl ℓ)‖ ^ m * (C + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (norm_nonneg _) _)
        _ < ε / (C + 1) * (C + 1) := mul_lt_mul_of_pos_right hm (by linarith)
        _ = ε := div_mul_cancel₀ ε (by linarith)
    -- the continuous vectors form a subspace containing the image of `φ`
    let P : Submodule (PadicAlgCl ℓ) M :=
      { carrier := {v | Continuous fun g => φ' ((ρ g).hom v)}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
          exact ha.add hb
        zero_mem' := by
          simp only [Set.mem_ofPred_eq, map_zero]
          exact continuous_const
        smul_mem' := fun c a ha => by
          simp only [Set.mem_ofPred_eq] at ha ⊢
          have : (fun g => φ' ((ρ g).hom (c • a))) = fun g => c * φ' ((ρ g).hom a) := by
            funext g
            rw [hsmul, map_smul, ← hsmul, map_smul, smul_eq_mul]
          rw [this]
          exact continuous_const.mul ha }
    have hP : Submodule.span (PadicAlgCl ℓ) (φ '' (s : Set M₀)) ≤ P := by
      rw [Submodule.span_le]
      rintro _ ⟨x, -, rfl⟩
      exact hgen x
    have hv : v ∈ P := hP (htop ▸ Submodule.mem_top)
    exact hv
  exact ⟨V, hV, hV.isLadicDefinedOverFiniteExtension, AddEquiv.refl _, fun c v => rfl,
    fun g v => rfl⟩

/-- **Continuous finite models through two changes of scalars.** The criterion
`isContinuousFiniteModelStalk_of_semilinear` for a composite `M₀ ⟶ M₁ ⟶ M` of two additive maps,
semilinear along `ψ₁ : R₀ ⟶ R₁` and `ψ₂ : R₁ ⟶ Γ ℚ̲̄_ℓ` and compatible with actions `ρ₀`, `ρ₁`,
`ρ`. -/
theorem isContinuousFiniteModelStalk_of_semilinear_comp {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    {R₀ R₁ : Type v} [CommRing R₀] [CommRing R₁] (M₀ : ModuleCat.{v} R₀) [Module.Finite R₀ M₀]
    (M₁ : ModuleCat.{v} R₁)
    (M : ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)))
    (ψ₁ : R₀ →+* R₁) (ψ₂ : R₁ →+* MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ))
    (hψ : ∀ a : R₀, ∃ c : PadicAlgCl ℓ, ‖c‖ ≤ 1 ∧
      ψ₂ (ψ₁ a) = Profinite.PadicAlgCl.constRingHom ℓ c)
    (Φ₁ : M₀ →+ M₁) (Φ₂ : M₁ →+ M)
    (h₁ : ∀ (a : R₀) (y : M₀), Φ₁ (a • y) = ψ₁ a • Φ₁ y)
    (h₂ : ∀ (a : R₁) (y : M₁), Φ₂ (a • y) = ψ₂ a • Φ₂ y)
    (hspan : ∀ v : M, ∃ (t : Finset M₀) (c : M₀ → MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)),
      v = ∑ y ∈ t, c y • Φ₂ (Φ₁ y))
    (ρ₀ : G → (M₀ ⟶ M₀)) (ρ₁ : G → (M₁ ⟶ M₁)) (ρ : G → (M ⟶ M))
    (e₁ : ∀ g y, Φ₁ ((ρ₀ g).hom y) = (ρ₁ g).hom (Φ₁ y))
    (e₂ : ∀ g y, Φ₂ ((ρ₁ g).hom y) = (ρ g).hom (Φ₂ y))
    (hcont : ∀ (x w : M₀) (m : ℕ), IsOpen {g : G | ∃ y : M₀, (ρ₀ g).hom x - w = ((ℓ : R₀) ^ m) • y})
    (hone : ρ 1 = 𝟙 M) (hmul : ∀ g h, ρ (g * h) = ρ h ≫ ρ g) :
    IsContinuousFiniteModelStalk ℓ M ρ :=
  isContinuousFiniteModelStalk_of_semilinear M₀ M (ψ₂.comp ψ₁) hψ (Φ₂.comp Φ₁)
    (fun a y ↦ (congrArg Φ₂ (h₁ a y)).trans (h₂ _ _)) hspan (fun g y ↦ (ρ₀ g).hom y) ρ
    (fun g y ↦ (congrArg Φ₂ (e₁ g y)).trans (e₂ g _)) hcont hone hmul

/-- **`ℓ`-adic continuity from a finite level.** Let `Φ : M₀ ⟶ M'` be an additive map, compatible
with families of endomorphisms `ρ₀` and `ρ'`, whose kernel consists of the multiples of the integer
`N`. If the orbit maps of `ρ'` are locally constant, then for all `x w : M₀` the set of `g` with
`ρ₀ g x - w ∈ N M₀` is open. -/
theorem isOpen_setOf_exists_eq_smul_of_kernel {G : Type*} [TopologicalSpace G]
    {R₀ R' : Type*} [Ring R₀] [Ring R'] {M₀ : ModuleCat R₀} {M' : ModuleCat R'} (Φ : M₀ →+ M')
    (ρ₀ : G → (M₀ ⟶ M₀)) (ρ' : G → (M' ⟶ M'))
    (hΦ : ∀ g y, Φ ((ρ₀ g).hom y) = (ρ' g).hom (Φ y)) (N : ℤ)
    (hker : ∀ y, Φ y = 0 ↔ ∃ z, y = N • z)
    (hρ' : ∀ v w : M', IsOpen {g : G | (ρ' g).hom v = w}) (x w : M₀) :
    IsOpen {g : G | ∃ y : M₀, (ρ₀ g).hom x - w = N • y} := by
  have h : {g : G | ∃ y : M₀, (ρ₀ g).hom x - w = N • y} = {g : G | (ρ' g).hom (Φ x) = Φ w} := by
    ext g
    simp only [Set.mem_ofPred_eq]
    rw [← hker, map_sub, hΦ, sub_eq_zero]
  rw [h]
  exact hρ' _ _

omit [Fact ℓ.Prime] in
/-- `isOpen_setOf_exists_eq_smul_of_kernel` for `N = ℓᵐ`, with the multiples written with the
scalar `ℓᵐ ∈ R₀`. -/
theorem isOpen_setOf_exists_eq_pow_smul_of_kernel {G : Type*} [TopologicalSpace G]
    {R₀ R' : Type*} [Ring R₀] [Ring R'] {M₀ : ModuleCat R₀} {M' : ModuleCat R'} (Φ : M₀ →+ M')
    (ρ₀ : G → (M₀ ⟶ M₀)) (ρ' : G → (M' ⟶ M'))
    (hΦ : ∀ g y, Φ ((ρ₀ g).hom y) = (ρ' g).hom (Φ y)) (m : ℕ)
    (hker : ∀ y, Φ y = 0 ↔ ∃ z, y = ((ℓ : ℤ) ^ m) • z)
    (hρ' : ∀ v w : M', IsOpen {g : G | (ρ' g).hom v = w}) (x w : M₀) :
    IsOpen {g : G | ∃ y : M₀, (ρ₀ g).hom x - w = ((ℓ : R₀) ^ m) • y} := by
  have h : ∀ y : M₀, ((ℓ : R₀) ^ m) • y = ((ℓ : ℤ) ^ m) • y := fun y ↦ by
    rw [← Int.cast_smul_eq_zsmul R₀]
    push_cast
    rfl
  simp_rw [h]
  exact isOpen_setOf_exists_eq_smul_of_kernel Φ ρ₀ ρ' hΦ _ hker hρ' x w

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl in
/-- The rationalization `Γ 𝒪̲_L ⟶ Γ L̲ ⟶ Γ ℚ̲̄_ℓ` of global sections sends every global section to
a constant of norm at most `1`. -/
theorem exists_norm_le_one_Γ_map_rationalization (L : FiniteIntermediateField ℓ)
    (r : MonObj.Γ (Profinite.padicIntegersRingObj.{u} ℓ L.1)) :
    ∃ c : PadicAlgCl ℓ, ‖c‖ ≤ 1 ∧
      MonObj.Γ.map (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ L)
          (MonObj.Γ.map (padicIntegersRingObjToContinuousMapRingObj ℓ L) r) =
        Profinite.PadicAlgCl.constRingHom ℓ c := by
  let := normedFieldOfAlgebra ℓ L.1
  obtain ⟨r', rfl⟩ := Profinite.continuousMapConstRingHom_surjective (integers ℓ L.1) r
  refine ⟨algebraMap L.1 (PadicAlgCl ℓ) r', ?_, Γ_map_padicIntegersConstRingHom ℓ L r'⟩
  have h := (mem_integers_iff ℓ L.1 (r' : L.1)).1 r'.2
  exact_mod_cast h

end Langlands.Henniart.Laumon
