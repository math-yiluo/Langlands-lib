import Langlands.Representation.RealReductive.CartanRootCharacterExp
import Langlands.Representation.RealReductive.ZeroReductiveInnerType
import Langlands.Representation.RealReductive.ZeroReductiveRegularCharacter

/-!
# A Cartan subalgebra of `⁰𝔤` inside a Cartan subalgebra of `𝔤`

Let `R` be of inner type, `𝔥` a Cartan subalgebra of `𝔤` and `𝔱` a Cartan subalgebra of `⁰𝔤`
contained in `𝔥` (as subsets of `𝔸`). This file compares the data of `𝔱` for the real reductive
structure `R₀ = R.zeroReductive` on `⁰G` with those of `𝔥` for `R`; some results assume that `G`
has connected real points or that `⁰G` is connected:

* the inclusion `ι : 𝔱 → 𝔥` (`zeroCartanLinearInclusion`) has image `𝔥 ∩ ⁰𝔤`, and a root of `𝔥` is
  determined by its restriction to `𝔱`;
* the Cartan subgroup `B` of `𝔥` is `B₀ = R₀.compactCartanSubgroup 𝔱`, the centralizer of `𝔱`
  in the identity component of `⁰G` (`cartanSubgroup_eq_compactCartanSubgroup`), and the Weyl
  groups `N(B)/B` and `N(B₀)/Z(B₀)` agree (`cartanWeylGroupEquiv`);
* for a root `β` of `𝔥` with a one-dimensional root space and `b ∈ B`: if `b` acts by a scalar
  `c` on the root space of `β ∘ ι` in `⁰𝔤_ℂ`, then `c = ξ_β(b)`
  (`eq_cartanRootCharacter_of_rootSpace`).
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (hR : R.IsInnerType) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {𝔱 : LieSubalgebra ℝ (R.zeroReductive hR).lieAlgebra}
  (h𝔱𝔥 : ∀ X : 𝔱, ∃ Y : 𝔥,
    ((X : (R.zeroReductive hR).lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸))

/-! ### The inclusion `𝔱 → 𝔥` -/

include h𝔱𝔥 in
theorem zeroLieInclusion_mem_of_forall_exists (X : 𝔱) :
    R.zeroLieInclusion hR (X : (R.zeroReductive hR).lieAlgebra) ∈ 𝔥 := by
  obtain ⟨Y, hY⟩ := h𝔱𝔥 X
  have h : R.zeroLieInclusion hR (X : (R.zeroReductive hR).lieAlgebra) = Y :=
    Subtype.ext (by rw [coe_zeroLieInclusion]; exact hY)
  rw [h]
  exact Y.2

/-- **The inclusion `ι : 𝔱 → 𝔥`** of a subalgebra `𝔱` of `⁰𝔤` contained in `𝔥`. -/
def zeroCartanLinearInclusion : 𝔱 →ₗ[ℝ] 𝔥 where
  toFun X := ⟨R.zeroLieInclusion hR X, zeroLieInclusion_mem_of_forall_exists hR h𝔱𝔥 X⟩
  map_add' _ _ := Subtype.ext (map_add (R.zeroLieInclusion hR) _ _)
  map_smul' c _ := Subtype.ext (map_smul (R.zeroLieInclusion hR) c _)

@[simp] theorem coe_zeroCartanInclusion (X : 𝔱) :
    (((R.zeroCartanLinearInclusion hR h𝔱𝔥 X : 𝔥) : R.lieAlgebra) : 𝔸) =
      ((X : (R.zeroReductive hR).lieAlgebra) : 𝔸) :=
  rfl

theorem zeroCartanInclusion_eq_iff {X : 𝔱} {Y : 𝔥} :
    R.zeroCartanLinearInclusion hR h𝔱𝔥 X = Y ↔
      ((X : (R.zeroReductive hR).lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸) :=
  ⟨fun h => by rw [← h]; rfl, fun h => Subtype.ext (Subtype.ext h)⟩

theorem zeroCartanInclusion_injective : Function.Injective (R.zeroCartanLinearInclusion hR h𝔱𝔥) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun Y : 𝔥 => ((Y : R.lieAlgebra) : 𝔸)) h))

theorem zeroCartanInclusion_mem_lieZeroGroup (X : 𝔱) :
    ((R.zeroCartanLinearInclusion hR h𝔱𝔥 X : 𝔥) : R.lieAlgebra) ∈ R.lieZeroGroup :=
  R.zeroLieInclusion_mem_lieZeroGroup hR X

/-- **`ι` maps onto `𝔥 ∩ ⁰𝔤`** when `𝔱` is a Cartan subalgebra of `⁰𝔤`. -/
theorem exists_zeroCartanInclusion_eq (h𝔱 : (R.zeroReductive hR).IsCartanSubalgebra 𝔱)
    (hh : R.IsCartanSubalgebra 𝔥) {Y : 𝔥} (hY : (Y : R.lieAlgebra) ∈ R.lieZeroGroup) :
    ∃ X : 𝔱, R.zeroCartanLinearInclusion hR h𝔱𝔥 X = Y := by
  obtain ⟨X, hX⟩ := exists_mem_cartan_zero_eq hR h𝔱 hh h𝔱𝔥 Y.2 hY
  exact ⟨X, (zeroCartanInclusion_eq_iff hR h𝔱𝔥).2 hX⟩

/-- Every `Y ∈ 𝔥` is `ι X + A` with `A ∈ 𝔞_G`. -/
theorem exists_zeroCartanInclusion_add (h𝔱 : (R.zeroReductive hR).IsCartanSubalgebra 𝔱)
    (hh : R.IsCartanSubalgebra 𝔥) (Y : 𝔥) :
    ∃ (X : 𝔱) (A : 𝔥), (A : R.lieAlgebra) ∈ R.lieSplitComponent ∧
      Y = R.zeroCartanLinearInclusion hR h𝔱𝔥 X + A := by
  obtain ⟨Y₀, hY₀𝔥, hY₀, A, hA, hYeq⟩ := exists_add_lieSplitComponent hR hh Y.2
  obtain ⟨X, hX⟩ := exists_zeroCartanInclusion_eq hR h𝔱𝔥 h𝔱 hh (Y := ⟨Y₀, hY₀𝔥⟩) hY₀
  refine ⟨X, ⟨A, lieSplitComponent_le_cartan hh hA⟩, hA, Subtype.ext ?_⟩
  rw [hX]
  exact hYeq

/-- A root of `𝔥` does not vanish on `ι(𝔱)`. -/
theorem exists_apply_zeroCartanInclusion_ne_zero
    (h𝔱 : (R.zeroReductive hR).IsCartanSubalgebra 𝔱) (hh : R.IsCartanSubalgebra 𝔥)
    {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot 𝔥 α) :
    ∃ X : 𝔱, α (R.zeroCartanLinearInclusion hR h𝔱𝔥 X) ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  apply hα.1
  refine LinearMap.ext fun Y => ?_
  obtain ⟨X, A, hA, rfl⟩ := exists_zeroCartanInclusion_add hR h𝔱𝔥 h𝔱 hh Y
  rw [map_add, hcon X, cartanRoot_apply_eq_zero_of_mem_lieSplitComponent hα hA, add_zero,
    LinearMap.zero_apply]

/-- **Roots of `𝔥` are determined by their restrictions to `𝔱`.** -/
theorem cartanRoot_ext_of_zeroCartanInclusion
    (h𝔱 : (R.zeroReductive hR).IsCartanSubalgebra 𝔱) (hh : R.IsCartanSubalgebra 𝔥)
    {α β : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot 𝔥 α) (hβ : R.IsCartanRoot 𝔥 β)
    (h : ∀ X : 𝔱, α (R.zeroCartanLinearInclusion hR h𝔱𝔥 X) = β (R.zeroCartanLinearInclusion hR h𝔱𝔥 X)) :
    α = β := by
  refine LinearMap.ext fun Y => ?_
  obtain ⟨X, A, hA, rfl⟩ := exists_zeroCartanInclusion_add hR h𝔱𝔥 h𝔱 hh Y
  rw [map_add, map_add, h X, cartanRoot_apply_eq_zero_of_mem_lieSplitComponent hα hA,
    cartanRoot_apply_eq_zero_of_mem_lieSplitComponent hβ hA]

/-! ### The Cartan subgroup and the Weyl group -/

include h𝔱𝔥 in
theorem cartanSubgroup_eq_compactCartanSubgroup [ConnectedSpace R.zeroGroup]
    (h𝔱 : (R.zeroReductive hR).IsCartanSubalgebra 𝔱) (hh : R.IsCartanSubalgebra 𝔥) :
    R.cartanSubgroup 𝔥 = (R.zeroReductive hR).compactCartanSubgroup 𝔱 :=
  Subgroup.ext (mem_cartanSubgroup_iff_mem_compactCartanSubgroup hR h𝔱 hh h𝔱𝔥)

include hR in
/-- `Z(B) = B`. -/
theorem mem_cartanSubgroup_iff_mem_centralizer (hconn : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra 𝔥) (g : R.zeroGroup) :
    g ∈ R.cartanSubgroup 𝔥 ↔ g ∈ Subgroup.centralizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup) := by
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro hg b hb
    exact (R.commute_of_mem_cartanSubgroup hconn hh hb hg).eq
  · intro hg
    exact mem_cartanSubgroup_of_commute hR hh fun b hb => (hg b hb).symm

include h𝔱𝔥 in
theorem normalizer_cartanSubgroup_eq [ConnectedSpace R.zeroGroup]
    (h𝔱 : (R.zeroReductive hR).IsCartanSubalgebra 𝔱) (hh : R.IsCartanSubalgebra 𝔥) :
    Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup) =
      weylNormalizer (Subgroup.connectedComponentOfOne R.zeroGroup)
        ((R.zeroReductive hR).compactCartanSubgroup 𝔱) := by
  rw [weylNormalizer, connectedComponentOfOne_eq_top, top_inf_eq,
    cartanSubgroup_eq_compactCartanSubgroup hR h𝔱𝔥 h𝔱 hh]

include h𝔱𝔥 in
/-- **`W(⁰G, B) = N(B)/B` is the Weyl group `R₀.compactWeylGroup 𝔱 = N(B₀)/Z(B₀)`.** -/
def cartanWeylGroupEquiv (hconn : R.IsConnectedRealPoints) [ConnectedSpace R.zeroGroup]
    (h𝔱 : (R.zeroReductive hR).IsCartanSubalgebra 𝔱) (hh : R.IsCartanSubalgebra 𝔥) :
    R.cartanWeylGroup 𝔥 ≃* (R.zeroReductive hR).compactWeylGroup 𝔱 :=
  QuotientGroup.congr _ _ (MulEquiv.subgroupCongr (normalizer_cartanSubgroup_eq hR h𝔱𝔥 h𝔱 hh))
    (by
      rw [weylConjugation_ker]
      ext x
      rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv, Subgroup.mem_subgroupOf,
        Subgroup.mem_subgroupOf, Subgroup.mem_inf]
      have htop : ((x : R.zeroGroup)) ∈ Subgroup.connectedComponentOfOne R.zeroGroup :=
        (Subgroup.eq_top_iff' _).1 connectedComponentOfOne_eq_top _
      rw [and_iff_right htop]
      refine (mem_cartanSubgroup_iff_mem_centralizer hR hconn hh _).trans ?_
      show (x : R.zeroGroup) ∈ Subgroup.centralizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup) ↔ _
      rw [cartanSubgroup_eq_compactCartanSubgroup hR h𝔱𝔥 h𝔱 hh])

include h𝔱𝔥 in
theorem cartanWeylGroupEquiv_mk (hconn : R.IsConnectedRealPoints) [ConnectedSpace R.zeroGroup]
    (h𝔱 : (R.zeroReductive hR).IsCartanSubalgebra 𝔱) (hh : R.IsCartanSubalgebra 𝔥)
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) :
    cartanWeylGroupEquiv hR h𝔱𝔥 hconn h𝔱 hh (n : R.cartanWeylGroup 𝔥) =
      QuotientGroup.mk (⟨n, (normalizer_cartanSubgroup_eq hR h𝔱𝔥 h𝔱 hh) ▸ n.2⟩ :
        weylNormalizer (Subgroup.connectedComponentOfOne R.zeroGroup)
          ((R.zeroReductive hR).compactCartanSubgroup 𝔱)) :=
  rfl

/-! ### Root characters -/

/-- **The scalar by which `b ∈ B` acts on the root space of `β ∘ ι` is `ξ_β(b)`**: for a root
`β` of `𝔥` with a one-dimensional root space, if `b` acts by the scalar `c` on the root space of
`β ∘ ι` in `⁰𝔤_ℂ`, then `c = ξ_β(b)`. -/
theorem eq_cartanRootCharacter_of_rootSpace
    (h𝔱 : (R.zeroReductive hR).IsCartanSubalgebra 𝔱) (hh : R.IsCartanSubalgebra 𝔥)
    {β : 𝔥 →ₗ[ℝ] ℂ} (hβ : R.IsCartanRoot 𝔥 β)
    (hd : Module.finrank ℂ (R.cartanRootSpace 𝔥 β) = 1) (b : R.cartanSubgroup 𝔥) {c : ℂ}
    (hc : ∀ v ∈ (R.zeroReductive hR).rootSpace 𝔱 (β ∘ₗ R.zeroCartanLinearInclusion hR h𝔱𝔥),
      (R.zeroReductive hR).complexAdjoint (b : R.zeroGroup) v = c • v) :
    c = ((R.cartanRootCharacter 𝔥 β b : ℂˣ) : ℂ) := by
  set ι := R.zeroCartanLinearInclusion hR h𝔱𝔥 with hι
  set incl := R.complexZeroLieInclusion hR with hincl
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ.2
  obtain ⟨X, hX⟩ := exists_apply_zeroCartanInclusion_ne_zero hR h𝔱𝔥 h𝔱 hh hβ
  obtain ⟨v₀, hv₀⟩ := R.exists_sub_complexZeroLieInclusion_mem_center hR u
  have htmul : ∀ X' : 𝔱, (1 : ℂ) ⊗ₜ[ℝ] ((ι X' : 𝔥) : R.lieAlgebra) =
      incl ((1 : ℂ) ⊗ₜ[ℝ] (X' : (R.zeroReductive hR).lieAlgebra)) := fun X' => by
    rw [hincl, complexZeroLieInclusion_tmul]
    rfl
  have hbr : ∀ (X' : 𝔱) (w : (R.zeroReductive hR).complexLieAlgebra),
      ⁅(1 : ℂ) ⊗ₜ[ℝ] ((ι X' : 𝔥) : R.lieAlgebra), incl w⁆ =
        incl ⁅(1 : ℂ) ⊗ₜ[ℝ] (X' : (R.zeroReductive hR).lieAlgebra), w⁆ := fun X' w => by
    rw [htmul, hincl, complexZeroLieInclusion_lie]
  have hcen : ⁅(1 : ℂ) ⊗ₜ[ℝ] ((ι X : 𝔥) : R.lieAlgebra), u - incl v₀⁆ = 0 :=
    (LieModule.mem_maxTrivSubmodule ℂ _ _ _).mp hv₀ _
  have hu' : ⁅(1 : ℂ) ⊗ₜ[ℝ] ((ι X : 𝔥) : R.lieAlgebra), u⁆ =
      incl ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : (R.zeroReductive hR).lieAlgebra), v₀⁆ := by
    have e : u = incl v₀ + (u - incl v₀) := by abel
    have e' : ⁅(1 : ℂ) ⊗ₜ[ℝ] ((ι X : 𝔥) : R.lieAlgebra), incl v₀ + (u - incl v₀)⁆ =
        ⁅(1 : ℂ) ⊗ₜ[ℝ] ((ι X : 𝔥) : R.lieAlgebra), incl v₀⁆ +
          ⁅(1 : ℂ) ⊗ₜ[ℝ] ((ι X : 𝔥) : R.lieAlgebra), u - incl v₀⁆ :=
      lie_add ((1 : ℂ) ⊗ₜ[ℝ] ((ι X : 𝔥) : R.lieAlgebra)) (incl v₀) (u - incl v₀)
    rw [e, e', hcen, add_zero, hbr]
  set v : (R.zeroReductive hR).complexLieAlgebra :=
    (β (ι X))⁻¹ • ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : (R.zeroReductive hR).lieAlgebra), v₀⁆ with hvdef
  have hv : incl v = u := by
    rw [hvdef, map_smul, ← hu', (R.mem_cartanRootSpace 𝔥).1 hu (ι X), smul_smul,
      inv_mul_cancel₀ hX, one_smul]
  have hvmem : v ∈ (R.zeroReductive hR).rootSpace 𝔱 (β ∘ₗ ι) := by
    rw [mem_rootSpace]
    intro X'
    apply R.complexZeroLieInclusion_injective hR
    rw [← hincl, ← hbr, hv, map_smul, hv, LinearMap.comp_apply]
    exact (R.mem_cartanRootSpace 𝔥).1 hu (ι X')
  have h1 := complexAdjoint_eq_cartanRootCharacter_smul_of_finrank_one hd b hu
  have h2 : R.complexAdjoint ((b : R.zeroGroup) : G) u = c • u := by
    rw [← hv, hincl, R.complexAdjoint_complexZeroLieInclusion hR, hc v hvmem, map_smul]
  rw [h1] at h2
  exact (smul_left_injective ℂ hu0 h2).symm

/-! ### Determinants and the sign exponent -/

include h𝔱𝔥 in
/-- **`det(Ad(n)|_𝔥) = det(Ad(n)|_𝔱)`** for `n ∈ ⁰G` preserving `𝔥` and `𝔱`: under
`𝔥 = ι(𝔱) ⊕ (𝔥 ∩ 𝔞_G)`, `Ad(n)` acts on `ι(𝔱)` as `Ad(n)|_𝔱` and trivially on `𝔞_G`. -/
theorem det_adjoint_restrict_eq_zeroReductive
    (h𝔱 : (R.zeroReductive hR).IsCartanSubalgebra 𝔱) (hh : R.IsCartanSubalgebra 𝔥)
    (n : R.zeroGroup) (hn : ∀ X ∈ 𝔥.toSubmodule, R.adjoint (n : G) X ∈ 𝔥.toSubmodule)
    (hn₀ : ∀ X ∈ 𝔱.toSubmodule, (R.zeroReductive hR).adjoint n X ∈ 𝔱.toSubmodule) :
    LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn) =
      LinearMap.det (((R.zeroReductive hR).adjoint n).toLinearMap.restrict hn₀) := by
  set ι := R.zeroCartanLinearInclusion hR h𝔱𝔥 with hι
  set S : Submodule ℝ 𝔥 := R.lieSplitComponent.comap (𝔥.incl : 𝔥 →ₗ[ℝ] R.lieAlgebra) with hS
  set f : 𝔱 × S →ₗ[ℝ] 𝔥 := ι.coprod S.subtype with hf
  have hdisj := Submodule.disjoint_def.1 (R.isCompl_lieZeroGroup_lieSplitComponent hR).disjoint
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨X, A⟩ hXA
    have hA : ((A : 𝔥) : R.lieAlgebra) ∈ R.lieSplitComponent := A.2
    have hXA' : ι X + (A : 𝔥) = 0 := hXA
    have h1 : ((ι X : 𝔥) : R.lieAlgebra) = -((A : 𝔥) : R.lieAlgebra) :=
      eq_neg_iff_add_eq_zero.2 (congrArg (fun Y : 𝔥 => (Y : R.lieAlgebra)) hXA')
    have h2 : ((ι X : 𝔥) : R.lieAlgebra) = 0 :=
      hdisj _ (zeroCartanInclusion_mem_lieZeroGroup hR h𝔱𝔥 X) (by rw [h1]; exact neg_mem hA)
    have hιX : ι X = 0 := Subtype.ext h2
    have hX : X = 0 := zeroCartanInclusion_injective hR h𝔱𝔥 (hιX.trans (map_zero ι).symm)
    rw [hιX, zero_add] at hXA'
    exact Prod.ext hX (Subtype.ext hXA')
  have hsurj : Function.Surjective f := fun Y => by
    obtain ⟨X, A, hA, hY⟩ := exists_zeroCartanInclusion_add hR h𝔱𝔥 h𝔱 hh Y
    exact ⟨(X, ⟨A, hA⟩), hY.symm⟩
  set e : (𝔱 × S) ≃ₗ[ℝ] 𝔥 := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩ with he
  set T₀ := ((R.zeroReductive hR).adjoint n).toLinearMap.restrict hn₀ with hT₀
  have hιT : ∀ X : 𝔱,
      ((ι (T₀ X) : 𝔥) : R.lieAlgebra) = R.adjoint (n : G) ((ι X : 𝔥) : R.lieAlgebra) :=
    fun X => Subtype.ext (coe_adjoint_zeroReductive (R := R) hR n X)
  have hkey : (R.adjoint (n : G)).toLinearMap.restrict hn =
      (e : 𝔱 × S →ₗ[ℝ] 𝔥) ∘ₗ (T₀.prodMap LinearMap.id) ∘ₗ (e.symm : 𝔥 →ₗ[ℝ] 𝔱 × S) := by
    refine LinearMap.ext fun Y => ?_
    obtain ⟨⟨X, A⟩, rfl⟩ := e.surjective Y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply, LinearMap.id_apply]
    have hA : ((A : 𝔥) : R.lieAlgebra) ∈ R.lieSplitComponent := A.2
    apply Subtype.ext
    show R.adjoint (n : G) (((ι X : 𝔥) : R.lieAlgebra) + ((A : 𝔥) : R.lieAlgebra)) =
      ((ι (T₀ X) : 𝔥) : R.lieAlgebra) + ((A : 𝔥) : R.lieAlgebra)
    rw [map_add, R.adjoint_eq_self_of_mem_lieSplitComponent hR _ hA, hιT]
  rw [hkey, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

omit h𝔱𝔥 in
/-- `dim(⁰𝔤 ∩ 𝔭) + dim 𝔞_G = dim 𝔭`, written with the `𝔭` of `R.zeroReductive`. -/
theorem finrank_pSpace_zeroReductive_add :
    Module.finrank ℝ (R.zeroReductive hR).pSpace + Module.finrank ℝ R.lieSplitComponent =
      Module.finrank ℝ R.pSpace := by
  have hsplit : R.lieSplitComponent ≤ R.pSpace := inf_le_left
  have himg : (R.zeroReductive hR).pSpace.map
      ((R.zeroLieInclusion hR : (R.zeroReductive hR).lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra) :
        (R.zeroReductive hR).lieAlgebra →ₗ[ℝ] R.lieAlgebra) = R.pSpace ⊓ R.lieZeroGroup := by
    ext X
    rw [Submodule.mem_map, Submodule.mem_inf]
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact ⟨hY, R.zeroLieInclusion_mem_lieZeroGroup hR Y⟩
    · rintro ⟨hX, hX0⟩
      obtain ⟨Y, rfl⟩ := R.exists_zeroLieInclusion_eq hR hX0
      exact ⟨Y, hX, rfl⟩
  have e := Submodule.equivMapOfInjective _ (R.zeroLieInclusion_injective hR)
    (R.zeroReductive hR).pSpace
  rw [e.finrank_eq, himg]
  have hsup : R.pSpace ⊓ R.lieZeroGroup ⊔ R.lieSplitComponent = R.pSpace := by
    rw [inf_sup_assoc_of_le _ hsplit, (R.isCompl_lieZeroGroup_lieSplitComponent hR).sup_eq_top,
      inf_top_eq]
  have hinf : R.pSpace ⊓ R.lieZeroGroup ⊓ R.lieSplitComponent = ⊥ := by
    rw [eq_bot_iff]
    intro X hX
    exact (Submodule.mem_bot ℝ).2 (Submodule.disjoint_def.1
      (R.isCompl_lieZeroGroup_lieSplitComponent hR).disjoint X hX.1.2 hX.2)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (R.pSpace ⊓ R.lieZeroGroup)
    R.lieSplitComponent
  rw [hsup, hinf, finrank_bot, add_zero] at h
  exact h.symm

omit h𝔱𝔥 in
/-- **The sign exponent `q = (dim 𝔭 − dim 𝔞_G)/2` of `⁰G` is that of `G`.** -/
theorem signExponent_zeroReductive :
    (Module.finrank ℝ (R.zeroReductive hR).pSpace -
        Module.finrank ℝ (R.zeroReductive hR).lieSplitComponent) / 2 =
      (Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2 := by
  have h0 : Module.finrank ℝ (R.zeroReductive hR).lieSplitComponent = 0 := by
    rw [R.zeroReductive_lieSplitComponent hR]
    exact finrank_bot ℝ _
  rw [h0, Nat.sub_zero, ← finrank_pSpace_zeroReductive_add hR, Nat.add_sub_cancel]

end Langlands.RealReductive.RealReductiveGroup
