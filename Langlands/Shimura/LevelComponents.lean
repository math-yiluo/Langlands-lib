import Langlands.Shimura.Levels
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Group

/-! # Arithmetic charts of double-quotient level spaces -/

set_option autoImplicit false

namespace Langlands.Shimura.LevelSpace

open Set Topology

universe u v w

variable {Γ : Type u} {G : Type v} {X : Type w}
  [Group Γ] [Group G] [MulAction Γ X] (ι : Γ →* G) (K : Subgroup G)

/-- The inverse image of `g K g⁻¹` in the group acting on the domain. -/
def componentStabilizer (g : G) : Subgroup Γ :=
  (K.map (MulAut.conj g).toMonoidHom).comap ι

theorem mem_componentStabilizer_iff (g : G) (γ : Γ) :
    γ ∈ componentStabilizer ι K g ↔ g⁻¹ * ι γ * g ∈ K := by
  constructor
  · rintro ⟨k, hk, h⟩
    change g * k * g⁻¹ = ι γ at h
    rwa [← h, show g⁻¹ * (g * k * g⁻¹) * g = k by group]
  · intro h
    refine ⟨g⁻¹ * ι γ * g, h, ?_⟩
    change g * (g⁻¹ * ι γ * g) * g⁻¹ = ι γ
    group

private theorem mem_componentStabilizer_iff_exists (g : G) (γ : Γ) :
    γ ∈ componentStabilizer ι K g ↔ ∃ k ∈ K, g = ι γ * g * k := by
  rw [mem_componentStabilizer_iff]
  constructor
  · intro h
    exact ⟨_, K.inv_mem h, by group⟩
  · rintro ⟨k, hk, h⟩
    have he : g⁻¹ * ι γ * g = k⁻¹ := by
      calc
        g⁻¹ * ι γ * g = g⁻¹ * (ι γ * g * k) * k⁻¹ := by group
        _ = k⁻¹ := by rw [← h, inv_mul_cancel, one_mul]
    rwa [he, inv_mem_iff]

/-- The quotient of the domain by the stabilizer of the finite right coset `g K`. -/
abbrev ComponentSpace (g : G) : Type w :=
  Quotient (MulAction.orbitRel (componentStabilizer ι K g) X)

/-- The chart over the finite double coset represented by `g`, sending `[x]` to `[x,g]`. -/
def componentMap (g : G) : ComponentSpace (X := X) ι K g → LevelSpace (X := X) ι K :=
  Quotient.lift (fun x => mk K (x, g)) fun x y h => by
    obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.mp h
    obtain ⟨k, hk, hg⟩ := (mem_componentStabilizer_iff_exists ι K g γ.val).mp γ.property
    exact ((mk_eq_mk K (y, g) (x, g)).mpr ⟨γ.val, k, hk, hγ.symm, hg⟩).symm

@[simp]
theorem componentMap_mk (g : G) (x : X) :
    componentMap ι K g (Quotient.mk'' x) = mk K (x, g) := rfl

theorem componentMap_injective (g : G) :
    Function.Injective (componentMap (X := X) ι K g) := by
  intro q r h
  induction q using Quotient.inductionOn with
  | h x =>
    induction r using Quotient.inductionOn with
    | h y =>
      obtain ⟨γ, k, hk, hy, hg⟩ := (mk_eq_mk K (x, g) (y, g)).mp h
      exact (Quotient.sound (MulAction.orbitRel_apply.mpr
        ⟨⟨γ, (mem_componentStabilizer_iff_exists ι K g γ).mpr ⟨k, hk, hg⟩⟩, hy.symm⟩)).symm

theorem mem_range_componentMap_iff (x : X) (g h : G) :
    mk K (x, h) ∈ range (componentMap (X := X) ι K g) ↔
      ∃ γ : Γ, ∃ k ∈ K, h = ι γ * g * k := by
  constructor
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with
    | h y =>
      obtain ⟨γ, k, hk, _, hh⟩ := (mk_eq_mk K (y, g) (x, h)).mp hq
      exact ⟨γ, k, hk, hh⟩
  · rintro ⟨γ, k, hk, rfl⟩
    exact ⟨Quotient.mk'' (γ⁻¹ • x),
      (mk_eq_mk K _ _).mpr ⟨γ, k, hk, by simp, rfl⟩⟩

/-- Two charts over the finite double-coset space have equal or disjoint images. -/
theorem componentMap_range_eq_or_disjoint (g h : G) :
    range (componentMap (X := X) ι K g) = range (componentMap (X := X) ι K h) ∨
      Disjoint (range (componentMap (X := X) ι K g)) (range (componentMap (X := X) ι K h)) := by
  by_cases hh : ∃ γ : Γ, ∃ k ∈ K, h = ι γ * g * k
  · obtain ⟨γ, k, hk, rfl⟩ := hh
    left
    apply Subset.antisymm
    · rintro _ ⟨q, rfl⟩
      induction q using Quotient.inductionOn with
      | h x =>
        exact (mem_range_componentMap_iff ι K x _ _).mpr
          ⟨γ⁻¹, k⁻¹, K.inv_mem hk, by rw [map_inv]; group⟩
    · rintro _ ⟨q, rfl⟩
      induction q using Quotient.inductionOn with
      | h x => exact (mem_range_componentMap_iff ι K x _ _).mpr ⟨γ, k, hk, rfl⟩
  · right
    rw [Set.disjoint_right]
    rintro _ ⟨q, rfl⟩ hq
    induction q using Quotient.inductionOn with
    | h x => exact hh ((mem_range_componentMap_iff ι K x g h).mp hq)

section Topology

variable [TopologicalSpace X] [TopologicalSpace G] [ContinuousConstSMul Γ X]
  [SeparatelyContinuousMul G]

/-- Saturation under the two group actions preserves openness. -/
theorem isOpenMap_mk : IsOpenMap (mk (X := X) (ι := ι) K) := by
  intro U hU
  change IsOpen (mk K ⁻¹' (mk K '' U))
  have hr : mk K ⁻¹' (mk (ι := ι) K '' U) =
      ⋃ γ : Γ, ⋃ k : K, (fun p : X × G => (γ • p.1, ι γ * p.2 * (k : G))) '' U := by
    ext p
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨q, hq, hp⟩
      obtain ⟨γ, k, hk, h₁, h₂⟩ := (mk_eq_mk K q p).mp hp
      exact ⟨γ, ⟨k, hk⟩, q, hq, Prod.ext h₁.symm h₂.symm⟩
    · rintro ⟨γ, k, q, hq, rfl⟩
      exact ⟨q, hq, (mk_eq_mk K _ _).mpr ⟨γ, k.val, k.property, rfl, rfl⟩⟩
  rw [hr]
  exact isOpen_iUnion fun γ => isOpen_iUnion fun k =>
    ((Homeomorph.smul (α := X) γ).prodCongr
      ((Homeomorph.mulLeft (ι γ)).trans (Homeomorph.mulRight k.val))).isOpenMap _ hU

omit [ContinuousConstSMul Γ X] [SeparatelyContinuousMul G] in
theorem continuous_componentMap (g : G) :
    Continuous (componentMap (X := X) ι K g) := by
  apply Continuous.quotient_lift
  exact (continuous_mk K).comp (continuous_id.prodMk continuous_const)

theorem isOpenMap_componentMap (hK : IsOpen (K : Set G)) (g : G) :
    IsOpenMap (componentMap (X := X) ι K g) := by
  intro U hU
  let j : X → ComponentSpace (X := X) ι K g := Quotient.mk''
  have h : componentMap ι K g '' U =
      mk K '' ((j ⁻¹' U) ×ˢ ((g * ·) '' (K : Set G))) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      induction q using Quotient.inductionOn with
      | h x => exact ⟨(x, g), ⟨hq, 1, K.one_mem, mul_one g⟩, rfl⟩
    · rintro ⟨⟨x, _⟩, ⟨hx, k, hk, rfl⟩, rfl⟩
      exact ⟨j x, hx, (mk_eq_mk K (x, g) (x, g * k)).mpr
        ⟨1, k, hk, by simp, by simp⟩⟩
  rw [h]
  exact isOpenMap_mk ι K _ ((hU.preimage continuous_quotient_mk').prod
    (isOpenMap_mul_left g _ hK))

theorem isOpenEmbedding_componentMap (hK : IsOpen (K : Set G)) (g : G) :
    IsOpenEmbedding (componentMap (X := X) ι K g) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_componentMap ι K g)
    (componentMap_injective ι K g) (isOpenMap_componentMap ι K hK g)

/-- The quotient by the stabilizer is homeomorphic to its open image in the level. -/
noncomputable def componentHomeomorph (hK : IsOpen (K : Set G)) (g : G) :
    ComponentSpace (X := X) ι K g ≃ₜ range (componentMap (X := X) ι K g) :=
  (isOpenEmbedding_componentMap ι K hK g).isEmbedding.toHomeomorph

/-- Separation in the level space is equivalent to separation in each arithmetic chart. -/
theorem t2Space_iff_components (hK : IsOpen (K : Set G)) :
    T2Space (LevelSpace (X := X) ι K) ↔ ∀ g, T2Space (ComponentSpace (X := X) ι K g) := by
  constructor
  · intro h g
    let := h
    exact (isOpenEmbedding_componentMap ι K hK g).isEmbedding.t2Space
  · intro hs
    constructor
    intro p q hpq
    induction p using Quotient.inductionOn with
    | h p =>
      induction q using Quotient.inductionOn with
      | h q =>
        let a := componentMap (X := X) ι K p.2
        let b := componentMap (X := X) ι K q.2
        have ha : IsOpenMap a := isOpenMap_componentMap ι K hK p.2
        have hb : IsOpenMap b := isOpenMap_componentMap ι K hK q.2
        have hp : mk K p ∈ range a := ⟨Quotient.mk'' p.1, rfl⟩
        have hq : mk K q ∈ range b := ⟨Quotient.mk'' q.1, rfl⟩
        rcases componentMap_range_eq_or_disjoint (X := X) ι K p.2 q.2 with he | hd
        · change range a = range b at he
          obtain ⟨y, hy⟩ := he.symm ▸ hq
          have hxy : (Quotient.mk'' p.1 : ComponentSpace (X := X) ι K p.2) ≠ y :=
            fun eq => hpq ((congrArg a eq).trans hy)
          let := hs p.2
          obtain ⟨U, V, hU, hV, hx, hyV, hUV⟩ := t2_separation hxy
          refine ⟨a '' U, a '' V, ha _ hU, ha _ hV, ⟨_, hx, rfl⟩, ⟨y, hyV, hy⟩, ?_⟩
          exact hUV.image (componentMap_injective ι K p.2).injOn
            (subset_univ _) (subset_univ _)
        · exact ⟨range a, range b, ha.isOpen_range, hb.isOpen_range, hp, hq, hd⟩

end Topology
end Langlands.Shimura.LevelSpace
