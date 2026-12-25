import Langlands.Stabilization.Ordinary.Local.WeilLevelAbelianization

/-! # The closed commutator subgroup at a finite Galois layer -/

namespace Langlands.Stabilization.Ordinary.Local

open Langlands.ClassFieldTheory.Global Topology Filter

universe u

attribute [local instance] FiniteGaloisLayer.galoisTopology

variable {c : FundamentalClass.ClassFamily.{u}} {F : Type u} [Field F] [NumberField F]
  {Ω : Type u} [Field Ω] [Algebra F Ω] {h : FundamentalClass.Restriction c}
  (S : WeilMapSystem c F Ω h)

private theorem level_neighborhood (K : FiniteGaloisIntermediateField F Ω) (x : S.WeilGroup)
    {V : Set S.WeilGroup} (hV : V ∈ 𝓝 x) :
    ∃ L : FiniteGaloisIntermediateField F Ω, K ≤ L ∧
      ∃ T ∈ 𝓝 (S.toLevel L x), (S.toLevel L) ⁻¹' T ⊆ V := by
  let B := fun L => comap (S.toLevel L) (𝓝 (S.toLevel L x))
  have hB : 𝓝 x = ⨅ L, B L := by
    rw [nhds_induced (fun y : S.WeilGroup => y.val) x, nhds_pi, Filter.pi, comap_iInf]
    simp only [comap_comap]
    rfl
  have hle : Antitone B := by
    intro L M hLM V hV
    obtain ⟨T, hT, hsub⟩ := mem_comap.mp hV
    refine mem_comap.mpr ⟨S.map hLM ⁻¹' T, ?_, ?_⟩
    · apply (S.map hLM).continuous.continuousAt.preimage_mem_nhds
      change T ∈ 𝓝 (S.map hLM (S.toLevel M x))
      rwa [S.map_toLevel hLM]
    · intro y hy
      apply hsub
      change S.map hLM (S.toLevel M y) ∈ T at hy
      rwa [S.map_toLevel hLM] at hy
  rw [hB, mem_iInf_of_directed hle.directed_ge] at hV
  obtain ⟨L, hL⟩ := hV
  exact ⟨K ⊔ L, le_sup_left, mem_comap.mp (hle (le_sup_right : L ≤ K ⊔ L) hL)⟩

private theorem level_open (hs : ∀ L, Function.Surjective (S.toLevel L))
    (K : FiniteGaloisIntermediateField F Ω) : IsOpenMap (S.toLevel K) := by
  intro V hV
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨L, hKL, T, hT, hsub⟩ := level_neighborhood S K x (hV.mem_nhds hx)
  let := FiniteGaloisLayer.algebra hKL
  have := FiniteGaloisLayer.isScalarTower hKL
  have hN := (S.isWeilMap hKL).isOpenMap.image_mem_nhds hT
  rw [S.map_toLevel] at hN
  apply mem_of_superset hN
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨y, rfl⟩ := hs L t
  exact ⟨y, hsub ht, (S.map_toLevel hKL y).symm⟩

private theorem transition_kernel (hs : ∀ L, Function.Surjective (S.toLevel L))
    {K L : FiniteGaloisIntermediateField F Ω} (hKL : K ≤ L) :
    let U := ((RelativeWeilGroup.projection c F K).comp (S.toLevel K).toMonoidHom).ker
    (S.map hKL).toMonoidHom.ker =
      (Subgroup.map (S.toLevel L).toMonoidHom ⁅U, U⁆).topologicalClosure := by
  intro U
  let := FiniteGaloisLayer.algebra hKL
  have := FiniteGaloisLayer.isScalarTower hKL
  have him : U.map (S.toLevel L).toMonoidHom = RelativeWeilGroup.levelSubgroup c F K L := by
    rw [RelativeWeilGroup.levelSubgroup_eq_ker]
    have he (y : S.WeilGroup) :
        AlgEquiv.restrictNormalHom K (RelativeWeilGroup.projection c F L (S.toLevel L y)) =
          RelativeWeilGroup.projection c F K (S.toLevel K y) := by
      rw [← S.projection_map hKL, S.map_toLevel]
    ext t
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (he y).trans hy
    · obtain ⟨y, rfl⟩ := hs L t
      exact fun hy => ⟨y, (he y).symm.trans hy, rfl⟩
  rw [(S.isWeilMap hKL).ker_eq, Subgroup.map_commutator, him]
  rfl

/-- The limit projection is open and has the asserted closed commutator kernel. -/
theorem weilLevelAbelianization : WeilLevelAbelianizationStatement.{u} := by
  intro c F _ _ Ω _ _ h S hs K U
  refine ⟨level_open S hs K, le_antisymm ?_ ?_⟩
  · intro x hx
    apply mem_closure_iff_nhds.mpr
    intro V hV
    obtain ⟨L, hKL, T, hT, hsub⟩ := level_neighborhood S K x hV
    have hxL : S.toLevel L x ∈ (S.map hKL).toMonoidHom.ker := (S.map_toLevel hKL x).trans hx
    rw [transition_kernel S hs hKL] at hxL
    obtain ⟨_, ht, y, hy, rfl⟩ := mem_closure_iff_nhds.mp hxL T hT
    exact ⟨y, hsub ht, hy⟩
  · intro x hx
    have hm : Set.MapsTo (S.toLevel K) (↑⁅U, U⁆ : Set S.WeilGroup)
        ↑(Subgroup.map (S.toLevel K).toMonoidHom ⁅U, U⁆) := fun y hy => ⟨y, hy, rfl⟩
    have hk : S.toLevel K x ∈ (S.map (le_refl K)).toMonoidHom.ker := by
      rw [transition_kernel S hs]
      exact hm.closure (S.toLevel K).continuous hx
    exact (S.map_self K _).symm.trans hk

end Langlands.Stabilization.Ordinary.Local
