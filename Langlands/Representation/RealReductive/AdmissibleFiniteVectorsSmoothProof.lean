import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.HarishChandraClosure

/-!
# Proof of `AdmissibleFiniteVectorsSmoothStatement`

This module assembles `AdmissibleFiniteVectorsSmoothStatement`: part (i) is
`kFiniteVectors_le_smoothVectorsFrechet`; part (iii) combines density of `K`-finite vectors
(`topologicalClosure_inf_kFiniteVectors`), recovery of a `K`-stable space of `K`-finite vectors
from its closure (`topologicalClosure_inf_kFiniteVectors_of_le`), and `G`-invariance of the
closure of a `(𝔤_ℂ, K)`-submodule (`topologicalClosure_map_invariant`); part (ii) follows from
part (iii).
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

section

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {π : FrechetRepresentation.{v, w} G}
  {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}

/-- For admissible `π`, a closed `G`-invariant subspace `W` is the closure of `W ∩ V_K`, written
with the inclusion `ι` of the Harish-Chandra space as the closure of `ι (ι⁻¹ W)` (Knapp 1986,
printed p. 212: the paragraph preceding Theorem 8.9, and the proof of Corollary 8.10). -/
theorem topologicalClosure_map_comap_harishChandraSpace
    (hadm : IsAdmissibleLC π.action R.maximalCompact) (W : Submodule ℂ π.Space)
    (hW : IsClosed (W : Set π.Space)) (hWG : ∀ (g : G), ∀ w ∈ W, π.action g w ∈ W) :
    ((W.comap (harishChandraSpace R π).subtype).map
      (harishChandraSpace R π).subtype).topologicalClosure = W := by
  rw [Submodule.map_comap_subtype, harishChandraSpace_eq_kFiniteVectors R π hadm, inf_comm]
  exact topologicalClosure_inf_kFiniteVectors R π W hW hWG

/-- Let `π` be admissible and `(ρ, dπ)` a Harish-Chandra module structure on its Harish-Chandra
space (the smooth `K`-finite vectors). A `ρ`-stable subspace `U` of the Harish-Chandra space is the
preimage of the closure of its image (the equality `Ū₀ ∩ V₀ = U₀` in the statement of Knapp 1986,
Corollary 8.10, printed p. 212). -/
theorem topologicalClosure_map_comap_eq (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hHC : IsHarishChandraModuleOf R π ρ dπ) (U : Submodule ℂ (harishChandraSpace R π))
    (hUK : ∀ (k : R.maximalCompact), ∀ x ∈ U, ρ k x ∈ U) :
    (U.map (harishChandraSpace R π).subtype).topologicalClosure.comap
      (harishChandraSpace R π).subtype = U := by
  have hle : U.map (harishChandraSpace R π).subtype ≤
      Langlands.Archimedean.kFiniteVectors π.linearRepresentation R.maximalCompact := by
    rw [← harishChandraSpace_eq_kFiniteVectors R π hadm]
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hσ : ∀ k : R.maximalCompact, ∀ y ∈ U.map (harishChandraSpace R π).subtype,
      π.action k y ∈ U.map (harishChandraSpace R π).subtype := by
    rintro k _ ⟨x, hx, rfl⟩
    exact ⟨ρ k x, hUK k x hx, hHC.1 k x⟩
  have h := topologicalClosure_inf_kFiniteVectors_of_le R π hadm _ hle hσ
  ext x
  rw [Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · intro hx
    have hxK : (x : π.Space) ∈
        Langlands.Archimedean.kFiniteVectors π.linearRepresentation R.maximalCompact := by
      rw [← harishChandraSpace_eq_kFiniteVectors R π hadm]
      exact x.2
    have hmem : (x : π.Space) ∈ U.map (harishChandraSpace R π).subtype := by
      rw [← h]
      exact ⟨hx, hxK⟩
    obtain ⟨y, hy, hyx⟩ := hmem
    rwa [← Subtype.val_injective hyx]
  · intro hx
    exact Submodule.le_topologicalClosure _ ⟨x, hx, rfl⟩

/-- **Irreducibility is detected by the Harish-Chandra module** (Knapp 1986, Corollary 8.11). For
admissible `π` with a Harish-Chandra module structure `(ρ, dπ)` on its Harish-Chandra space (the
smooth `K`-finite vectors), `π` is topologically irreducible if and only if `(ρ, dπ)` is an
irreducible `(𝔤_ℂ, K)`-module. -/
theorem isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule
    (hadm : IsAdmissibleLC π.action R.maximalCompact) (hHC : IsHarishChandraModuleOf R π ρ dπ) :
    IsTopologicallyIrreducibleLC π.action ↔ Langlands.Archimedean.IsIrreducibleGKModule ρ dπ := by
  have hdense : (harishChandraSpace R π).topologicalClosure = ⊤ := by
    have h := topologicalClosure_inf_kFiniteVectors R π ⊤ isClosed_univ fun _ _ _ => trivial
    rwa [top_inf_eq, ← harishChandraSpace_eq_kFiniteVectors R π hadm] at h
  have hbot : (⊥ : Submodule ℂ π.Space).topologicalClosure = ⊥ :=
    le_bot_iff.1 (Submodule.topologicalClosure_minimal _ le_rfl (by
      rw [Submodule.bot_coe]
      exact isClosed_singleton))
  constructor
  · rintro ⟨hnt, hirr⟩
    refine ⟨?_, fun U hUK hUd => ?_⟩
    · by_contra hH
      rw [not_nontrivial_iff_subsingleton] at hH
      have hH0 : harishChandraSpace R π = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_bot]
        exact congrArg Subtype.val
          (Subsingleton.elim (⟨x, hx⟩ : harishChandraSpace R π) 0)
      rw [hH0, hbot] at hdense
      exact bot_ne_top hdense
    · rcases hirr _ (Submodule.isClosed_topologicalClosure _)
          (topologicalClosure_map_invariant hadm hHC U hUK hUd) with h | h
      · left
        rw [← topologicalClosure_map_comap_eq hadm hHC U hUK, h, Submodule.comap_bot,
          Submodule.ker_subtype]
      · right
        rw [← topologicalClosure_map_comap_eq hadm hHC U hUK, h, Submodule.comap_top]
  · rintro ⟨hnt, hirr⟩
    refine ⟨?_, fun W hW hWG => ?_⟩
    · obtain ⟨x, y, hxy⟩ := hnt
      exact ⟨x, y, fun h => hxy (Subtype.val_injective h)⟩
    · obtain ⟨hK, hd⟩ := harishChandra_comap_invariant R π hHC W hW hWG
      rcases hirr _ hK hd with h | h
      · left
        rw [← topologicalClosure_map_comap_harishChandraSpace hadm W hW hWG, h,
          Submodule.map_bot, hbot]
      · right
        rw [← topologicalClosure_map_comap_harishChandraSpace hadm W hW hWG, h,
          Submodule.map_subtype_top, hdense]

end

/-- **`K`-finite vectors of an admissible Fréchet representation are smooth, and the
Harish-Chandra module detects irreducibility and closed invariant subspaces** (Knapp 1986,
Proposition 8.5, Theorems 8.7 and 8.9, Corollaries 8.10–8.11, proved there for linear
connected reductive groups and admissible representations on Hilbert spaces). -/
theorem admissibleFiniteVectorsSmooth : AdmissibleFiniteVectorsSmoothStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R π hadm
  refine ⟨⟨kFiniteVectors_le_smoothVectorsFrechet R π hadm,
    harishChandraSpace_eq_kFiniteVectors R π hadm⟩, fun ρ dπ hHC =>
    ⟨isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule hadm hHC, fun W hW hWG =>
      ⟨harishChandra_comap_invariant R π hHC W hW hWG,
        topologicalClosure_map_comap_harishChandraSpace hadm W hW hWG⟩, fun U hUK hUd =>
      ⟨topologicalClosure_map_invariant hadm hHC U hUK hUd,
        topologicalClosure_map_comap_eq hadm hHC U hUK⟩⟩⟩

end Langlands.RealReductive
