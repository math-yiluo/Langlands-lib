import Langlands.Representation.Archimedean.HighestWeightCyclicIntertwiner
import Langlands.Representation.RealReductive.CompactCartanCentralCharacter
import Langlands.Representation.RealReductive.CompactCartanLowestWeightSpectrum
import Langlands.Representation.RealReductive.CompactCartanTensorWeights

/-! # Weights of a cyclic lowest-weight module -/

noncomputable section

open LieModule Langlands.Algebra.HarishChandra Langlands.Algebra.UniversalEnveloping
  Langlands.Archimedean
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {V : Type w} [AddCommGroup V] [Module ℂ V]

/-- Weights obtained from a base weight by adding a nonempty sum of positive roots. -/
def compactCartanRaisedWeights (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (η : 𝔱 →ₗ[ℝ] ℂ) :
    Set (𝔱 →ₗ[ℝ] ℂ) :=
  {γ | ∃ roots : List (𝔱 →ₗ[ℝ] ℂ), roots ≠ [] ∧
    (∀ α ∈ roots, α ∈ Δ) ∧ γ = η + roots.sum}

/-- The simultaneous eigenspaces of the compact Cartan are independent. -/
theorem iSupIndep_compactCartanWeightSpace (h𝔱 : R.IsCartanSubalgebra 𝔱)
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) :
    iSupIndep fun γ : 𝔱 →ₗ[ℝ] ℂ => R.compactCartanWeightSpace d γ := by
  let a (X : 𝔱) := d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))
  have hcomm (X Y : 𝔱) : Commute (a X) (a Y) := by
    apply sub_eq_zero.mp
    change ⁅d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)),
      d ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra))⁆ = 0
    let : IsLieAbelian 𝔱 := R.isLieAbelian_of_isCartanSubalgebra h𝔱
    rw [← LieHom.map_lie, LieAlgebra.ExtendScalars.bracket_tmul, ← LieSubalgebra.coe_bracket,
      trivial_lie_zero 𝔱 𝔱 X Y, ZeroMemClass.coe_zero, TensorProduct.tmul_zero, map_zero]
  have hindep := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo a
    (fun X Y c => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm Y X) c)
  refine (hindep.comp (DFunLike.coe_injective (F := 𝔱 →ₗ[ℝ] ℂ))).mono fun γ x hx => ?_
  simp only [Function.comp_apply, Submodule.mem_iInf]
  intro X
  exact Module.End.eigenspace_le_maxGenEigenspace
    (Module.End.mem_eigenspace_iff.mpr ((R.mem_compactCartanWeightSpace.mp hx) X))

set_option maxHeartbeats 600000 in
/-- In a cyclic lowest-weight module, all weights are positive-root shifts of
the lowest weight, and its weight space is the generating line. -/
theorem compactCartanWeightSpaces_of_cyclic_lowestWeight
    (h𝔱 : R.IsCompactCartan 𝔱) {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V} {η : 𝔱 →ₗ[ℝ] ℂ} {f : V}
    (hη : f ∈ R.compactCartanWeightSpace d η)
    (hkill : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), d Y f = 0)
    (hcyc : cyclicLieSubmodule d f = ⊤) :
    R.HasPositiveRootShiftWeights Δ η d ∧ R.compactCartanWeightSpace d η = ℂ ∙ f := by
  classical
  obtain ⟨X₀, hX₀, hΔX₀⟩ := hΔ
  obtain ⟨B, α, hw, hb, -⟩ := R.exists_sortedWeightBasis h𝔱 X₀ hX₀
  let grade (i : Fin B.n) := (α i X₀).im
  have hweight (i : Fin B.n) :
      realWeight B.w (-Complex.I • R.complexCartanOne X₀) i = grade i := by
    simp [realWeight, hw, grade, map_smul, R.complexCartanForm_one, Complex.mul_re]
  have hgrade : Antitone grade := by
    intro i j hij
    simpa only [hweight] using B.antitone hij
  have hroot (i : Fin B.n) (hi : α i ≠ 0) : R.IsRoot 𝔱 (α i) := by
    refine ⟨hi, fun h => B.b.ne_zero i ?_⟩
    have hmem : B.b i ∈ R.rootSpace 𝔱 (α i) := hb i
    simpa [h] using hmem
  have hzero (i : Fin B.n) (hi : grade i = 0) : α i = 0 := by
    by_contra hn
    exact hX₀ _ (hroot i hn)
      (Complex.ext ((compactCartanRootNegation R 𝔱 h𝔱 _ (hroot i hn)).1 X₀) hi)
  have hneg (i : Fin B.n) (hi : grade i < 0) : -(α i) ∈ Δ := by
    have hn : α i ≠ 0 := fun h => hi.ne (by simp [grade, h])
    rw [hΔX₀]
    exact ⟨(compactCartanRootNegation R 𝔱 h𝔱 _ (hroot i hn)).2, by simpa [grade] using hi⟩
  have hpos (i : Fin B.n) (hi : 0 < grade i) : α i ∈ Δ :=
    (R.sortedWeightBasis_realWeight_pos_iff hΔX₀ B hw hb i).mp (by rwa [hweight])
  let W := R.compactCartanWeightSpace d (𝔱 := 𝔱)
  let L : Submodule ℂ V := ℂ ∙ f
  let S := R.compactCartanRaisedWeights Δ η
  let M := ⨆ γ ∈ S, W γ
  have hL : L ≤ W η := (Submodule.span_singleton_le_iff_mem f (W η)).mpr hη
  have hline (i : Fin B.n) (hi : grade i ≤ 0) : d (B.b i) f ∈ L := by
    rcases lt_or_eq_of_le hi with hlt | heq
    · have hmem : B.b i ∈ R.rootSpace 𝔱 (α i) := hb i
      rw [hkill (-(α i)) (hneg i hlt) _ (by simpa only [neg_neg] using hmem)]
      exact L.zero_mem
    · obtain ⟨U, Z, hz⟩ := R.exists_cartan_parts_of_mem_zeroRootSpace h𝔱.1
        (hzero i heq ▸ hb i)
      have hI : Complex.I ⊗ₜ[ℝ] (Z : R.lieAlgebra) =
          Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hf := R.mem_compactCartanWeightSpace.mp hη
      rw [hz, hI, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hf U, hf Z]
      exact L.add_mem (L.smul_mem _ (Submodule.mem_span_singleton_self f))
        (L.smul_mem _ (L.smul_mem _ (Submodule.mem_span_singleton_self f)))
  have hraise {β : 𝔱 →ₗ[ℝ] ℂ} {Y : R.complexLieAlgebra}
      (hβ : β ∈ Δ) (hY : Y ∈ R.rootSpace 𝔱 β) : L ⊔ M ≤ M.comap (d Y) := by
    have hshift {γ : 𝔱 →ₗ[ℝ] ℂ} {x : V} (hx : x ∈ W γ) (hγ : γ + β ∈ S) :
        d Y x ∈ M :=
      Submodule.mem_iSup_of_mem (γ + β) (Submodule.mem_iSup_of_mem hγ
        (R.mem_compactCartanWeightSpace_root_apply hx hY))
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ rfl
      exact hshift hη ⟨[β], by simp, by simpa using hβ, by simp⟩
    · refine iSup₂_le fun γ hγ x hx => hshift hx ?_
      obtain ⟨roots, hne, hroots, rfl⟩ := hγ
      refine ⟨roots ++ [β], by simp, ?_, by simp [List.sum_append, add_assoc]⟩
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hroots a ha
      · simpa only [List.mem_singleton.mp ha] using hβ
  let φ := (LinearMap.applyₗ f).comp (UniversalEnvelopingAlgebra.lift ℂ d).toLinearMap
  have hcons (i : Fin B.n) (l : List (Fin B.n)) :
      φ (basisWord B.b (i :: l)) = d (B.b i) (φ (basisWord B.b l)) := by
    simp [φ, Module.End.mul_apply]
  have hnonpos (l : List (Fin B.n)) (hl : ∀ i ∈ l, grade i ≤ 0) :
      φ (basisWord B.b l) ∈ L := by
    induction l with
    | nil => simp [φ, L]
    | cons i l ih =>
      rw [hcons]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (ih fun j hj => hl j (by simp [hj]))
      rw [← hc, map_smul]
      exact L.smul_mem c (hline i (hl i (by simp)))
  have hword (l : List (Fin B.n)) (hl : l.Pairwise (· ≤ ·)) :
      φ (basisWord B.b l) ∈ L ⊔ M := by
    induction l with
    | nil => exact Submodule.mem_sup_left (hnonpos [] (by simp))
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := List.pairwise_cons.mp hl
      by_cases hg : 0 < grade i
      · rw [hcons]
        exact Submodule.mem_sup_right (hraise (hpos i hg) (hb i) (ih hl))
      · apply Submodule.mem_sup_left (hnonpos (i :: l) ?_)
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_of_not_gt hg
        · exact (hgrade (hi j hj)).trans (le_of_not_gt hg)
  have hle : cyclicLieSubmodule d f ≤ L ⊔ M := by
    rintro _ ⟨z, rfl⟩
    have h : Submodule.span ℂ (Set.range (orderedPBWMonomial B.b)) ≤ (L ⊔ M).comap φ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨e, rfl⟩
      change φ (orderedPBWMonomial B.b e) ∈ L ⊔ M
      rw [← exponentWord_product B.b e]
      exact hword (exponentWord e) (exponentWord_pairwise e)
    exact h ((orderedPBWMonomial_span B.b).symm ▸ Submodule.mem_top)
  have htop : L ⊔ M = ⊤ := top_unique (hcyc ▸ hle)
  have hspan : (⨆ γ ∈ insert η S, W γ) = ⊤ := by
    rw [iSup_insert]
    apply top_unique
    rw [← htop]
    exact sup_le_sup_right hL M
  have hindep := R.iSupIndep_compactCartanWeightSpace h𝔱.1 d
  refine ⟨⟨?_, ?_⟩, le_antisymm ?_ hL⟩
  · apply top_unique
    rw [← hspan]
    exact iSup₂_le fun γ _ => le_iSup W γ
  · intro γ hγ
    rcases Set.mem_insert_iff.mp (hindep.mem_of_biSup_eq_top hspan hγ) with rfl | hγ
    · exact ⟨[], by simp, by simp⟩
    · obtain ⟨roots, -, hroots, he⟩ := hγ
      exact ⟨roots, hroots, he⟩
  · have hnot : η ∉ S := by
      rintro ⟨roots, hne, hroots, he⟩
      let evalIm : (𝔱 →ₗ[ℝ] ℂ) →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X₀
      have hposSum : 0 < evalIm roots.sum := by
        rw [map_list_sum]
        refine List.sum_pos _ ?_ (by simpa using hne)
        intro x hx
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hx
        have hβ' := hroots β hβ
        rw [hΔX₀] at hβ'
        exact hβ'.2
      have he' := congrArg evalIm he
      rw [map_add] at he'
      linarith
    have hdisj : Disjoint (W η) M := hindep.disjoint_biSup hnot
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp
      (htop.symm ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ V)))
    have hzη : z ∈ W η := by simpa using (W η).sub_mem hx (hL hy)
    have hz₀ : z = 0 := (Submodule.disjoint_def.mp hdisj) z hzη hz
    simpa [hz₀] using hy

end Langlands.RealReductive.RealReductiveGroup
