import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Analysis.CompactAverageRange

/-!
# Density of the Harish-Chandra space

For every Fréchet representation `π` of a linear real reductive group `G`, the smooth `K`-finite
vectors `harishChandraSpace R π` are dense in the representation space
(`topologicalClosure_harishChandraSpace`); no admissibility is assumed.

The proof combines two approximations. Every vector `y` is a limit of Gårding vectors
`π(F) y = ∫ F(g) π(g) y dg` (`mem_closure_gardingVector`), and every vector `w` is a limit of
averages `∫_K c(k) π(k) w dk` over left-finite continuous functions `c` on `K`
(`mem_closure_compactAverage_isLeftFinite`). An average with left-finite `c` of a Gårding vector is
`K`-finite (`isOrbitFinite_compactAverage`), and the span of all such vectors is stable under Lie
derivatives (`tendsto_compactAverage_gardingVector`: differentiating along `X` replaces the test
function `F` by its left derivatives and the weight `c` by its products with the coordinates
`adjointCoord` of the adjoint action, which are left-finite), hence consists of smooth vectors
(`le_smoothVectorsFrechet`). This is the density statement in the paragraph
preceding Knapp 1986, Theorem 8.9 (printed p. 212), proved here without admissibility.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Topology Filter
open Langlands.Analysis

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

attribute [local instance] FrechetRepresentation.isScalarTower_real

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Density of the Harish-Chandra space.** The smooth `K`-finite vectors of a Fréchet
representation are dense. -/
theorem topologicalClosure_harishChandraSpace (R : RealReductiveGroup 𝔸 G)
    (π : FrechetRepresentation.{v, w} G) :
    (harishChandraSpace R π).topologicalClosure = ⊤ := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace R.maximalCompact := RealReductiveGroup.maximalCompactMeasurableSpace R
  have : BorelSpace R.maximalCompact := ⟨rfl⟩
  have : T2Space G := R.isEmbedding.t2Space
  have : LocallyCompactSpace 𝔸ˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  have : LocallyCompactSpace G := R.isClosedEmbedding.locallyCompactSpace
  set μ : Measure G := Measure.haar
  set ν : Measure R.maximalCompact := R.maximalCompactHaar
  set j : G →* 𝔸 := (Units.coeHom 𝔸).comp R.toUnits with hjdef
  set ι : R.maximalCompact →* G := R.maximalCompact.subtype
  set σ : R.maximalCompact →* (π.Space →L[ℂ] π.Space) := π.action.comp ι with hσdef
  have hπ : Continuous fun p : G × π.Space => π.action p.1 p.2 := π.continuous_action
  have hι : Continuous ι := continuous_subtype_val
  have hσ : Continuous fun p : R.maximalCompact × π.Space => σ p.1 p.2 :=
    hπ.comp ((hι.comp continuous_fst).prodMk continuous_snd)
  have hji : IsInducing j :=
    Units.isOpenEmbedding_val.isInducing.comp R.isEmbedding.isInducing
  have hj : Continuous j := hji.continuous
  have hjp : ∀ C : Set 𝔸, IsCompact C → C ⊆ {a | IsUnit a} → IsCompact (j ⁻¹' C) := by
    intro C hC hCu
    have hC' : IsCompact ((Units.val : 𝔸ˣ → 𝔸) ⁻¹' C) := by
      rw [Units.isOpenEmbedding_val.isInducing.isCompact_preimage_iff]
      · exact hC
      · intro a ha
        obtain ⟨u, rfl⟩ := hCu ha
        exact ⟨u, rfl⟩
    exact R.isClosedEmbedding.isCompact_preimage hC'
  have hadj : ∀ (Z : 𝔸) (i : Fin (Module.finrank ℝ 𝔸)),
      IsLeftFinite (adjointCoord j ι (hj.comp hι) Z i) := by
    set b := Module.finBasis ℝ 𝔸
    intro Z i
    have hlin : ∀ A : 𝔸, adjointCoord j ι (hj.comp hι) A i ∈
        Submodule.span ℂ (Set.range fun m => adjointCoord j ι (hj.comp hι) (b m) i) := by
      intro A
      have h : adjointCoord j ι (hj.comp hι) A i =
          ∑ m, (b.repr A m : ℂ) • adjointCoord j ι (hj.comp hι) (b m) i := by
        ext k
        simp only [adjointCoord, ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
          ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
        conv_lhs => rw [← b.sum_repr A]
        simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum,
          map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [h]
      exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    have hfin : FiniteDimensional ℂ
        (Submodule.span ℂ (Set.range fun m => adjointCoord j ι (hj.comp hι) (b m) i)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    unfold IsLeftFinite
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ
      (Set.range fun m => adjointCoord j ι (hj.comp hι) (b m) i)) (Submodule.span_le.2 ?_)
    rintro _ ⟨h, rfl⟩
    have h' : (adjointCoord j ι (hj.comp hι) Z i).comp
        ⟨fun k => h⁻¹ * k, continuous_const.mul continuous_id⟩ =
        adjointCoord j ι (hj.comp hι) (j (ι h) * Z * j (ι h⁻¹)) i := by
      ext k
      simp [adjointCoord, mul_inv_rev, map_mul, mul_assoc]
    show (adjointCoord j ι (hj.comp hι) Z i).comp
      ⟨fun k => h⁻¹ * k, continuous_const.mul continuous_id⟩ ∈ _
    rw [h']
    exact hlin _
  set s : Set π.Space := {y | ∃ (F : 𝔸 → ℂ) (w : π.Space) (c : C(R.maximalCompact, ℂ)),
    IsGardingTest F ∧ IsLeftFinite c ∧
      y = compactAverage ν σ c (gardingVector μ π.action j F w)} with hsdef
  set P : Submodule ℂ π.Space := Submodule.span ℂ s
  have hgen : ∀ v ∈ s, ∀ X : R.lieAlgebra, ∃ w ∈ P, HasLieDerivativeFrechet R π X v w := by
    rintro _ ⟨F, w, c, hF, hc, rfl⟩ X
    have he : ∀ t : ℝ, j (R.exp (t • X)) = NormedSpace.exp (t • (X : 𝔸)) := by
      intro t
      rw [hjdef, MonoidHom.comp_apply, Units.coeHom_apply, R.coe_toUnits_exp]
      rfl
    refine ⟨_, ?_, tendsto_compactAverage_gardingVector (μ := μ) (ν := ν) ι hπ hj hjp hι hF
      (e := fun t => R.exp (t • X)) he c w⟩
    refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
    exact ⟨_, w, _, hF.leftDeriv _, hc.mul (hadj _ _), rfl⟩
  have hPsm : P ≤ smoothVectorsFrechet R π :=
    le_smoothVectorsFrechet P (fun v hv X => exists_hasLieDerivativeFrechet_of_mem_span hgen hv X)
  have hPK : P ≤ Langlands.Archimedean.kFiniteVectors π.linearRepresentation
      R.maximalCompact := by
    rw [Submodule.span_le]
    rintro _ ⟨F, w, c, hF, hc, rfl⟩
    have h := isOrbitFinite_compactAverage (μ := ν) hσ hc (gardingVector μ π.action j F w)
    generalize compactAverage ν σ c (gardingVector μ π.action j F w) = z at h ⊢
    exact h
  have hPle : P ≤ harishChandraSpace R π := le_inf hPK hPsm
  have hg : ∀ (F : 𝔸 → ℂ) (w : π.Space), IsGardingTest F →
      gardingVector μ π.action j F w ∈ closure (P : Set π.Space) := by
    intro F w hF
    refine closure_mono ?_ (mem_closure_compactAverage_isLeftFinite (μ := ν) hσ
      (exists_isLeftFinite_ne_maximalCompact R) _)
    rintro _ ⟨c, hc, rfl⟩
    exact Submodule.subset_span ⟨F, w, c, hF, hc, rfl⟩
  rw [eq_top_iff]
  intro y _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  refine closure_mono hPle (closure_minimal ?_ isClosed_closure
    (mem_closure_gardingVector (μ := μ) hπ hji hjp y))
  rintro _ ⟨F, hF, rfl⟩
  exact hg F y hF

/-- The smooth `K`-finite vectors of a Fréchet representation form a dense set. -/
theorem dense_harishChandraSpace (R : RealReductiveGroup 𝔸 G)
    (π : FrechetRepresentation.{v, w} G) :
    Dense (harishChandraSpace R π : Set π.Space) :=
  Submodule.dense_iff_topologicalClosure_eq_top.2 (topologicalClosure_harishChandraSpace R π)

end Langlands.RealReductive
