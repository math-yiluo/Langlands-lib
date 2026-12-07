import Langlands.Covering.KazhdanPatterson.KPWhittakerJacquetFunctional
import Langlands.Covering.KazhdanPatterson.KPWhittakerRankOneCell

/-! # Jacquet functionals of a genuine principal series on the open cell -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open Geometric Induction Jacquet.Localization MeasureTheory MeasureTheory.Measure

attribute [local instance] trivialCoefficientAction

universe u

/-- For the singleton shape, the inverse of the block reversal permutation is the reversal of
`Fin n`. -/
theorem singletons_reversePermutation_symm (n : ℕ) :
    (BlockShape.singletons n).reversePermutation.symm = Fin.revPerm := by
  ext x
  have h := (BlockShape.singletons n).reversePermutation_symm_index x.rev (0 : Fin 1)
  have h1 : (BlockShape.singletons n).index x.rev.rev (0 : Fin 1) = x :=
    (BlockShape.singletons_index x.rev.rev 0).trans (Fin.rev_rev x)
  have h2 : (BlockShape.singletons n).reverse.index x.rev (0 : Fin 1) = x.rev :=
    BlockShape.singletons_index (n := n) x.rev 0
  rw [h1, h2] at h
  exact congrArg Fin.val h

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The section lift of the longest permutation, representing the open Bruhat cell. -/
def kpOpenCellRepresentative : σ.Extension :=
  sectionMap σ (permutation (r + 1) F (BlockShape.singletons (r + 1)).reversePermutation.symm)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem projection_kpOpenCellRepresentative :
    projection σ (kpOpenCellRepresentative σ) = permutation (r + 1) F Fin.revPerm := by
  rw [kpOpenCellRepresentative, NormalizedTwoCocycle.Extension.projection_sectionMap,
    singletons_reversePermutation_symm]

instance kpOpenCellStabilizer_subsingleton :
    Subsingleton (orbitStabilizer (kpBorel σ) (kpWhittakerSubgroup σ D hn)
      (kpOpenCellRepresentative σ)) :=
  ⟨fun a b => (kpOpenStabilizer_eq_one σ D hn a).trans (kpOpenStabilizer_eq_one σ D hn b).symm⟩

/-- The localization of the Whittaker coinvariants of the principal series induced from `τ`
onto the open cell, with lifts of compactly supported functions on the cell. -/
def kpOpenCellLocalization (ψ : UnitaryAdditiveCharacter F)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (BlockShape.singletons (r + 1))) :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    SmoothInducedOrbitLocalization (kpBorel σ) (kpWhittakerSubgroup σ D hn)
      (kpOpenCellRepresentative σ) (kpBorelInducing σ D hn ε τ)
      (kpWhittakerSmoothCharacter σ D hn ψ).toMonoidHom := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : LocallyCompactSpace (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space σ.Extension := D.t2Space
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : SigmaCompactSpace σ.Extension := sigmaCompactSpace_extension σ D hn
  let : CompactSpace (Induction.LeftQuotient (kpBorel σ)) := kpCompactSpace_leftQuotient σ D hn
  let B := BlockShape.singletons (r + 1)
  let T := kpParabolicTriple σ D hn B
  let h₀ := kpOrbitOrdering σ D hn
  let h₁ := Classical.choose_spec h₀
  let s := Classical.choose h₁
  let h₂ := Classical.choose_spec h₁
  let e := Classical.choose h₂
  have he : ∀ i, s.representative i = sectionMap σ (permutation (r + 1) F (e i).val) :=
    Classical.choose_spec h₂
  let vopen : MinimalRepresentatives B B :=
    ⟨B.reversePermutation.symm, Whittaker.reversePermutation_isMinimalRepresentative B⟩
  let j := e.symm vopen
  have hrep : s.representative j = kpOpenCellRepresentative σ := by
    rw [he j]
    change sectionMap σ (permutation (r + 1) F (e (e.symm vopen)).val) = _
    rw [e.apply_symm_apply]
    rfl
  refine hrep ▸ smoothInducedSurvivingOrbitEquiv (kpBorel σ) (kpWhittakerSubgroup σ D hn)
    T.closed_P T.closed_U (kpWhittakerSubgroup_compactOpenBasis σ D hn)
    (kpWhittakerSubgroup_compactOpenCover σ D hn)
    (kpWhittakerSubgroup_isLimitOfCompactSubgroups σ D hn) (kpWhittakerSmoothCharacter σ D hn ψ)
    (kpBorelInducing σ D hn ε τ) (isSmooth_kpBorelInducing σ D hn ε τ) s j ?_
  intro i hi
  rw [he i]
  refine kpNonOpenCell σ D hn ε ψ τ (e i) ?_
  intro hv
  apply hi
  apply e.injective
  change e i = e (e.symm vopen)
  rw [e.apply_symm_apply]
  exact Subtype.ext hv

/-- The Jacquet functional of a linear form on the inducing space is a Whittaker functional
on the principal series. -/
theorem openOrbitJacquetFunctional_mem_kpWhittakerFunctionals (ψ : UnitaryAdditiveCharacter F)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (BlockShape.singletons (r + 1))) :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsFiniteMeasureOnCompacts μ]
      [IsMulRightInvariant μ] (ℓ : τ.obj.obj →ₗ[ℂ] ℂ),
      openOrbitJacquetFunctional (kpOpenCellLocalization σ D hn ε ψ τ) μ ℓ ∈
        kpWhittakerFunctionals σ D hn ψ
          (Induction.smoothInduced (kpBorel σ) (kpBorelInducing σ D hn ε τ)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ ℓ
  rw [mem_kpWhittakerFunctionals]
  intro x f
  exact openOrbitJacquetFunctional_translate (kpOpenCellLocalization σ D hn ε ψ τ) μ ℓ x f

set_option maxHeartbeats 1000000 in
/-- For a finite-dimensional inducing representation, every Whittaker functional on the
principal series is the Jacquet functional of a linear form on the inducing space. -/
theorem exists_openOrbitJacquetFunctional_eq (ψ : UnitaryAdditiveCharacter F)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (BlockShape.singletons (r + 1)))
    [FiniteDimensional ℂ τ.obj.obj] :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsFiniteMeasureOnCompacts μ]
      [IsMulRightInvariant μ] [μ.IsOpenPosMeasure],
      ∀ Λ ∈ kpWhittakerFunctionals σ D hn ψ
          (Induction.smoothInduced (kpBorel σ) (kpBorelInducing σ D hn ε τ)),
        ∃ ℓ : τ.obj.obj →ₗ[ℂ] ℂ,
          openOrbitJacquetFunctional (kpOpenCellLocalization σ D hn ε ψ τ) μ ℓ = Λ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _ Λ hΛ
  let U := kpWhittakerSubgroup σ D hn
  let θ := kpWhittakerSmoothCharacter σ D hn ψ
  let ρ := kpBorelInducing σ D hn ε τ
  let e := kpOpenCellLocalization σ D hn ε ψ τ
  let W := kpWhittakerFunctionals σ D hn ψ (Induction.smoothInduced (kpBorel σ) ρ)
  let A : Module.Dual ℂ τ.obj.obj →ₗ[ℂ] W :=
    { toFun := fun ℓ => ⟨openOrbitJacquetFunctional e μ ℓ,
        openOrbitJacquetFunctional_mem_kpWhittakerFunctionals σ D hn ε ψ τ μ ℓ⟩
      map_add' := fun ℓ ℓ' => Subtype.ext (LinearMap.ext fun f =>
        openOrbitJacquetFunctional_add e μ ℓ ℓ' f)
      map_smul' := fun c ℓ => Subtype.ext (LinearMap.ext fun f =>
        openOrbitJacquetFunctional_smul e μ c ℓ f) }
  obtain ⟨K, hK, hKθ⟩ := kpWhittakerSubgroup_compactOpenBasis σ D hn
    (θ.toMonoidHom.ker : Set U) θ.isOpen_ker (one_mem _)
  have hinj : Function.Injective A := by
    intro ℓ ℓ' h
    exact openOrbitJacquetFunctional_injective e μ K hK (fun k hk => hKθ hk)
      (K.isOpen.measure_ne_zero μ ⟨1, K.one_mem⟩) (congrArg Subtype.val h)
  obtain ⟨Φ⟩ := kpWhittakerCoinvariants σ D hn ε ψ τ
  let C := Coinvariants (Induction.smoothInduced (kpBorel σ) ρ) U (kpWhittakerCharacter σ D hn ψ)
  have : FiniteDimensional ℂ C := LinearEquiv.finiteDimensional Φ.symm
  let Ψ : W ≃ₗ[ℂ] Module.Dual ℂ C :=
    Whittaker.functionalsLocalizationDualEquiv U (kpWhittakerCharacter σ D hn ψ)
      (Induction.smoothInduced (kpBorel σ) ρ)
  have : FiniteDimensional ℂ W := LinearEquiv.finiteDimensional Ψ.symm
  have h₁ : Module.finrank ℂ (Module.Dual ℂ τ.obj.obj) = Module.finrank ℂ τ.obj.obj :=
    Subspace.dual_finrank_eq
  have h₂ : Module.finrank ℂ (Module.Dual ℂ C) = Module.finrank ℂ C :=
    Subspace.dual_finrank_eq
  have h₃ : Module.finrank ℂ C = Module.finrank ℂ τ.obj.obj := Φ.finrank_eq
  have h₄ : Module.finrank ℂ W = Module.finrank ℂ (Module.Dual ℂ C) := Ψ.finrank_eq
  have hrank : Module.finrank ℂ (Module.Dual ℂ τ.obj.obj) = Module.finrank ℂ W :=
    h₁.trans (h₃.symm.trans (h₂.symm.trans h₄.symm))
  obtain ⟨ℓ, hℓ⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj
    ⟨Λ, hΛ⟩
  exact ⟨ℓ, congrArg Subtype.val hℓ⟩

end Langlands.KazhdanPatterson
