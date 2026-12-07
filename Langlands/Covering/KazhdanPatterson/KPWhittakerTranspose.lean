import Langlands.Covering.KazhdanPatterson.KPWhittakerOpenCellFunctional
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageStatement
import Langlands.Representation.Jacquet.LocalizationExactnessProof
import Langlands.Representation.Whittaker.FunctionalExactness

/-! # Whittaker functionals on the image of an intertwiner

Whittaker functionals pull back along intertwiners. For a union of compact subgroups, a locally
constant character and a smooth target, every Whittaker functional on a subrepresentation extends,
so the Whittaker functionals on the image of an intertwiner `I` have the dimension of the image of
precomposition with `I`. For principal series of the Kazhdan–Patterson cover with
finite-dimensional inducing spaces, Jacquet functionals identify the Whittaker functionals with the
dual of the inducing space, and precomposition with `I` becomes the transpose
`kpWhittakerTranspose`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open Geometric Induction Jacquet.Localization MeasureTheory MeasureTheory.Measure
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction

section Generic

universe uG uV uW

variable {G : Type uG} [Group G] (U : Subgroup G) (θ : U →* ℂˣ)
variable {V : Type uV} {W : Type uW} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {ρ : Representation ℂ G V} {σ : Representation ℂ G W}

/-- Precomposition reverses composition of intertwiners. -/
theorem functionalsComap_comp {X : Type*} [AddCommGroup X] [Module ℂ X]
    {τ : Representation ℂ G X} (g : σ.IntertwiningMap τ) (f : ρ.IntertwiningMap σ) :
    Whittaker.functionalsComap (N := U) (θ := θ) (g.comp f) =
      Whittaker.functionalsComap (N := U) (θ := θ) f ∘ₗ
        Whittaker.functionalsComap (N := U) (θ := θ) g := rfl

/-- Composing with a surjection on the right and an equivalence on the left preserves the rank of
the range. -/
theorem rank_range_symm_comp_comp {M₁ M₂ : Type*} {M₃ M₄ : Type uW} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup M₃] [Module ℂ M₃] [AddCommGroup M₄]
    [Module ℂ M₄] (e : M₄ ≃ₗ[ℂ] M₃) (f : M₂ →ₗ[ℂ] M₃) (g : M₁ →ₗ[ℂ] M₂)
    (hg : Function.Surjective g) :
    Module.rank ℂ (LinearMap.range (e.symm.toLinearMap ∘ₗ (f ∘ₗ g))) =
      Module.rank ℂ (LinearMap.range f) := by
  rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hg),
    LinearEquiv.rank_map_eq]

end Generic

section Image

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] (U : Subgroup G) (θ : U →* ℂˣ)
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
variable {A : SmoothRep.{0, uG, uV} ℂ G}

/-- An intertwiner into a smooth representation, corestricted to its image. -/
def intertwinerCorestrict (I : ρ.IntertwiningMap A.representation) :
    ρ.IntertwiningMap (A.subrepresentation I.range).representation where
  toLinearMap := LinearMap.codRestrict I.range.toSubmodule I.toLinearMap (fun v => ⟨v, rfl⟩)
  isIntertwining' g := by
    ext v
    apply Subtype.ext
    exact Representation.IntertwiningMap.isIntertwining ρ A.representation I g v

theorem intertwinerCorestrict_surjective (I : ρ.IntertwiningMap A.representation) :
    Function.Surjective (intertwinerCorestrict I) := by
  rintro ⟨w, v, rfl⟩
  exact ⟨v, rfl⟩

theorem subtype_comp_intertwinerCorestrict (I : ρ.IntertwiningMap A.representation) :
    (SmoothRep.hom (A.subtype I.range)).comp (intertwinerCorestrict I) = I := rfl

/-- The Whittaker functionals on the image of an intertwiner `I` into a smooth representation
have the dimension of the image of precomposition with `I`. -/
theorem rank_whittaker_intertwinerImage [IsTopologicalGroup G]
    (hU : IsLimitOfCompactSubgroups U) (hθ : IsLocallyConstant (fun u : U => (θ u : ℂ)))
    (I : ρ.IntertwiningMap A.representation) :
    Module.rank ℂ (Whittaker.functionals U θ (A.subrepresentation I.range).representation) =
      Module.rank ℂ (LinearMap.range (Whittaker.functionalsComap (N := U) (θ := θ) I)) := by
  have hrange : LinearMap.range (Whittaker.functionalsComap (N := U) (θ := θ) I) =
      LinearMap.range (Whittaker.functionalsComap (N := U) (θ := θ) (intertwinerCorestrict I)) := by
    conv_lhs => rw [← subtype_comp_intertwinerCorestrict I]
    rw [functionalsComap_comp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr (Whittaker.functionalsComap_surjective_of_smooth U hU θ hθ _
        (SmoothRep.subtype_injective A I.range) A.isSmooth), Submodule.map_top]
  rw [hrange, rank_range_of_injective _
    (Whittaker.functionalsComap_injective U θ _ (intertwinerCorestrict_surjective I))]

end Image

section KP

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

/-- The lifted upper unipotent group is a union of compact subgroups. -/
theorem isLimitOfCompactSubgroups_kpWhittakerSubgroup :
    letI : TopologicalSpace σ.Extension := D.topology
    IsLimitOfCompactSubgroups (kpWhittakerSubgroup σ D hn) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro C hC
  obtain ⟨K, hK, hCK⟩ := kpWhittakerSubgroup_compactContainment σ D hn C hC
  exact ⟨K.toSubgroup, hK, hCK⟩

/-- The Whittaker character of the lifted upper unipotent group is locally constant. -/
theorem kpWhittakerCharacter_isLocallyConstant (ψ : UnitaryAdditiveCharacter F) :
    letI : TopologicalSpace σ.Extension := D.topology
    IsLocallyConstant (fun u : kpWhittakerSubgroup σ D hn => (kpWhittakerCharacter σ D hn ψ u : ℂ)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  exact isLocallyConstant_of_isOpen_ker _ (isOpen_ker_kpWhittakerCharacter σ D hn ψ)

/-- The Jacquet functional of a linear form on the inducing space, as a linear map into the
Whittaker functionals on the principal series. -/
def kpWhittakerJacquetMap (P : KPPrincipalSeriesCharacter σ D ε)
    (ψ : UnitaryAdditiveCharacter F) :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsFiniteMeasureOnCompacts μ]
      [IsMulRightInvariant μ],
      Module.Dual ℂ P.torusRepresentation.obj.obj →ₗ[ℂ]
        kpWhittakerFunctionals σ D hn ψ (Induction.smoothInduced (kpBorel σ)
          (kpBorelInducing σ D hn ε P.torusRepresentation)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _
  exact
    { toFun := fun ℓ => ⟨openOrbitJacquetFunctional
          (kpOpenCellLocalization σ D hn ε ψ P.torusRepresentation) μ ℓ,
        openOrbitJacquetFunctional_mem_kpWhittakerFunctionals σ D hn ε ψ _ μ ℓ⟩
      map_add' := fun ℓ ℓ' => Subtype.ext (LinearMap.ext fun f =>
        openOrbitJacquetFunctional_add _ μ ℓ ℓ' f)
      map_smul' := fun c ℓ => Subtype.ext (LinearMap.ext fun f =>
        openOrbitJacquetFunctional_smul _ μ c ℓ f) }

theorem kpWhittakerJacquetMap_apply (P : KPPrincipalSeriesCharacter σ D ε)
    (ψ : UnitaryAdditiveCharacter F) :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsFiniteMeasureOnCompacts μ]
      [IsMulRightInvariant μ] (ℓ : Module.Dual ℂ P.torusRepresentation.obj.obj),
      (kpWhittakerJacquetMap hn P ψ μ ℓ : Module.Dual ℂ
          (SmoothFunctions (kpBorel σ) (kpBorelInducing σ D hn ε P.torusRepresentation))) =
        openOrbitJacquetFunctional (kpOpenCellLocalization σ D hn ε ψ P.torusRepresentation) μ ℓ := by
  intros
  rfl

/-- Distinct linear forms on the inducing space have distinct Jacquet functionals. -/
theorem kpWhittakerJacquetMap_injective (P : KPPrincipalSeriesCharacter σ D ε)
    (ψ : UnitaryAdditiveCharacter F) :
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
      Function.Injective (kpWhittakerJacquetMap hn P ψ μ) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _ ℓ ℓ' h
  let U := kpWhittakerSubgroup σ D hn
  let θ := kpWhittakerSmoothCharacter σ D hn ψ
  let e := kpOpenCellLocalization σ D hn ε ψ P.torusRepresentation
  obtain ⟨K, hK, hKθ⟩ := kpWhittakerSubgroup_compactOpenBasis σ D hn
    (θ.toMonoidHom.ker : Set U) θ.isOpen_ker (one_mem _)
  exact openOrbitJacquetFunctional_injective e μ K hK (fun k hk => hKθ hk)
    (K.isOpen.measure_ne_zero μ ⟨1, K.one_mem⟩) (congrArg Subtype.val h)

set_option maxHeartbeats 1000000 in
/-- For a finite-dimensional inducing space, every Whittaker functional on the principal series
is a Jacquet functional. -/
theorem kpWhittakerJacquetMap_surjective (P : KPPrincipalSeriesCharacter σ D ε)
    (ψ : UnitaryAdditiveCharacter F) [FiniteDimensional ℂ P.torusRepresentation.obj.obj] :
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
      Function.Surjective (kpWhittakerJacquetMap hn P ψ μ) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _ Λ
  have hΛ : Λ.1 ∈ kpWhittakerFunctionals σ D hn ψ (Induction.smoothInduced (kpBorel σ)
      (kpBorelInducing σ D hn ε P.torusRepresentation)) := Λ.2
  -- `obtain` on this existential exhausts the heartbeat budget, so the witness is chosen.
  have hex :=
    exists_openOrbitJacquetFunctional_eq σ D hn ε ψ P.torusRepresentation μ Λ.1 hΛ
  have hℓ : openOrbitJacquetFunctional (kpOpenCellLocalization σ D hn ε ψ P.torusRepresentation)
      μ hex.choose = Λ.1 := hex.choose_spec
  exact ⟨hex.choose, Subtype.ext hℓ⟩

/-- For a finite-dimensional inducing space, Jacquet functionals identify its dual with the
Whittaker functionals on the principal series. -/
def kpWhittakerJacquetEquiv (P : KPPrincipalSeriesCharacter σ D ε)
    (ψ : UnitaryAdditiveCharacter F) [FiniteDimensional ℂ P.torusRepresentation.obj.obj] :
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
      Module.Dual ℂ P.torusRepresentation.obj.obj ≃ₗ[ℂ]
        kpWhittakerFunctionals σ D hn ψ (Induction.smoothInduced (kpBorel σ)
          (kpBorelInducing σ D hn ε P.torusRepresentation)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _
  exact LinearEquiv.ofBijective (kpWhittakerJacquetMap hn P ψ μ)
    ⟨kpWhittakerJacquetMap_injective hn P ψ μ, kpWhittakerJacquetMap_surjective hn P ψ μ⟩

/-- The transpose of an intertwiner `I` between principal series on linear forms of the inducing
spaces: the linear form `I^♯ ℓ` whose Jacquet functional is the Jacquet functional of `ℓ`
composed with `I`. -/
def kpWhittakerTranspose {P Q : KPPrincipalSeriesCharacter σ D ε}
    (ψ : UnitaryAdditiveCharacter F) [FiniteDimensional ℂ P.torusRepresentation.obj.obj]
    (I : KPPrincipalSeriesIntertwiner hn P Q) :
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
      Module.Dual ℂ Q.torusRepresentation.obj.obj →ₗ[ℂ]
        Module.Dual ℂ P.torusRepresentation.obj.obj := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _
  exact (kpWhittakerJacquetEquiv hn P ψ μ).symm.toLinearMap ∘ₗ
    Whittaker.functionalsComap (N := kpWhittakerSubgroup σ D hn)
      (θ := kpWhittakerCharacter σ D hn ψ) I ∘ₗ
    kpWhittakerJacquetMap hn Q ψ μ

/-- The defining property of the transpose: `Λ^P_{I^♯ ℓ} = Λ^Q_ℓ ∘ I`. -/
theorem openOrbitJacquetFunctional_kpWhittakerTranspose {P Q : KPPrincipalSeriesCharacter σ D ε}
    (ψ : UnitaryAdditiveCharacter F) [FiniteDimensional ℂ P.torusRepresentation.obj.obj]
    (I : KPPrincipalSeriesIntertwiner hn P Q) :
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
      ∀ ℓ : Module.Dual ℂ Q.torusRepresentation.obj.obj,
        openOrbitJacquetFunctional (kpOpenCellLocalization σ D hn ε ψ P.torusRepresentation) μ
            (kpWhittakerTranspose hn ψ I μ ℓ) =
          (openOrbitJacquetFunctional (kpOpenCellLocalization σ D hn ε ψ Q.torusRepresentation)
            μ ℓ).comp I.toLinearMap := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _ ℓ
  have h := congrArg Subtype.val ((kpWhittakerJacquetEquiv hn P ψ μ).apply_symm_apply
    (Whittaker.functionalsComap (N := kpWhittakerSubgroup σ D hn)
      (θ := kpWhittakerCharacter σ D hn ψ) I
      (kpWhittakerJacquetMap hn Q ψ μ ℓ)))
  exact h

/-- The transpose is the unique linear map with the defining property. -/
theorem kpWhittakerTranspose_eq_of_forall {P Q : KPPrincipalSeriesCharacter σ D ε}
    (ψ : UnitaryAdditiveCharacter F) [FiniteDimensional ℂ P.torusRepresentation.obj.obj]
    (I : KPPrincipalSeriesIntertwiner hn P Q) :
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
      ∀ (ℓ : Module.Dual ℂ Q.torusRepresentation.obj.obj)
        (m : Module.Dual ℂ P.torusRepresentation.obj.obj),
        openOrbitJacquetFunctional (kpOpenCellLocalization σ D hn ε ψ P.torusRepresentation) μ m =
          (openOrbitJacquetFunctional (kpOpenCellLocalization σ D hn ε ψ Q.torusRepresentation)
            μ ℓ).comp I.toLinearMap →
        kpWhittakerTranspose hn ψ I μ ℓ = m := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _ ℓ m hm
  apply kpWhittakerJacquetMap_injective hn P ψ μ
  apply Subtype.ext
  have h₁ := openOrbitJacquetFunctional_kpWhittakerTranspose hn ψ I μ ℓ
  exact h₁.trans hm.symm

/-- The Whittaker functionals on the image of an intertwiner between principal series with
finite-dimensional inducing spaces form a space of the dimension of the range of the transpose. -/
theorem rank_kpWhittakerFunctionals_intertwinerImage {P Q : KPPrincipalSeriesCharacter σ D ε}
    (ψ : UnitaryAdditiveCharacter F) [FiniteDimensional ℂ P.torusRepresentation.obj.obj]
    [FiniteDimensional ℂ Q.torusRepresentation.obj.obj] (I : KPPrincipalSeriesIntertwiner hn P Q) :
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
      Module.rank ℂ (kpWhittakerFunctionals σ D hn ψ
          (kpPrincipalSeriesIntertwinerImage hn I).obj.representation) =
        Module.rank ℂ (LinearMap.range (kpWhittakerTranspose hn ψ I μ)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _
  let U := kpWhittakerSubgroup σ D hn
  let θ := kpWhittakerCharacter σ D hn ψ
  have h₁ := rank_whittaker_intertwinerImage U θ (isLimitOfCompactSubgroups_kpWhittakerSubgroup hn)
    (kpWhittakerCharacter_isLocallyConstant hn ψ) (A := (Q.principalSeries hn).obj) I
  have h₂ : kpWhittakerTranspose hn ψ I μ = (kpWhittakerJacquetEquiv hn P ψ μ).symm.toLinearMap ∘ₗ
      (Whittaker.functionalsComap (N := U) (θ := θ) I ∘ₗ kpWhittakerJacquetMap hn Q ψ μ) := rfl
  have hsurj := kpWhittakerJacquetMap_surjective hn Q ψ μ
  rw [h₂]
  exact h₁.trans (rank_range_symm_comp_comp (kpWhittakerJacquetEquiv hn P ψ μ)
    (Whittaker.functionalsComap (N := U) (θ := θ) I) (kpWhittakerJacquetMap hn Q ψ μ) hsurj).symm

/-- The transpose of a composition is the composition of the transposes in reverse order. -/
theorem kpWhittakerTranspose_comp {P Q R : KPPrincipalSeriesCharacter σ D ε}
    (ψ : UnitaryAdditiveCharacter F) [FiniteDimensional ℂ P.torusRepresentation.obj.obj]
    [FiniteDimensional ℂ Q.torusRepresentation.obj.obj] (I₁ : KPPrincipalSeriesIntertwiner hn P Q)
    (I₂ : KPPrincipalSeriesIntertwiner hn Q R) :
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
      kpWhittakerTranspose hn ψ (I₂.comp I₁) μ =
        kpWhittakerTranspose hn ψ I₁ μ ∘ₗ kpWhittakerTranspose hn ψ I₂ μ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _
  refine LinearMap.ext fun ℓ => ?_
  apply kpWhittakerTranspose_eq_of_forall hn ψ (I₂.comp I₁) μ ℓ
  have h₁ := openOrbitJacquetFunctional_kpWhittakerTranspose hn ψ I₁ μ
    (kpWhittakerTranspose hn ψ I₂ μ ℓ)
  have h₂ := openOrbitJacquetFunctional_kpWhittakerTranspose hn ψ I₂ μ ℓ
  exact h₁.trans (congrArg (fun m => m.comp I₁.toLinearMap) h₂)

end KP

end Langlands.KazhdanPatterson
