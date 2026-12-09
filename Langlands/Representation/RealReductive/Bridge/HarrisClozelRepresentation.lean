import Langlands.Representation.RealReductive.Bridge.HarrisClozelZeroGroup
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.SmoothVectorsLie
import Langlands.Representation.RealReductive.SplitComponent
import Langlands.Shimura.PEL.HarrisKottwitzNormOneRealRepresentation

/-!
# Harris matrix realizations as representations of `⁰G` for `U(n - 1, 1)`

See the paired Markdown.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace TensorProduct

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.KottwitzReal Langlands.Archimedean

universe h

/-- The real algebra `Unit → M_n(ℂ)`. -/
local notation "𝕄" n:max => Unit → Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

/-! ## Representations of `⁰G` and of the Harris norm-one group -/

section Transfer

/-- The action of the Harris norm-one group `HarrisUnitaryGroup n Unit ()` obtained from a
Hilbert representation `δ` of the group of `clozelNoncompactZero n`. -/
def harrisClozelAction (δ : HilbertRepresentation.{0, h} (clozelNoncompactUnitary n).zeroGroup) :
    HarrisUnitaryGroup n Unit () →* (δ.Space →L[ℂ] δ.Space) :=
  δ.action.comp (clozelNoncompactUnitaryZeroGroupEquiv n).toMonoidHom

theorem harrisClozelAction_apply
    (δ : HilbertRepresentation.{0, h} (clozelNoncompactUnitary n).zeroGroup)
    (g : HarrisUnitaryGroup n Unit ()) :
    harrisClozelAction δ g = δ.action (clozelNoncompactUnitaryZeroGroupEquiv n g) :=
  rfl

/-- The Hilbert representation of the group of `clozelNoncompactZero n` carried by a Harris
matrix realization. -/
def harrisClozelRepresentation (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) :
    HilbertRepresentation.{0, h} (clozelNoncompactUnitary n).zeroGroup where
  Space := T.Space
  action := T.action.comp (clozelNoncompactUnitaryZeroGroupEquiv n).symm.toMonoidHom
  continuous_action := T.continuous_action.comp
    ((clozelNoncompactUnitaryZeroGroupEquiv n).symm.continuous.prodMap continuous_id)

theorem harrisClozelAction_harrisClozelRepresentation
    (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) :
    harrisClozelAction (harrisClozelRepresentation T) = T.action :=
  rfl

/-- The representation of a Harris matrix realization is irreducible. -/
theorem harrisClozelRepresentation_isIrreducible
    (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) :
    (harrisClozelRepresentation T).IsIrreducible :=
  ⟨T.irreducible.1, fun W hW hinv => T.irreducible.2 W hW fun g w hw =>
    hinv (clozelNoncompactUnitaryZeroGroupEquiv n g) w hw⟩

/-- Irreducibility is unchanged by the transport to the Harris norm-one group. -/
theorem isTopologicallyIrreducible_harrisClozelAction
    {δ : HilbertRepresentation.{0, h} (clozelNoncompactUnitary n).zeroGroup}
    (hδ : δ.IsIrreducible) : IsTopologicallyIrreducible (harrisClozelAction δ) :=
  ⟨hδ.1, fun W hW hinv => hδ.2 W hW fun g w hw =>
    hinv ((clozelNoncompactUnitaryZeroGroupEquiv n).symm g) w hw⟩

/-- Two Harris matrix realizations are equivalent exactly when their representations are. -/
theorem harrisClozelRepresentation_isEquivalent_iff
    (T T' : HarrisMatrixRealRepresentation.{0, h} n Unit ()) :
    (harrisClozelRepresentation T).IsEquivalent (harrisClozelRepresentation T') ↔
      T.IsEquivalent T' := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, fun g x => he (clozelNoncompactUnitaryZeroGroupEquiv n g) x⟩
  · rintro ⟨e, he⟩
    exact ⟨e, fun g x => he _ x⟩

/-- The `K`-finite vectors of a representation of the group of `clozelNoncompactZero n`, for
its maximal compact subgroup, are the finite vectors of the compact action of the Harris
norm-one group. -/
theorem mem_kFiniteVectors_clozelNoncompactZero_iff
    (δ : HilbertRepresentation.{0, h} (clozelNoncompactUnitary n).zeroGroup) (v : δ.Space) :
    v ∈ kFiniteVectors (linearRepresentation δ.action) (clozelNoncompactZero n).maximalCompact ↔
      v ∈ (FiniteVectors.subrepresentation
        (harrisMatrixCompactAction n Unit () (harrisClozelAction δ))).toSubmodule :=
  (FiniteVectors.isFiniteVector_comp_iff _ (harrisClozelCompactEquiv n).toMonoidHom
    (harrisClozelCompactEquiv n).surjective v).symm

/-- Unitarity on `⁰G` of `clozelNoncompactZero n` is unitarity, since `⁰G` is the whole
group. -/
theorem isUnitary_of_isUnitaryOnZeroGroup
    {δ : HilbertRepresentation.{0, h} (clozelNoncompactUnitary n).zeroGroup}
    (hδ : IsUnitaryOnZeroGroup (clozelNoncompactZero n) δ) : δ.IsUnitary := fun g x y =>
  hδ ⟨g, (RealReductiveGroup.zeroReductive_zeroGroup_eq_top _ _
    (clozelNoncompactUnitary_zeroGroup n)) ▸ Subgroup.mem_top g⟩ x y

/-- The discrete-series predicate of `clozelNoncompactZero n`, for the image of a measure `μ`
on the Harris norm-one group, is the matrix discrete-series test. -/
theorem isDiscreteSeries_clozelNoncompactZero_iff
    (δ : HilbertRepresentation.{0, h} (clozelNoncompactUnitary n).zeroGroup)
    (μ : Measure (HarrisUnitaryGroup n Unit ())) :
    IsDiscreteSeries (clozelNoncompactZero n) δ (μ.map (harrisClozelZeroEquiv n)) ↔
      IsHarrisMatrixDiscreteSeries n Unit () (harrisClozelAction δ) μ := by
  have hmem : ∀ f : (clozelNoncompactZero n).zeroGroup → ℂ, Continuous f →
      (MemLp f 2 (μ.map (harrisClozelZeroEquiv n)) ↔ MemLp (f ∘ harrisClozelZeroEquiv n) 2 μ) :=
    fun f hf => memLp_map_measure_iff hf.aestronglyMeasurable
      (harrisClozelZeroEquiv n).continuous.measurable.aemeasurable
  constructor
  · rintro ⟨hU, hL⟩
    refine ⟨fun g x y => hU (harrisClozelZeroEquiv n g) x y, fun x y => ?_⟩
    have h := hL (x : δ.Space) ((mem_kFiniteVectors_clozelNoncompactZero_iff δ _).mpr x.2)
      (y : δ.Space) ((mem_kFiniteVectors_clozelNoncompactZero_iff δ _).mpr y.2)
    exact (hmem _ (continuous_coefficient (clozelNoncompactZero n) δ _ _)).mp h
  · rintro ⟨hU, hL⟩
    refine ⟨fun g x y => hU ((harrisClozelZeroEquiv n).symm g) x y, fun v hv w hw => ?_⟩
    rw [hmem _ (continuous_coefficient (clozelNoncompactZero n) δ v w)]
    exact hL ⟨v, (mem_kFiniteVectors_clozelNoncompactZero_iff δ v).mp hv⟩
      ⟨w, (mem_kFiniteVectors_clozelNoncompactZero_iff δ w).mp hw⟩

end Transfer

/-! ## The Harish-Chandra space and the derived action -/

section HarishChandra

variable (δ : HilbertRepresentation.{0, h} (clozelNoncompactUnitary n).zeroGroup)

/-- For an irreducible unitary representation `δ` of the group of `clozelNoncompactZero n`,
the Harish-Chandra space is the space of finite vectors of the compact action of the Harris
norm-one group. -/
theorem harishChandraSpace_clozelNoncompactZero (hirr : δ.IsIrreducible) (hunit : δ.IsUnitary) :
    harishChandraSpace (clozelNoncompactZero n) δ.toFrechet =
      (FiniteVectors.subrepresentation
        (harrisMatrixCompactAction n Unit () (harrisClozelAction δ))).toSubmodule := by
  have hadm : IsAdmissibleLC δ.toFrechet.action (clozelNoncompactZero n).maximalCompact :=
    (clozelNoncompactZero n).isAdmissible_of_isIrreducible_isUnitary δ hirr hunit
  rw [harishChandraSpace_eq_kFiniteVectors _ _ hadm]
  ext v
  exact mem_kFiniteVectors_clozelNoncompactZero_iff δ v

/-- The identification of the finite vectors with the Harish-Chandra space. -/
def harrisClozelFiniteEquiv (hirr : δ.IsIrreducible) (hunit : δ.IsUnitary) :
    (FiniteVectors.subrepresentation
        (harrisMatrixCompactAction n Unit () (harrisClozelAction δ))).toSubmodule ≃ₗ[ℂ]
      harishChandraSpace (clozelNoncompactZero n) δ.toFrechet :=
  LinearEquiv.ofEq _ _ (harishChandraSpace_clozelNoncompactZero δ hirr hunit).symm

@[simp] theorem coe_harrisClozelFiniteEquiv (hirr : δ.IsIrreducible) (hunit : δ.IsUnitary)
    (x : (FiniteVectors.subrepresentation
        (harrisMatrixCompactAction n Unit () (harrisClozelAction δ))).toSubmodule) :
    (harrisClozelFiniteEquiv δ hirr hunit x : δ.toFrechet.Space) = (x : δ.Space) :=
  rfl

@[simp] theorem coe_harrisClozelFiniteEquiv_symm (hirr : δ.IsIrreducible) (hunit : δ.IsUnitary)
    (x : harishChandraSpace (clozelNoncompactZero n) δ.toFrechet) :
    ((harrisClozelFiniteEquiv δ hirr hunit).symm x : δ.Space) = (x : δ.toFrechet.Space) :=
  rfl

/-- **Derivatives along exponential curves.** For a smooth vector `x`, the curve
`t ↦ δ(exp (t • X)) x`, read on the exponential curve of the Harris norm-one group, has
derivative `lieDerivativeFrechet X x` at `0`. -/
theorem hasDerivAt_harrisUnitaryExpCurve (X : (clozelNoncompactZero n).lieAlgebra)
    {x : δ.Space} (hx : x ∈ smoothVectorsFrechet (clozelNoncompactZero n) δ.toFrechet) :
    HasDerivAt (fun t => harrisClozelAction δ
        (harrisUnitaryExpCurve (HarrisUnitaryLieAlgebra.mk (X : 𝕄 n))
          (harrisUnitaryRealForm_of_mem X.2) t) x)
      (lieDerivativeFrechet (clozelNoncompactZero n) δ.toFrechet X x) 0 := by
  have hs : HasLieDerivativeFrechet (clozelNoncompactZero n) δ.toFrechet X x
      (lieDerivativeFrechet (clozelNoncompactZero n) δ.toFrechet X x) :=
    hasLieDerivativeFrechet_of_mem (R := clozelNoncompactZero n) (π := δ.toFrechet) hx X
  have hcurve : ∀ t : ℝ, clozelNoncompactUnitaryZeroGroupEquiv n
      (harrisUnitaryExpCurve (HarrisUnitaryLieAlgebra.mk (X : 𝕄 n))
        (harrisUnitaryRealForm_of_mem X.2) t) = (clozelNoncompactZero n).exp (t • X) :=
    fun t => Subtype.ext (exp_smul_eq_harrisUnitaryExpCurve X t).symm
  refine hasDerivAt_iff_tendsto_slope.mpr (hs.congr fun t => ?_)
  simp only [slope_def_module, sub_zero, harrisClozelAction_apply, hcurve, zero_smul,
    RealReductiveGroup.exp_zero, map_one]
  rfl

variable {δ}

/-- **The derived actions agree on `𝔤`.** Let `δ` be irreducible and unitary with
Harish-Chandra module `(ρ, dπ)`, and let `lie` be a Lie action on the finite vectors of the
Harris norm-one group differentiating the action along the exponential curves. Then
`dπ (1 ⊗ X)` is `lie X` for `X` in the real Lie algebra `𝔤`. -/
theorem harrisClozelLie_eq_tmul_one (hirr : δ.IsIrreducible) (hunit : δ.IsUnitary)
    {ρ : Representation ℂ (clozelNoncompactZero n).maximalCompact
      (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet)}
    {dπ : (clozelNoncompactZero n).complexLieAlgebra →ₗ⁅ℂ⁆
      Module.End ℂ (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet)}
    (hHC : IsHarishChandraModuleOf (clozelNoncompactZero n) δ.toFrechet ρ dπ)
    {lie : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ (FiniteVectors.subrepresentation
      (harrisMatrixCompactAction n Unit () (harrisClozelAction δ))).toSubmodule}
    (hdiff : ∀ (Y : HarrisUnitaryLieAlgebra n Unit) (hY : Y ∈ harrisUnitaryRealForm n Unit ())
      (x : (FiniteVectors.subrepresentation
        (harrisMatrixCompactAction n Unit () (harrisClozelAction δ))).toSubmodule),
      HasDerivAt (fun t : ℝ => harrisClozelAction δ (harrisUnitaryExpCurve Y hY t) (x : δ.Space))
        (lie Y x : δ.Space) 0)
    (X : (clozelNoncompactZero n).lieAlgebra)
    (x : (FiniteVectors.subrepresentation
      (harrisMatrixCompactAction n Unit () (harrisClozelAction δ))).toSubmodule) :
    (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) (harrisClozelFiniteEquiv δ hirr hunit x) : δ.toFrechet.Space) =
      (lie (HarrisUnitaryLieAlgebra.mk (X : 𝕄 n)) x : δ.Space) := by
  have h1 := hasDerivAt_harrisUnitaryExpCurve δ X (harrisClozelFiniteEquiv δ hirr hunit x).2.2
  have h2 := hdiff (HarrisUnitaryLieAlgebra.mk (X : 𝕄 n)) (harrisUnitaryRealForm_of_mem X.2) x
  exact (hHC.2.1 X (harrisClozelFiniteEquiv δ hirr hunit x)).trans (h1.unique h2)

/-- **The derived actions agree.** Under the hypotheses of `harrisClozelLie_eq_tmul_one`,
`dπ z` is `lie` of the element of the Harris Lie algebra corresponding to `z` under
`harrisClozelLieEquiv`, for every `z` in the complexified Lie algebra. -/
theorem harrisClozelLie_eq_symm (hirr : δ.IsIrreducible) (hunit : δ.IsUnitary)
    {ρ : Representation ℂ (clozelNoncompactZero n).maximalCompact
      (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet)}
    {dπ : (clozelNoncompactZero n).complexLieAlgebra →ₗ⁅ℂ⁆
      Module.End ℂ (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet)}
    (hHC : IsHarishChandraModuleOf (clozelNoncompactZero n) δ.toFrechet ρ dπ)
    {lie : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ (FiniteVectors.subrepresentation
      (harrisMatrixCompactAction n Unit () (harrisClozelAction δ))).toSubmodule}
    (hdiff : ∀ (Y : HarrisUnitaryLieAlgebra n Unit) (hY : Y ∈ harrisUnitaryRealForm n Unit ())
      (x : (FiniteVectors.subrepresentation
        (harrisMatrixCompactAction n Unit () (harrisClozelAction δ))).toSubmodule),
      HasDerivAt (fun t : ℝ => harrisClozelAction δ (harrisUnitaryExpCurve Y hY t) (x : δ.Space))
        (lie Y x : δ.Space) 0)
    (z : (clozelNoncompactZero n).complexLieAlgebra)
    (x : (FiniteVectors.subrepresentation
      (harrisMatrixCompactAction n Unit () (harrisClozelAction δ))).toSubmodule) :
    (dπ z (harrisClozelFiniteEquiv δ hirr hunit x) : δ.toFrechet.Space) =
      (lie ((harrisClozelLieEquiv n).symm z) x : δ.Space) := by
  revert x
  induction z using TensorProduct.inductionOn with
  | tmul c X =>
    intro x
    have hc : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hl : (harrisClozelLieEquiv n).symm (c ⊗ₜ[ℝ] X) =
        c • HarrisUnitaryLieAlgebra.mk (X : 𝕄 n) := by
      rw [hc, map_smul, harrisClozelLieEquiv_symm_tmul]
    have hd : dπ (c ⊗ₜ[ℝ] X) = c • dπ ((1 : ℂ) ⊗ₜ[ℝ] X) :=
      (congrArg dπ hc).trans (map_smul dπ c _)
    have hl' : lie ((harrisClozelLieEquiv n).symm (c ⊗ₜ[ℝ] X)) =
        c • lie (HarrisUnitaryLieAlgebra.mk (X : 𝕄 n)) :=
      (congrArg lie hl).trans (map_smul lie c _)
    have k1 := congrArg (fun f => (f (harrisClozelFiniteEquiv δ hirr hunit x) :
      δ.toFrechet.Space)) hd
    have k2 := congrArg (fun f => (f x : δ.Space)) hl'
    simp only [LinearMap.smul_apply, Submodule.coe_smul] at k1 k2
    exact k1.trans ((congrArg (c • ·)
      (harrisClozelLie_eq_tmul_one hirr hunit hHC hdiff X x)).trans k2.symm)
  | add z₁ z₂ h₁ h₂ =>
    intro x
    have hd := congrArg (fun f => (f (harrisClozelFiniteEquiv δ hirr hunit x) :
      δ.toFrechet.Space)) (map_add dπ z₁ z₂)
    have hl := congrArg (fun f => (f x : δ.Space))
      ((congrArg lie (map_add (harrisClozelLieEquiv n).symm z₁ z₂)).trans
        (map_add lie _ _))
    simp only [LinearMap.add_apply, Submodule.coe_add] at hd hl
    exact hd.trans ((congrArg₂ (· + ·) (h₁ x) (h₂ x)).trans hl.symm)

end HarishChandra

/-! ## Harris matrix realizations from representations of `⁰G` -/

section Construction

variable {δ : HilbertRepresentation.{0, h} (clozelNoncompactUnitary n).zeroGroup}

/-- An irreducible unitary representation of the group of `clozelNoncompactZero n` gives an
admissible compact action of the Harris norm-one group. -/
theorem isAdmissibleGKModule_harrisClozelAction (hirr : δ.IsIrreducible) (hunit : δ.IsUnitary) :
    IsAdmissibleGKModule (harrisMatrixCompactAction n Unit () (harrisClozelAction δ)) := by
  intro d τ hτ
  have hadm : IsAdmissibleLC δ.toFrechet.action (clozelNoncompactZero n).maximalCompact :=
    (clozelNoncompactZero n).isAdmissible_of_isIrreducible_isUnitary δ hirr hunit
  let τ' := τ.comp (harrisClozelCompactEquiv n).symm.toMonoidHom
  have hτ' : Continuous τ' := hτ.comp (harrisClozelCompactEquiv n).symm.continuous
  obtain ⟨q, hq, hqe⟩ : ∃ q : Submodule ℂ ((Fin d → ℂ) →ₗ[ℂ] δ.Space), FiniteDimensional ℂ q ∧
      ∀ T, T ∈ q ↔ ∀ (k : (clozelNoncompactZero n).maximalCompact) (x : Fin d → ℂ),
        T (Matrix.mulVec (τ' k) x) = δ.action (k : (clozelNoncompactUnitary n).zeroGroup) (T x) :=
    ⟨_, hadm d τ' hτ', fun T => Iff.rfl⟩
  exact Submodule.finiteDimensional_of_le (fun T hT => (hqe T).2 fun k x =>
    hT ((harrisClozelCompactEquiv n).symm k) x)

/-- The identification `harrisClozelFiniteEquiv` intertwines the compact actions. -/
theorem harrisClozelFiniteEquiv_compact (hirr : δ.IsIrreducible) (hunit : δ.IsUnitary)
    {ρ : Representation ℂ (clozelNoncompactZero n).maximalCompact
      (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet)}
    (hρ : ∀ (k : (clozelNoncompactZero n).maximalCompact)
      (x : harishChandraSpace (clozelNoncompactZero n) δ.toFrechet),
      (ρ k x : δ.toFrechet.Space) =
        δ.toFrechet.action (k : (clozelNoncompactUnitary n).zeroGroup) x)
    (k : harrisUnitaryCompact n Unit ())
    (x : (FiniteVectors.subrepresentation
      (harrisMatrixCompactAction n Unit () (harrisClozelAction δ))).toSubmodule) :
    harrisClozelFiniteEquiv δ hirr hunit
        (FiniteVectors.representation
          (harrisMatrixCompactAction n Unit () (harrisClozelAction δ)) k x) =
      ρ.comp (harrisClozelCompactEquiv n).toMonoidHom k (harrisClozelFiniteEquiv δ hirr hunit x) :=
  Subtype.ext (hρ (harrisClozelCompactEquiv n k) (harrisClozelFiniteEquiv δ hirr hunit x)).symm

/-- The Lie action on the finite vectors of the Harris norm-one group obtained from a
Harish-Chandra module `dπ`, read through `harrisClozelLieEquiv` and
`harrisClozelFiniteEquiv`. -/
def harrisClozelLie (hirr : δ.IsIrreducible) (hunit : δ.IsUnitary)
    (dπ : (clozelNoncompactZero n).complexLieAlgebra →ₗ⁅ℂ⁆
      Module.End ℂ (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet)) :
    HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ (FiniteVectors.subrepresentation
      (harrisMatrixCompactAction n Unit () (harrisClozelAction δ))).toSubmodule :=
  (harrisClozelFiniteEquiv δ hirr hunit).symm.lieConj.toLieHom.comp
    (dπ.comp (harrisClozelLieEquiv n).toLieHom)

theorem coe_harrisClozelLie_apply (hirr : δ.IsIrreducible) (hunit : δ.IsUnitary)
    (dπ : (clozelNoncompactZero n).complexLieAlgebra →ₗ⁅ℂ⁆
      Module.End ℂ (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet))
    (Y : HarrisUnitaryLieAlgebra n Unit)
    (x : (FiniteVectors.subrepresentation
      (harrisMatrixCompactAction n Unit () (harrisClozelAction δ))).toSubmodule) :
    (harrisClozelLie hirr hunit dπ Y x : δ.Space) =
      (dπ (harrisClozelLieEquiv n Y) (harrisClozelFiniteEquiv δ hirr hunit x) :
        δ.toFrechet.Space) :=
  rfl

/-- **Uniqueness of the derived action.** A Lie action on the finite vectors of the Harris
norm-one group that differentiates `harrisClozelAction δ` along the exponential curves is
`harrisClozelLie`. -/
theorem harrisClozelLie_eq (hirr : δ.IsIrreducible) (hunit : δ.IsUnitary)
    {ρ : Representation ℂ (clozelNoncompactZero n).maximalCompact
      (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet)}
    {dπ : (clozelNoncompactZero n).complexLieAlgebra →ₗ⁅ℂ⁆
      Module.End ℂ (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet)}
    (hHC : IsHarishChandraModuleOf (clozelNoncompactZero n) δ.toFrechet ρ dπ)
    {lie : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ (FiniteVectors.subrepresentation
      (harrisMatrixCompactAction n Unit () (harrisClozelAction δ))).toSubmodule}
    (hdiff : ∀ (Y : HarrisUnitaryLieAlgebra n Unit) (hY : Y ∈ harrisUnitaryRealForm n Unit ())
      (x : (FiniteVectors.subrepresentation
        (harrisMatrixCompactAction n Unit () (harrisClozelAction δ))).toSubmodule),
      HasDerivAt (fun t : ℝ => harrisClozelAction δ (harrisUnitaryExpCurve Y hY t) (x : δ.Space))
        (lie Y x : δ.Space) 0) :
    harrisClozelLie hirr hunit dπ = lie := by
  refine LieHom.ext fun Y => LinearMap.ext fun x => Subtype.ext ?_
  have h := harrisClozelLie_eq_symm hirr hunit hHC hdiff (harrisClozelLieEquiv n Y) x
  have hY : (harrisClozelLieEquiv n).symm (harrisClozelLieEquiv n Y) = Y :=
    (harrisClozelLieEquiv n).symm_apply_apply Y
  exact (coe_harrisClozelLie_apply hirr hunit dπ Y x).trans
    (h.trans (congrArg (fun Z => (lie Z x : δ.Space)) hY))

theorem hasDerivAt_harrisUnitaryExpCurve_of_mem {Y : HarrisUnitaryLieAlgebra n Unit}
    (hY : Y ∈ harrisUnitaryRealForm n Unit ()) {x : δ.Space}
    (hx : x ∈ smoothVectorsFrechet (clozelNoncompactZero n) δ.toFrechet) :
    HasDerivAt (fun t => harrisClozelAction δ (harrisUnitaryExpCurve Y hY t) x)
      (lieDerivativeFrechet (clozelNoncompactZero n) δ.toFrechet
        ⟨Y.matrices, mem_clozelNoncompactZero_lieAlgebra_of_mem hY⟩ x) 0 :=
  hasDerivAt_harrisUnitaryExpCurve δ
    ⟨Y.matrices, mem_clozelNoncompactZero_lieAlgebra_of_mem hY⟩ hx

/-- The Lie action `harrisClozelLie` differentiates `harrisClozelAction δ` along the
exponential curves. -/
theorem hasDerivAt_harrisClozelLie (hirr : δ.IsIrreducible) (hunit : δ.IsUnitary)
    {ρ : Representation ℂ (clozelNoncompactZero n).maximalCompact
      (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet)}
    {dπ : (clozelNoncompactZero n).complexLieAlgebra →ₗ⁅ℂ⁆
      Module.End ℂ (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet)}
    (hHC : IsHarishChandraModuleOf (clozelNoncompactZero n) δ.toFrechet ρ dπ)
    (Y : HarrisUnitaryLieAlgebra n Unit) (hY : Y ∈ harrisUnitaryRealForm n Unit ())
    (x : (FiniteVectors.subrepresentation
      (harrisMatrixCompactAction n Unit () (harrisClozelAction δ))).toSubmodule) :
    HasDerivAt (fun t : ℝ => harrisClozelAction δ (harrisUnitaryExpCurve Y hY t) (x : δ.Space))
      (harrisClozelLie hirr hunit dπ Y x : δ.Space) 0 := by
  have h := hasDerivAt_harrisUnitaryExpCurve_of_mem hY
    (harrisClozelFiniteEquiv δ hirr hunit x).2.2
  have hd : (dπ (harrisClozelLieEquiv n Y) (harrisClozelFiniteEquiv δ hirr hunit x) :
      δ.toFrechet.Space) = lieDerivativeFrechet (clozelNoncompactZero n) δ.toFrechet
        ⟨Y.matrices, mem_clozelNoncompactZero_lieAlgebra_of_mem hY⟩
        (harrisClozelFiniteEquiv δ hirr hunit x) :=
    (congrArg (fun z => (dπ z (harrisClozelFiniteEquiv δ hirr hunit x) : δ.toFrechet.Space))
      (harrisClozelLieEquiv_of_mem hY)).trans (hHC.2.1 _ _)
  rw [coe_harrisClozelLie_apply]
  exact h.congr_deriv hd.symm

/-- **The Harris matrix realization of a representation of `⁰G`.** An irreducible unitary
representation `δ` of the group of `clozelNoncompactZero n`, with Harish-Chandra module
`(ρ, dπ)`, gives a Harris matrix realization on the same Hilbert space: the action is
`harrisClozelAction δ`, and the Lie action is `harrisClozelLie`. -/
def harrisClozelMatrixRepresentation (hirr : δ.IsIrreducible) (hunit : δ.IsUnitary)
    {ρ : Representation ℂ (clozelNoncompactZero n).maximalCompact
      (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet)}
    {dπ : (clozelNoncompactZero n).complexLieAlgebra →ₗ⁅ℂ⁆
      Module.End ℂ (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet)}
    (hHC : IsHarishChandraModuleOf (clozelNoncompactZero n) δ.toFrechet ρ dπ) :
    HarrisMatrixRealRepresentation.{0, h} n Unit () where
  Space := δ.Space
  action := harrisClozelAction δ
  continuous_action := δ.continuous_action.comp
    ((clozelNoncompactUnitaryZeroGroupEquiv n).continuous.prodMap continuous_id)
  irreducible := isTopologicallyIrreducible_harrisClozelAction hirr
  admissible := isAdmissibleGKModule_harrisClozelAction hirr hunit
  lie := harrisClozelLie hirr hunit dπ
  isGKModule := isGKModule_of_equiv (harrisClozelFiniteEquiv δ hirr hunit)
    (harrisClozelFiniteEquiv_compact hirr hunit hHC.1) (isGKModule_harrisClozel hHC.2.2)
  differentiates := hasDerivAt_harrisClozelLie hirr hunit hHC

theorem harrisClozelMatrixRepresentation_action (hirr : δ.IsIrreducible) (hunit : δ.IsUnitary)
    {ρ : Representation ℂ (clozelNoncompactZero n).maximalCompact
      (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet)}
    {dπ : (clozelNoncompactZero n).complexLieAlgebra →ₗ⁅ℂ⁆
      Module.End ℂ (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet)}
    (hHC : IsHarishChandraModuleOf (clozelNoncompactZero n) δ.toFrechet ρ dπ) :
    (harrisClozelMatrixRepresentation hirr hunit hHC).action = harrisClozelAction δ :=
  rfl

theorem harrisClozelMatrixRepresentation_lie (hirr : δ.IsIrreducible) (hunit : δ.IsUnitary)
    {ρ : Representation ℂ (clozelNoncompactZero n).maximalCompact
      (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet)}
    {dπ : (clozelNoncompactZero n).complexLieAlgebra →ₗ⁅ℂ⁆
      Module.End ℂ (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet)}
    (hHC : IsHarishChandraModuleOf (clozelNoncompactZero n) δ.toFrechet ρ dπ) :
    (harrisClozelMatrixRepresentation hirr hunit hHC).lie = harrisClozelLie hirr hunit dπ :=
  rfl

/-- The representation of `⁰G` carried by `harrisClozelMatrixRepresentation` is `δ`. -/
theorem harrisClozelRepresentation_harrisClozelMatrixRepresentation_isEquivalent
    (hirr : δ.IsIrreducible) (hunit : δ.IsUnitary)
    {ρ : Representation ℂ (clozelNoncompactZero n).maximalCompact
      (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet)}
    {dπ : (clozelNoncompactZero n).complexLieAlgebra →ₗ⁅ℂ⁆
      Module.End ℂ (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet)}
    (hHC : IsHarishChandraModuleOf (clozelNoncompactZero n) δ.toFrechet ρ dπ) :
    (harrisClozelRepresentation (harrisClozelMatrixRepresentation hirr hunit hHC)).IsEquivalent
      δ :=
  ⟨ContinuousLinearEquiv.refl ℂ δ.Space, fun _ _ => rfl⟩

end Construction

end Langlands.RealReductive
