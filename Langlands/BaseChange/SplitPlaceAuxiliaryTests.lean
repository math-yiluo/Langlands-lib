import Langlands.BaseChange.SplitPlaceStableComponents
import Langlands.BaseChange.SplitSupercuspidalAuxiliaryTests
import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.BaseChange.SplitMatchingHaar
import Langlands.VirtualRepresentation.Supercuspidal.FieldTransport
import Langlands.Automorphic.Unramified.CyclicInductionSupercuspidalReduction
import Langlands.Representation.RankinSelberg.FieldTransport.Padic
import Langlands.Global.AdelicFunctoriality.CompletedRamification

/-!
# Matched auxiliary tests at a split place

`SplitPlaceAuxiliaryTestsStatement`, proved by `splitPlaceAuxiliaryTests`: at a finite place `p`
where `L/K` is cyclic-shift split, a `σ`-stable cusp with supercuspidal components above `p`
has two matched arrays of local tests, one with a cusp-form lower test of trace one and one,
under elliptic nonvanishing, with elliptically supported lower test of nonzero trace. Each
array consists of the split factors on `GL_n(K_p)`, their transports to the actual completions
above `p`, and the grouped upper test on `GL_n(K_p ⊗_K L)`, concordant with the lower test.

The module also proves the transport lemmas used: completed inclusions at a split place are
homeomorphic isomorphisms; vanishing constant terms, concordance and σ-elliptic support
transport along the split coordinates; split product Haar measures arise from the completion
chart, in particular for the Haar measures normalized on `GL_n` of the integers. See the paired
Markdown.
-/

noncomputable section

universe u v uW

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory Global Global.AdelicFunctoriality IsDedekindDomain Langlands.Automorphic
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open scoped NumberField FiniteExtension TensorProduct BigOperators

section Completion

variable {K : Type u} {L : Type v} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] (p : Langlands.Global.FinitePlace K) (w : FinitePlacesAbove L p)

/-- The completion `L_w` at a place above `p` has the module topology over `K_p`. -/
theorem isModuleTopology_completion :
    IsModuleTopology (p.adicCompletion K) (w.1.adicCompletion L) := by
  let : NontriviallyNormedField (p.adicCompletion K) :=
    Valued.toNontriviallyNormedField (p.adicCompletion K) (WithZero (Multiplicative ℤ))
  exact isModuleTopologyOfFiniteDimensional

/-- The completed inclusion `K_p → L_w`, when it is surjective, as a ring isomorphism. -/
def completedInclusionEquiv
    (hw : Function.Surjective (algebraMap (p.adicCompletion K) (w.1.adicCompletion L))) :
    p.adicCompletion K ≃+* w.1.adicCompletion L :=
  RingEquiv.ofBijective (algebraMap (p.adicCompletion K) (w.1.adicCompletion L))
    ⟨(algebraMap (p.adicCompletion K) (w.1.adicCompletion L)).injective, hw⟩

/-- The completed inclusion equivalence is the completed inclusion. -/
@[simp] theorem completedInclusionEquiv_apply
    (hw : Function.Surjective (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)))
    (x : p.adicCompletion K) :
    completedInclusionEquiv p w hw x = algebraMap (p.adicCompletion K) (w.1.adicCompletion L) x :=
  rfl

/-- The completed inclusion is continuous. -/
theorem continuous_completedInclusionEquiv
    (hw : Function.Surjective (algebraMap (p.adicCompletion K) (w.1.adicCompletion L))) :
    Continuous (completedInclusionEquiv p w hw) :=
  continuous_algebraMap (p.adicCompletion K) (w.1.adicCompletion L)

/-- The inverse of a surjective completed inclusion is continuous: `L_w` has the module
topology over `K_p`. -/
theorem continuous_completedInclusionEquiv_symm
    (hw : Function.Surjective (algebraMap (p.adicCompletion K) (w.1.adicCompletion L))) :
    Continuous (completedInclusionEquiv p w hw).symm := by
  have := isModuleTopology_completion p w
  let g : p.adicCompletion K ≃ₗ[p.adicCompletion K] w.1.adicCompletion L :=
    LinearEquiv.ofBijective (Algebra.linearMap (p.adicCompletion K) (w.1.adicCompletion L))
      ⟨(algebraMap (p.adicCompletion K) (w.1.adicCompletion L)).injective, hw⟩
  let f := g.symm
  have hf : (f : w.1.adicCompletion L → p.adicCompletion K) =
      (completedInclusionEquiv p w hw).symm := by
    funext x
    apply (completedInclusionEquiv p w hw).injective
    rw [RingEquiv.apply_symm_apply]
    change Algebra.linearMap (p.adicCompletion K) (w.1.adicCompletion L) (f x) = x
    exact g.apply_symm_apply x
  rw [← hf]
  exact IsModuleTopology.continuous_of_linearMap f.toLinearMap

end Completion

section CuspForm

variable {F : Type u} {E : Type v} [Field F] [Field E] [TopologicalSpace F] [TopologicalSpace E]
  [IsTopologicalRing F] [IsTopologicalRing E] {n : ℕ}

/-- Vanishing constant terms are preserved by entrywise transport along a homeomorphic field
isomorphism. -/
theorem HasVanishingConstantTerms.comp_fieldEquiv_symm (σ : F ≃+* E) (hσ : Continuous σ)
    (hσs : Continuous σ.symm) {f : GeneralLinear n F → ℂ} (hf : HasVanishingConstantTerms f) :
    HasVanishingConstantTerms
      (fun g : GeneralLinear n E => f ((GeneralLinear.fieldEquiv n σ hσ hσs).symm g)) := by
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  let _ : MeasurableSpace (GeneralLinear n E) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  intro B hB μ hμ
  let e := GeneralLinear.fieldEquiv n σ hσ hσs
  have hmem (g : GeneralLinear n F) :
      e g ∈ B.unipotentSubgroup E ↔ g ∈ B.unipotentSubgroup F := by
    rw [← GeneralLinear.BlockShape.unipotentSubgroup_comap_fieldEquiv σ hσ hσs B]
    rfl
  let eU : B.unipotentSubgroup E ≃ₜ* B.unipotentSubgroup F :=
    { toFun := fun u =>
        ⟨e.symm u, (hmem _).1 (by rw [ContinuousMulEquiv.apply_symm_apply]; exact u.2)⟩
      invFun := fun u => ⟨e u, (hmem _).2 u.2⟩
      left_inv := fun u => Subtype.ext (e.apply_symm_apply u.1)
      right_inv := fun u => Subtype.ext (e.symm_apply_apply u.1)
      map_mul' := fun u u' => Subtype.ext (map_mul e.symm u.1 u'.1)
      continuous_toFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.continuous.comp continuous_subtype_val).subtype_mk _ }
  let mU := eU.toHomeomorph.toMeasurableEquiv
  have : (Measure.map mU μ).IsHaarMeasure := eU.isHaarMeasure_map μ
  obtain ⟨hint, hcusp⟩ := hf B hB (Measure.map mU μ) inferInstance
  have hfun (x y : GeneralLinear n E) (u : B.unipotentSubgroup E) :
      f (e.symm x * ((mU u : B.unipotentSubgroup F) : GeneralLinear n F) * e.symm y) =
        f (e.symm (x * (u : GeneralLinear n E) * y)) := by
    rw [map_mul, map_mul]
    rfl
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · have h := (integrable_map_equiv mU
      (fun u : B.unipotentSubgroup F => f (e.symm x * (u : GeneralLinear n F) * e.symm y))).1
      (hint (e.symm x) (e.symm y))
    exact h.congr (Filter.Eventually.of_forall fun u => hfun x y u)
  · have h := hcusp (e.symm x) (e.symm y)
    rw [integral_map_equiv mU] at h
    refine Eq.trans ?_ h
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => (hfun x y u).symm)

end CuspForm

section Split

variable {K : Type u} {L : Type v} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] (p : Langlands.Global.FinitePlace K)

/-- In completion coordinates at a split place, every completed inclusion `K_p → L_w` is
surjective. -/
theorem algebraMap_surjective_of_coordinates {l : ℕ} (ι : Fin l ≃ FinitePlacesAbove L p)
    (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K))
    (hι : ∀ y i, finiteTensorMap p y (ι i) =
      algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (Θ y i))
    (w : FinitePlacesAbove L p) :
    Function.Surjective (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)) := by
  classical
  obtain ⟨i, rfl⟩ := ι.surjective w
  intro z
  obtain ⟨y, hy⟩ := ((completedTensorComparison K L).1 p).2 (Pi.single (ι i) z)
  refine ⟨Θ y i, ?_⟩
  rw [← hι y i, hy, Pi.single_eq_same]

/-- A test function on `GL_n(K_p)`, read on `GL_n(L_w)` through the inverse of a surjective
completed inclusion. -/
def completedInclusionTest {n : ℕ} (w : FinitePlacesAbove L p)
    (hw : Function.Surjective (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)))
    (ψ : SchwartzBruhat (GeneralLinear n (p.adicCompletion K))) :
    SchwartzBruhat (GeneralLinear n (w.1.adicCompletion L)) :=
  SchwartzBruhat.compLeftInverse ψ
    (GeneralLinear.fieldEquiv n (completedInclusionEquiv p w hw)
      (continuous_completedInclusionEquiv p w hw)
      (continuous_completedInclusionEquiv_symm p w hw)).symm
    (GeneralLinear.fieldEquiv n (completedInclusionEquiv p w hw)
      (continuous_completedInclusionEquiv p w hw)
      (continuous_completedInclusionEquiv_symm p w hw))
    (map_continuous _) (map_continuous _)
    (fun y => ContinuousMulEquiv.apply_symm_apply _ y)

/-- On the image of the completed inclusion, the transported test takes the original values. -/
theorem completedInclusionTest_apply_map {n : ℕ} (w : FinitePlacesAbove L p)
    (hw : Function.Surjective (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)))
    (ψ : SchwartzBruhat (GeneralLinear n (p.adicCompletion K)))
    (g : GeneralLinear n (p.adicCompletion K)) :
    completedInclusionTest p w hw ψ
      (Matrix.GeneralLinearGroup.map
        (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)) g) = ψ g :=
  congrArg ψ ((GeneralLinear.fieldEquiv n (completedInclusionEquiv p w hw)
      (continuous_completedInclusionEquiv p w hw)
      (continuous_completedInclusionEquiv_symm p w hw)).symm_apply_apply g)

/-- Transport to `GL_n(L_w)` preserves vanishing constant terms. -/
theorem hasVanishingConstantTerms_completedInclusionTest {n : ℕ} (w : FinitePlacesAbove L p)
    (hw : Function.Surjective (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)))
    (ψ : SchwartzBruhat (GeneralLinear n (p.adicCompletion K)))
    (hψ : HasVanishingConstantTerms (ψ : GeneralLinear n (p.adicCompletion K) → ℂ)) :
    HasVanishingConstantTerms
      (completedInclusionTest p w hw ψ : GeneralLinear n (w.1.adicCompletion L) → ℂ) :=
  HasVanishingConstantTerms.comp_fieldEquiv_symm _ _ _ hψ

/-- A split tensor read through the split coordinates `Θ` is the product of the transported
factors at the actual places above `p`, through the components of `finiteTensorMap p`. -/
theorem splitTensor_comp_splitCoordinates {n l : ℕ}
    (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K))
    (ι : Fin l ≃ FinitePlacesAbove L p)
    (hι : ∀ y i, finiteTensorMap p y (ι i) =
      algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (Θ y i))
    (ψ : Fin l → SchwartzBruhat (GeneralLinear n (p.adicCompletion K)))
    (g : GeneralLinear n (p.adicCompletion K ⊗[K] L)) :
    splitTensor (fun i => (ψ i : GeneralLinear n (p.adicCompletion K) → ℂ))
        (Matrix.GeneralLinearGroup.map Θ.toRingHom g) =
      ∏ w : FinitePlacesAbove L p,
        completedInclusionTest p w (algebraMap_surjective_of_coordinates p ι Θ hι w)
          (ψ (ι.symm w)) (Matrix.GeneralLinearGroup.map
            ((Pi.evalRingHom (fun q : FinitePlacesAbove L p => q.1.adicCompletion L) w).comp
              (finiteTensorMap p).toRingHom) g) := by
  rw [splitTensor_apply, ← Equiv.prod_comp ι]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [generalLinear_tensorComponent_eq p Θ ι hι i g, completedInclusionTest_apply_map,
    Equiv.symm_apply_apply]
  rfl

variable [TopologicalSpace (p.adicCompletion K ⊗[K] L)]
  [IsModuleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)] {l : ℕ}
  (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K))

omit [NumberField L] in
/-- The split coordinates are continuous for the module topology. -/
theorem continuous_splitCoordinates : Continuous Θ :=
  IsModuleTopology.continuous_of_linearMap Θ.toLinearMap

omit [NumberField L] in
/-- The inverse of the split coordinates is continuous for the module topology. -/
theorem continuous_splitCoordinates_symm : Continuous Θ.symm := by
  have := IsModuleTopology.toContinuousAdd (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)
  exact IsModuleTopology.continuous_of_linearMap Θ.symm.toLinearMap

/-- The split coordinates on invertible matrices. -/
def splitCoordinatesGLEquiv (n : ℕ) :
    GeneralLinear n (p.adicCompletion K ⊗[K] L) ≃ₜ*
      GeneralLinear n (Fin l → p.adicCompletion K) :=
  generalLinearRingEquiv Θ.toRingEquiv (continuous_splitCoordinates p Θ)
    (continuous_splitCoordinates_symm p Θ)

omit [NumberField L] in
/-- The split coordinates act on matrices entrywise. -/
theorem splitCoordinatesGLEquiv_apply {n : ℕ}
    (g : GeneralLinear n (p.adicCompletion K ⊗[K] L)) :
    splitCoordinatesGLEquiv p Θ n g = Matrix.GeneralLinearGroup.map Θ.toRingHom g :=
  Matrix.GeneralLinearGroup.ext fun _ _ => rfl

end Split

section Grouped

variable {K : Type u} {L : Type v} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] (p : Langlands.Global.FinitePlace K)
  [TopologicalSpace (p.adicCompletion K ⊗[K] L)]
  [IsModuleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)] {n l : ℕ}
  (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K))

omit [NumberField L] [TopologicalSpace (p.adicCompletion K ⊗[K] L)]
  [IsModuleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)] in
/-- The entrywise transport along the identity of `K_p` is the identity. -/
theorem generalLinearRingEquiv_refl_apply (γ : GeneralLinear n (p.adicCompletion K)) :
    generalLinearRingEquiv (RingEquiv.refl (p.adicCompletion K)) continuous_id continuous_id γ =
      γ :=
  Matrix.GeneralLinearGroup.ext fun _ _ => rfl

omit [NumberField L] in
/-- Concordance for the cyclic shift on the split group pulls back by the split coordinates
`Θ` to concordance for `id ⊗ σ` on `GL_n(K_p ⊗_K L)`. -/
theorem areConcordant_comp_splitCoordinates
    [MeasurableSpace (GeneralLinear n (p.adicCompletion K))]
    [BorelSpace (GeneralLinear n (p.adicCompletion K))]
    [MeasurableSpace (GeneralLinear n (p.adicCompletion K ⊗[K] L))]
    [BorelSpace (GeneralLinear n (p.adicCompletion K ⊗[K] L))]
    [MeasurableSpace (GeneralLinear n (Fin l → p.adicCompletion K))]
    [BorelSpace (GeneralLinear n (Fin l → p.adicCompletion K))]
    [IsTopologicalRing (p.adicCompletion K ⊗[K] L)]
    (σ : L ≃ₐ[K] L)
    (hΘ : ∀ y, Θ (Algebra.TensorProduct.congr (AlgEquiv.refl :
        p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ y) =
          splitCyclicShift (p.adicCompletion K) l (Θ y))
    (μF : Measure (GeneralLinear n (p.adicCompletion K)))
    (μE : Measure (GeneralLinear n (p.adicCompletion K ⊗[K] L)))
    (φ : GeneralLinear n (Fin l → p.adicCompletion K) → ℂ)
    (f : GeneralLinear n (p.adicCompletion K) → ℂ)
    (h : AreConcordant (splitCyclicShift (p.adicCompletion K) l) l μF
      (Measure.map (Matrix.GeneralLinearGroup.map Θ.toRingHom) μE) φ f) :
    AreConcordant (Algebra.TensorProduct.congr
        (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ) l μF μE
      (fun g => φ (Matrix.GeneralLinearGroup.map Θ.toRingHom g)) f := by
  have hF : Continuous (algebraMap (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)) :=
    continuous_algebraMap _ _
  have hF' : Continuous (algebraMap (p.adicCompletion K) (Fin l → p.adicCompletion K)) :=
    continuous_algebraMap _ _
  have hκF : (generalLinearRingEquiv (n := n) (RingEquiv.refl (p.adicCompletion K)) continuous_id
      continuous_id : GeneralLinear n (p.adicCompletion K) → GeneralLinear n (p.adicCompletion K)) =
      id := funext (generalLinearRingEquiv_refl_apply p)
  have hκE : (generalLinearRingEquiv (n := n) Θ.toRingEquiv (continuous_splitCoordinates p Θ)
      (continuous_splitCoordinates_symm p Θ) : GeneralLinear n (p.adicCompletion K ⊗[K] L) →
        GeneralLinear n (Fin l → p.adicCompletion K)) =
      fun g => Matrix.GeneralLinearGroup.map Θ.toRingHom g :=
    funext fun g => splitCoordinatesGLEquiv_apply p Θ g
  have key := areConcordant_pullback_ringEquiv (σ := Algebra.TensorProduct.congr
      (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ)
    (σ' := splitCyclicShift (p.adicCompletion K) l) (l := l)
    (RingEquiv.refl (p.adicCompletion K)) Θ.toRingEquiv continuous_id continuous_id
    (continuous_splitCoordinates p Θ) (continuous_splitCoordinates_symm p Θ)
    (fun a => Θ.commutes a) hΘ hF hF' μF μE φ f
  rw [hκF, hκE, Measure.map_id] at key
  exact key h

omit [NumberField L] in
/-- Support in the σ-elliptic set pulls back by the split coordinates. -/
theorem isSigmaEllipticSupported_comp_splitCoordinates (σ : L ≃ₐ[K] L)
    (hΘ : ∀ y, Θ (Algebra.TensorProduct.congr (AlgEquiv.refl :
        p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ y) =
          splitCyclicShift (p.adicCompletion K) l (Θ y))
    {φ : GeneralLinear n (Fin l → p.adicCompletion K) → ℂ}
    (h : IsSigmaEllipticSupported (splitCyclicShift (p.adicCompletion K) l) l φ) :
    IsSigmaEllipticSupported (Algebra.TensorProduct.congr
        (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ) l
      (fun g => φ (Matrix.GeneralLinearGroup.map Θ.toRingHom g)) := by
  intro δ hδ
  obtain ⟨γ, hδγ, hγ⟩ := h _ hδ
  refine ⟨γ, (generalLinearRingEquiv_isNormAssociated_iff (RingEquiv.refl (p.adicCompletion K))
    Θ.toRingEquiv continuous_id continuous_id (continuous_splitCoordinates p Θ)
    (continuous_splitCoordinates_symm p Θ) (fun a => Θ.commutes a) hΘ δ γ).1 ?_, hγ⟩
  rw [generalLinearRingEquiv_refl_apply p γ]
  exact hδγ

/-- A test on the split group `GL_n(K_p^l)`, read on `GL_n(K_p ⊗_K L)` through the split
coordinates `Θ`. -/
def splitGroupedTest [T2Space (GeneralLinear n (p.adicCompletion K ⊗[K] L))]
    (φ : SchwartzBruhat (GeneralLinear n (Fin l → p.adicCompletion K))) :
    SchwartzBruhat (GeneralLinear n (p.adicCompletion K ⊗[K] L)) :=
  SchwartzBruhat.compLeftInverse φ (splitCoordinatesGLEquiv p Θ n)
    (splitCoordinatesGLEquiv p Θ n).symm (map_continuous _) (map_continuous _)
    (fun y => ContinuousMulEquiv.symm_apply_apply _ y)

omit [NumberField L] in
/-- The grouped test is the split test read through `Θ`. -/
theorem splitGroupedTest_apply [T2Space (GeneralLinear n (p.adicCompletion K ⊗[K] L))]
    (φ : SchwartzBruhat (GeneralLinear n (Fin l → p.adicCompletion K)))
    (g : GeneralLinear n (p.adicCompletion K ⊗[K] L)) :
    splitGroupedTest p Θ φ g = φ (Matrix.GeneralLinearGroup.map Θ.toRingHom g) :=
  congrArg φ (splitCoordinatesGLEquiv_apply p Θ g)

/-- **Split product Haar measures from the completion chart.** Suppose that the chart
`g ↦ (g_w)_w` of `GL_n(K_p ⊗_K L)` by the components of `finiteTensorMap p` carries `μE` to the
product of measures `ν w` on `GL_n(L_w)`, and that each completed inclusion carries `μF` to
`ν w`. Then `μE`, pushed to the split group by `Θ`, is a split product Haar measure for `μF`. -/
theorem isSplitProductHaar_of_completionChart
    [MeasurableSpace (GeneralLinear n (p.adicCompletion K))]
    [BorelSpace (GeneralLinear n (p.adicCompletion K))]
    [MeasurableSpace (GeneralLinear n (p.adicCompletion K ⊗[K] L))]
    [BorelSpace (GeneralLinear n (p.adicCompletion K ⊗[K] L))]
    [MeasurableSpace (GeneralLinear n (Fin l → p.adicCompletion K))]
    [BorelSpace (GeneralLinear n (Fin l → p.adicCompletion K))]
    [∀ w : FinitePlacesAbove L p, MeasurableSpace (GeneralLinear n (w.1.adicCompletion L))]
    [∀ w : FinitePlacesAbove L p, BorelSpace (GeneralLinear n (w.1.adicCompletion L))]
    (ι : Fin l ≃ FinitePlacesAbove L p)
    (hι : ∀ y i, finiteTensorMap p y (ι i) =
      algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (Θ y i))
    (μF : Measure (GeneralLinear n (p.adicCompletion K))) [SigmaFinite μF]
    (μE : Measure (GeneralLinear n (p.adicCompletion K ⊗[K] L)))
    (ν : ∀ w : FinitePlacesAbove L p, Measure (GeneralLinear n (w.1.adicCompletion L)))
    (hν : ∀ w, Measure.map (Matrix.GeneralLinearGroup.map
      (algebraMap (p.adicCompletion K) (w.1.adicCompletion L))) μF = ν w)
    (hχ : Measure.map (fun g (w : FinitePlacesAbove L p) => Matrix.GeneralLinearGroup.map
        ((Pi.evalRingHom (fun q : FinitePlacesAbove L p => q.1.adicCompletion L) w).comp
          (finiteTensorMap p).toRingHom) g) μE = Measure.pi ν) :
    IsSplitProductHaar μF (Measure.map (Matrix.GeneralLinearGroup.map Θ.toRingHom) μE) := by
  intro ψ
  have hsurj := algebraMap_surjective_of_coordinates p ι Θ hι
  let eW (w : FinitePlacesAbove L p) := GeneralLinear.fieldEquiv n
    (completedInclusionEquiv p w (hsurj w)) (continuous_completedInclusionEquiv p w (hsurj w))
    (continuous_completedInclusionEquiv_symm p w (hsurj w))
  have hνw (w : FinitePlacesAbove L p) :
      ν w = Measure.map (eW w).toHomeomorph.toMeasurableEquiv μF := (hν w).symm
  have : ∀ w, SigmaFinite (ν w) := fun w => by
    rw [hνw w]
    exact MeasurableEquiv.sigmaFinite_map _
  let mκ := (splitCoordinatesGLEquiv p Θ n).toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map (Matrix.GeneralLinearGroup.map Θ.toRingHom) μE = Measure.map mκ μE :=
    congrArg (Measure.map · μE) (funext fun g => (splitCoordinatesGLEquiv_apply p Θ g).symm)
  have hcont : Continuous (finiteTensorMap (L := L) p) := by
    have := IsModuleTopology.toContinuousAdd (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)
    exact IsModuleTopology.continuous_of_linearMap (finiteTensorMap (L := L) p).toLinearMap
  have hχm : Measurable (fun (g : GeneralLinear n (p.adicCompletion K ⊗[K] L))
      (w : FinitePlacesAbove L p) => Matrix.GeneralLinearGroup.map
      ((Pi.evalRingHom (fun q : FinitePlacesAbove L p => q.1.adicCompletion L) w).comp
        (finiteTensorMap p).toRingHom) g) :=
    measurable_pi_iff.mpr fun w =>
      (Continuous.generalLinearGroup_map (f := (Pi.evalRingHom
        (fun q : FinitePlacesAbove L p => q.1.adicCompletion L) w).comp
          (finiteTensorMap p).toRingHom) ((continuous_apply w).comp hcont)).measurable
  let Ψ : (w : FinitePlacesAbove L p) → GeneralLinear n (w.1.adicCompletion L) → ℂ := fun w =>
    completedInclusionTest p w (hsurj w) (ψ (ι.symm w))
  have hΨm : Measurable
      (fun x : (w : FinitePlacesAbove L p) → GeneralLinear n (w.1.adicCompletion L) =>
        ∏ w, Ψ w (x w)) :=
    Finset.measurable_prod _ fun w _ =>
      (completedInclusionTest p w (hsurj w)
        (ψ (ι.symm w))).locallyConstant.continuous.measurable.comp (measurable_pi_apply w)
  rw [hmap, integral_map_equiv mκ]
  have hpt : ∀ g, splitTensor (fun i => (ψ i : GeneralLinear n (p.adicCompletion K) → ℂ)) (mκ g) =
      ∏ w, Ψ w (Matrix.GeneralLinearGroup.map
        ((Pi.evalRingHom (fun q : FinitePlacesAbove L p => q.1.adicCompletion L) w).comp
          (finiteTensorMap p).toRingHom) g) := fun g => by
    change splitTensor _ (splitCoordinatesGLEquiv p Θ n g) = _
    rw [splitCoordinatesGLEquiv_apply]
    exact splitTensor_comp_splitCoordinates p Θ ι hι ψ g
  rw [integral_congr_ae (ae_of_all _ hpt)]
  rw [← integral_map hχm.aemeasurable hΨm.aestronglyMeasurable, hχ,
    integral_fintype_prod_eq_prod Ψ, ← Equiv.prod_comp ι]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hνw (ι i), integral_map_equiv]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  change completedInclusionTest p (ι i) (hsurj (ι i)) (ψ (ι.symm (ι i)))
    (Matrix.GeneralLinearGroup.map
      (algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L)) g) = _
  rw [completedInclusionTest_apply_map, Equiv.symm_apply_apply]

end Grouped

section Haar

variable {K : Type u} {L : Type v} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] (p : Langlands.Global.FinitePlace K) {n : ℕ}

/-- At a split place the completed inclusion `K_p → L_w` carries the Haar measure of mass one
on `GL_n` of the integers to the corresponding measure over `L_w`. -/
theorem map_normalizedCompactOpenHaar_localIntegral
    [MeasurableSpace (GeneralLinear n (p.adicCompletion K))]
    [BorelSpace (GeneralLinear n (p.adicCompletion K))] (w : FinitePlacesAbove L p)
    [MeasurableSpace (GeneralLinear n (w.1.adicCompletion L))]
    [BorelSpace (GeneralLinear n (w.1.adicCompletion L))]
    (hw : Function.Surjective (algebraMap (p.adicCompletion K) (w.1.adicCompletion L))) :
    Measure.map (Matrix.GeneralLinearGroup.map
        (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)))
      (RankinSelberg.normalizedCompactOpenHaar (FiniteAdelicGL.localIntegral K n p)
        (FiniteAdelicGL.isCompact_localIntegral K n p)) =
      RankinSelberg.normalizedCompactOpenHaar (FiniteAdelicGL.localIntegral L n w.1)
        (FiniteAdelicGL.isCompact_localIntegral L n w.1) := by
  let e := GeneralLinear.fieldEquiv n (completedInclusionEquiv p w hw)
    (continuous_completedInclusionEquiv p w hw) (continuous_completedInclusionEquiv_symm p w hw)
  change Measure.map (e : GeneralLinear n (p.adicCompletion K) →
    GeneralLinear n (w.1.adicCompletion L)) _ = _
  refine RankinSelberg.FieldTransport.normalizedCompactOpenHaar_map e _ _ _ _ fun g => ?_
  have hmem (x : p.adicCompletion K) :
      algebraMap (p.adicCompletion K) (w.1.adicCompletion L) x ∈ w.1.adicCompletionIntegers L ↔
        x ∈ p.adicCompletionIntegers K :=
    FiniteExtension.completionMap_mem_integers_iff p w.1 x
  rw [FiniteAdelicGL.mem_localIntegral, FiniteAdelicGL.mem_localIntegral, ← map_inv]
  exact and_congr (forall₂_congr fun i j => hmem (g i j))
    (forall₂_congr fun i j => hmem (g⁻¹ i j))

end Haar

section Normalized

variable {K : Type u} {L : Type v} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] (p : Langlands.Global.FinitePlace K)
  [TopologicalSpace (p.adicCompletion K ⊗[K] L)]
  [IsModuleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)] {n l : ℕ}
  (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K))

/-- **The normalized split product Haar measure.** If the completion chart of
`GL_n(K_p ⊗_K L)` carries `μE` to the product over the places `w` above `p` of the Haar
measures giving `GL_n` of the integers of `L_w` mass one, then `μE`, pushed to the split group
by `Θ`, is a split product Haar measure for the Haar measure on `GL_n(K_p)` giving `GL_n` of the
integers mass one. -/
theorem isSplitProductHaar_normalizedCompactOpenHaar
    [MeasurableSpace (GeneralLinear n (p.adicCompletion K))]
    [BorelSpace (GeneralLinear n (p.adicCompletion K))]
    [MeasurableSpace (GeneralLinear n (p.adicCompletion K ⊗[K] L))]
    [BorelSpace (GeneralLinear n (p.adicCompletion K ⊗[K] L))]
    [MeasurableSpace (GeneralLinear n (Fin l → p.adicCompletion K))]
    [BorelSpace (GeneralLinear n (Fin l → p.adicCompletion K))]
    [∀ w : FinitePlacesAbove L p, MeasurableSpace (GeneralLinear n (w.1.adicCompletion L))]
    [∀ w : FinitePlacesAbove L p, BorelSpace (GeneralLinear n (w.1.adicCompletion L))]
    (ι : Fin l ≃ FinitePlacesAbove L p)
    (hι : ∀ y i, finiteTensorMap p y (ι i) =
      algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (Θ y i))
    (μE : Measure (GeneralLinear n (p.adicCompletion K ⊗[K] L)))
    (hχ : Measure.map (fun g (w : FinitePlacesAbove L p) => Matrix.GeneralLinearGroup.map
        ((Pi.evalRingHom (fun q : FinitePlacesAbove L p => q.1.adicCompletion L) w).comp
          (finiteTensorMap p).toRingHom) g) μE =
      Measure.pi fun w : FinitePlacesAbove L p =>
        RankinSelberg.normalizedCompactOpenHaar (FiniteAdelicGL.localIntegral L n w.1)
          (FiniteAdelicGL.isCompact_localIntegral L n w.1)) :
    IsSplitProductHaar
      (RankinSelberg.normalizedCompactOpenHaar (FiniteAdelicGL.localIntegral K n p)
        (FiniteAdelicGL.isCompact_localIntegral K n p))
      (Measure.map (Matrix.GeneralLinearGroup.map Θ.toRingHom) μE) := by
  have : SigmaFinite (RankinSelberg.normalizedCompactOpenHaar
      (FiniteAdelicGL.localIntegral K n p) (FiniteAdelicGL.isCompact_localIntegral K n p)) := by
    let _ : ValuativeRel (p.adicCompletion K) := (CompletionPadic.topologicalData p).valuativeRel
    have : IsNonarchimedeanLocalField (p.adicCompletion K) :=
      (CompletionPadic.topologicalData p).localField
    have := LocalFieldTopology.generalLinear_sigmaCompactSpace (p.adicCompletion K) n
    infer_instance
  exact isSplitProductHaar_of_completionChart p Θ ι hι _ μE _
    (fun w => map_normalizedCompactOpenHaar_localIntegral p w
      (algebraMap_surjective_of_coordinates p ι Θ hι w)) hχ

end Normalized

section Arrays

attribute [local instance] Langlands.TraceFormula.stableComparisonRationalAddCommGroup
  Langlands.TraceFormula.stableComparisonContinuousAddCommGroup
  Langlands.TraceFormula.stableComparisonSmoothAddCommGroup
  Langlands.TraceFormula.stableComparisonFormsAddCommGroup
  Langlands.TraceFormula.stableComparisonLocalSpaceAddCommGroup

variable {K : Type u} {L : Type v} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] (p : Langlands.Global.FinitePlace K)

/-- **A matched array at a split place.** A lower test `f` on `GL_n(K_p)`, split factors
`ψ i` on `GL_n(K_p)` with first factor `f` and ordered convolution `f`, their transports `ψw w`
to the actual completions `L_w` above `p` (`ψw (ι i)` read through the completed inclusion is
`ψ i`), and a grouped upper test `φ` on `GL_n(K_p ⊗_K L)` that is the product of the `ψw w` in
the components of `finiteTensorMap p` and the split tensor of the `ψ i` in the coordinates `Θ`,
concordant with `f` for `id ⊗ σ`. -/
def IsSplitPlaceMatchedArray (σ : L ≃ₐ[K] L) {n m : ℕ} (ι : Fin (m + 1) ≃ FinitePlacesAbove L p)
    (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin (m + 1) → p.adicCompletion K))
    [TopologicalSpace (p.adicCompletion K ⊗[K] L)] [IsTopologicalRing (p.adicCompletion K ⊗[K] L)]
    [MeasurableSpace (GeneralLinear n (p.adicCompletion K))]
    [BorelSpace (GeneralLinear n (p.adicCompletion K))]
    [MeasurableSpace (GeneralLinear n (p.adicCompletion K ⊗[K] L))]
    [BorelSpace (GeneralLinear n (p.adicCompletion K ⊗[K] L))]
    (μF : Measure (GeneralLinear n (p.adicCompletion K))) [IsFiniteMeasureOnCompacts μF]
    (μE : Measure (GeneralLinear n (p.adicCompletion K ⊗[K] L)))
    (f : SchwartzBruhat (GeneralLinear n (p.adicCompletion K)))
    (ψ : Fin (m + 1) → SchwartzBruhat (GeneralLinear n (p.adicCompletion K)))
    (ψw : ∀ w : FinitePlacesAbove L p, SchwartzBruhat (GeneralLinear n (w.1.adicCompletion L)))
    (φ : SchwartzBruhat (GeneralLinear n (p.adicCompletion K ⊗[K] L))) : Prop :=
  ψ 0 = f ∧ convolutionProduct μF ψ = f ∧
    (∀ i g, ψw (ι i) (Matrix.GeneralLinearGroup.map
      (algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L)) g) = ψ i g) ∧
    (∀ g, φ g = ∏ w : FinitePlacesAbove L p, ψw w (Matrix.GeneralLinearGroup.map
      ((Pi.evalRingHom (fun q : FinitePlacesAbove L p => q.1.adicCompletion L) w).comp
        (finiteTensorMap p).toRingHom) g)) ∧
    (∀ g, φ g = splitTensor (fun i => (ψ i : GeneralLinear n (p.adicCompletion K) → ℂ))
      (Matrix.GeneralLinearGroup.map Θ.toRingHom g)) ∧
    AreConcordant (Algebra.TensorProduct.congr
      (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ) (m + 1)
      μF μE (φ : GeneralLinear n (p.adicCompletion K ⊗[K] L) → ℂ) f

/-- A split matched tensor for the pushforward of `μE` by `Θ` gives a matched array at the
split place: transport its factors to the completions above `p` and read its test through
`Θ`. Vanishing constant terms of the lower test pass to the first transported factor, and
elliptic support of the lower test gives σ-elliptic support of the grouped test. -/
theorem isSplitPlaceMatchedArray_of_splitMatchedTensor (σ : L ≃ₐ[K] L) {n m : ℕ}
    (ι : Fin (m + 1) ≃ FinitePlacesAbove L p)
    (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin (m + 1) → p.adicCompletion K))
    (hι : ∀ y i, finiteTensorMap p y (ι i) =
      algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (Θ y i))
    (hΘ : ∀ y, Θ (Algebra.TensorProduct.congr (AlgEquiv.refl :
        p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ y) =
          splitCyclicShift (p.adicCompletion K) (m + 1) (Θ y))
    [TopologicalSpace (p.adicCompletion K ⊗[K] L)]
    [IsModuleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)]
    [IsTopologicalRing (p.adicCompletion K ⊗[K] L)]
    [T2Space (GeneralLinear n (p.adicCompletion K ⊗[K] L))]
    [MeasurableSpace (GeneralLinear n (p.adicCompletion K))]
    [BorelSpace (GeneralLinear n (p.adicCompletion K))]
    [MeasurableSpace (GeneralLinear n (p.adicCompletion K ⊗[K] L))]
    [BorelSpace (GeneralLinear n (p.adicCompletion K ⊗[K] L))]
    [MeasurableSpace (GeneralLinear n (Fin (m + 1) → p.adicCompletion K))]
    [BorelSpace (GeneralLinear n (Fin (m + 1) → p.adicCompletion K))]
    (μF : Measure (GeneralLinear n (p.adicCompletion K))) [IsFiniteMeasureOnCompacts μF]
    (μE : Measure (GeneralLinear n (p.adicCompletion K ⊗[K] L)))
    (f : SchwartzBruhat (GeneralLinear n (p.adicCompletion K)))
    (M : SplitMatchedTensor μF (Measure.map (Matrix.GeneralLinearGroup.map Θ.toRingHom) μE) f) :
    IsSplitPlaceMatchedArray p σ ι Θ μF μE f M.factors
        (fun w => completedInclusionTest p w (algebraMap_surjective_of_coordinates p ι Θ hι w)
          (M.factors (ι.symm w)))
        (splitGroupedTest p Θ M.test) ∧
      (∀ w₀ : FinitePlacesAbove L p, w₀ = ι 0 →
        HasVanishingConstantTerms (f : GeneralLinear n (p.adicCompletion K) → ℂ) →
        HasVanishingConstantTerms (completedInclusionTest p w₀
          (algebraMap_surjective_of_coordinates p ι Θ hι w₀) (M.factors (ι.symm w₀)) :
            GeneralLinear n (w₀.1.adicCompletion L) → ℂ)) ∧
      (IsEllipticSupported (f : GeneralLinear n (p.adicCompletion K) → ℂ) →
        IsSigmaEllipticSupported (Algebra.TensorProduct.congr
          (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ) (m + 1)
          (splitGroupedTest p Θ M.test : GeneralLinear n (p.adicCompletion K ⊗[K] L) → ℂ)) := by
  have htest (g : GeneralLinear n (p.adicCompletion K ⊗[K] L)) :
      splitGroupedTest p Θ M.test g =
        splitTensor (fun i => (M.factors i : GeneralLinear n (p.adicCompletion K) → ℂ))
          (Matrix.GeneralLinearGroup.map Θ.toRingHom g) :=
    (splitGroupedTest_apply p Θ M.test g).trans (M.test_apply _)
  refine ⟨⟨M.first_factor, M.convolution_eq, fun i g => ?_, fun g => ?_, htest, ?_⟩,
    fun w₀ hw₀ hf => ?_, fun hf => ?_⟩
  · change completedInclusionTest p (ι i) _ (M.factors (ι.symm (ι i))) _ = _
    rw [completedInclusionTest_apply_map, Equiv.symm_apply_apply]
  · exact (htest g).trans (splitTensor_comp_splitCoordinates p Θ ι hι M.factors g)
  · exact areConcordant_comp_splitCoordinates p Θ σ hΘ μF μE M.test f M.concordant
  · subst hw₀
    refine hasVanishingConstantTerms_completedInclusionTest p (ι 0) _ _ ?_
    rw [Equiv.symm_apply_apply, M.first_factor]
    exact hf
  · exact isSigmaEllipticSupported_comp_splitCoordinates p Θ σ hΘ (M.elliptic hf)

/-- The local component of `P` at a place `w` above `p`, read on `GL_{r+1}(K_p)` through the
completed inclusion `K_p → L_w`. -/
def splitPlaceComponent [CompactSpace (AdeleQuotient L)] {r : ℕ}
    {T : CuspidalOperatorRealization L r} (P : CuspidalSpectralPresentation.{v, uW} T)
    (w : FinitePlacesAbove L p) :
    Representation ℂ (GeneralLinear (r + 1) (p.adicCompletion K)) (P.localComponent w.1).Space :=
  (P.localComponent w.1).representation.comp
    (Matrix.GeneralLinearGroup.map (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)))

/-- The coordinate component at `i` is the place component at `ι i`. -/
theorem splitCoordinateComponent_eq_splitPlaceComponent [CompactSpace (AdeleQuotient L)] {r : ℕ}
    {T : CuspidalOperatorRealization L r} (P : CuspidalSpectralPresentation.{v, uW} T) {l : ℕ}
    (ι : Fin l ≃ FinitePlacesAbove L p) (i : Fin l) :
    splitCoordinateComponent p P ι i = splitPlaceComponent p P (ι i) :=
  rfl

/-- At a place where the completed inclusion is surjective, the component is the pullback of the
local component along the entrywise completed inclusion. -/
theorem splitPlaceComponent_eq_comp_fieldEquiv [CompactSpace (AdeleQuotient L)] {r : ℕ}
    {T : CuspidalOperatorRealization L r} (P : CuspidalSpectralPresentation.{v, uW} T)
    (w : FinitePlacesAbove L p)
    (hw : Function.Surjective (algebraMap (p.adicCompletion K) (w.1.adicCompletion L))) :
    splitPlaceComponent p P w =
      (P.localComponent w.1).representation.comp
        (GeneralLinear.fieldEquiv (r + 1) (completedInclusionEquiv p w hw)
          (continuous_completedInclusionEquiv p w hw)
          (continuous_completedInclusionEquiv_symm p w hw)).toMonoidHom := by
  unfold splitPlaceComponent
  congr 1

end Arrays

attribute [local instance] Langlands.TraceFormula.stableComparisonRationalAddCommGroup
  Langlands.TraceFormula.stableComparisonContinuousAddCommGroup
  Langlands.TraceFormula.stableComparisonSmoothAddCommGroup
  Langlands.TraceFormula.stableComparisonFormsAddCommGroup
  Langlands.TraceFormula.stableComparisonLocalSpaceAddCommGroup

/-- **Matched auxiliary tests at a split place.** Let `L/K` be cyclic-shift split for `σ` of
degree `m + 1` at a finite place `p`, `T` a cuspidal operator realization of `GL_{r+1}` over `L`
with `σ`-stable class and `P` a spectral presentation of `T` whose local components at all
places above `p` are supercuspidal. Give `K_p ⊗_K L` its module topology over `K_p` and the
groups their Borel σ-algebras. Then there are actual completion coordinates `(ι, Θ)` at `p`
(as in `SplitPlaceCompletionCoordinatesStatement`) in which all coordinate components
`splitCoordinateComponent p P ι i` are equivalent, with the following property. Let
`w₀ = ι 0` be the first place and `π = splitPlaceComponent p P w₀` the component there, read on
`GL_{r+1}(K_p)`. Then `π` is supercuspidal and irreducible, and for all Haar measures `μF` on
`GL_{r+1}(K_p)` and `μE` on `GL_{r+1}(K_p ⊗_K L)` whose pushforward by `Θ` is a split product
Haar measure for `μF`:

* there is a matched array (`IsSplitPlaceMatchedArray`) whose lower test `f` and whose
  transported factor at `w₀` have vanishing constant terms, with `tr π(f) = 1`;
* under `TwistedSupercuspidalEllipticNonvanishingStatement`, there is a matched array whose
  lower test `f` is supported in the regular elliptic set, whose grouped test is supported in
  the `σ`-elliptic set, and with `tr π(f) ≠ 0`.

The traces are those of `Character.distribution` for `μF` and any admissibility proof of `π`.
-/
def SplitPlaceAuxiliaryTestsStatement : Prop :=
  ∀ (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [CompactSpace (AdeleQuotient L)] (p : Langlands.Global.FinitePlace K) (σ : L ≃ₐ[K] L)
    (m : ℕ), TraceFormula.IsCyclicShiftSplit K L (p.adicCompletion K) σ (m + 1) →
    ∀ (r : ℕ) (T : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{v, uW} T),
      T.isoClass.IsGaloisStable σ →
      (∀ w : FinitePlacesAbove L p, (P.localComponent w.1).IsSupercuspidal) →
    letI : ValuativeRel (p.adicCompletion K) := (CompletionPadic.topologicalData p).valuativeRel
    haveI : IsNonarchimedeanLocalField (p.adicCompletion K) :=
      (CompletionPadic.topologicalData p).localField
    letI : TopologicalSpace (p.adicCompletion K ⊗[K] L) :=
      moduleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)
    haveI : IsModuleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L) := ⟨rfl⟩
    haveI : IsTopologicalRing (p.adicCompletion K ⊗[K] L) :=
      IsModuleTopology.isTopologicalRing (p.adicCompletion K) _
    haveI := LocalFieldTopology.generalLinear_t2Space (p.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (p.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (p.adicCompletion K) (r + 1)
    haveI := generalLinear_t2Space_of_finite (p.adicCompletion K)
      (p.adicCompletion K ⊗[K] L) (r + 1)
    letI : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K)) := borel _
    ∃ (ι : Fin (m + 1) ≃ FinitePlacesAbove L p)
      (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin (m + 1) → p.adicCompletion K)),
      ((∀ y i, finiteTensorMap p y (ι i) =
          algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (Θ y i)) ∧
        ∀ y, Θ (Algebra.TensorProduct.congr
          (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ y) =
            splitCyclicShift (p.adicCompletion K) (m + 1) (Θ y)) ∧
      (∀ i j, Nonempty (Representation.Equiv (splitCoordinateComponent p P ι i)
        (splitCoordinateComponent p P ι j))) ∧
      ∀ w₀ : FinitePlacesAbove L p, w₀ = ι 0 →
      GeneralLinear.IsSupercuspidal (splitPlaceComponent p P w₀) ∧
        (splitPlaceComponent p P w₀).IsIrreducible ∧
        ∀ (hA : Langlands.IsAdmissible (splitPlaceComponent p P w₀))
          (μF : Measure (GeneralLinear (r + 1) (p.adicCompletion K))) [μF.IsHaarMeasure]
          (μE : Measure (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L))) [μE.IsHaarMeasure],
          IsSplitProductHaar μF (Measure.map (Matrix.GeneralLinearGroup.map Θ.toRingHom) μE) →
          (∃ (f : SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K)))
            (ψ : Fin (m + 1) → SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K)))
            (ψw : ∀ w : FinitePlacesAbove L p,
              SchwartzBruhat (GeneralLinear (r + 1) (w.1.adicCompletion L)))
            (φ : SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L))),
            IsSplitPlaceMatchedArray p σ ι Θ μF μE f ψ ψw φ ∧
              HasVanishingConstantTerms (f : GeneralLinear (r + 1) (p.adicCompletion K) → ℂ) ∧
              HasVanishingConstantTerms
                (ψw w₀ : GeneralLinear (r + 1) (w₀.1.adicCompletion L) → ℂ) ∧
              Character.distribution μF (splitPlaceComponent p P w₀) hA f = 1) ∧
          (TwistedSupercuspidalEllipticNonvanishingStatement.{u, u, v} →
            ∃ (f : SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K)))
              (ψ : Fin (m + 1) → SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K)))
              (ψw : ∀ w : FinitePlacesAbove L p,
                SchwartzBruhat (GeneralLinear (r + 1) (w.1.adicCompletion L)))
              (φ : SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L))),
              IsSplitPlaceMatchedArray p σ ι Θ μF μE f ψ ψw φ ∧
                IsEllipticSupported (f : GeneralLinear (r + 1) (p.adicCompletion K) → ℂ) ∧
                IsSigmaEllipticSupported (Algebra.TensorProduct.congr
                  (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ)
                  (m + 1) (φ : GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L) → ℂ) ∧
                Character.distribution μF (splitPlaceComponent p P w₀) hA f ≠ 0)

/-- Proof of `SplitPlaceAuxiliaryTestsStatement`: transport the split matched tensors of
`splitSupercuspidalAuxiliaryTests` for the first coordinate component. -/
theorem splitPlaceAuxiliaryTests : SplitPlaceAuxiliaryTestsStatement.{u, v, uW} := by
  intro K L _ _ _ _ _ _ p σ m hsplit r T P hst hsc
  let _ : ValuativeRel (p.adicCompletion K) := (CompletionPadic.topologicalData p).valuativeRel
  have : IsNonarchimedeanLocalField (p.adicCompletion K) :=
    (CompletionPadic.topologicalData p).localField
  have : CharZero (p.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (p.adicCompletion K)).injective
  let _ : TopologicalSpace (p.adicCompletion K ⊗[K] L) :=
    moduleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)
  have : IsModuleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L) := ⟨rfl⟩
  have : IsTopologicalRing (p.adicCompletion K ⊗[K] L) :=
    IsModuleTopology.isTopologicalRing (p.adicCompletion K) _
  have := LocalFieldTopology.generalLinear_t2Space (p.adicCompletion K) (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace (p.adicCompletion K) (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (p.adicCompletion K) (r + 1)
  have := generalLinear_t2Space_of_finite (p.adicCompletion K)
    (p.adicCompletion K ⊗[K] L) (r + 1)
  let _ : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := borel _
  have : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := borel _
  have : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K)) := borel _
  have : BorelSpace (GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K)) := ⟨rfl⟩
  obtain ⟨ι, Θ, hι, hΘ⟩ := splitPlaceCompletionCoordinates K L p σ (m + 1) hsplit
  have hrep (w : FinitePlacesAbove L p) :=
    (LocalRealization.isSupercuspidal_iff_representation _).mp (hsc w)
  have hsurj := algebraMap_surjective_of_coordinates p ι Θ hι
  refine ⟨ι, Θ, ⟨hι, hΘ⟩, nonempty_localComponent_comp_algebraMap_equiv_of_split p P σ hst
    (fun w => (hrep w).1) ι Θ hι hΘ, fun w₀ hw₀ => ?_⟩
  -- restate `w₀ = ι 0` with the numeral `0` elaborated here, then substitute
  have hw : w₀ = ι 0 := hw₀
  clear hw₀
  subst hw
  have hcomp := splitPlaceComponent_eq_comp_fieldEquiv p P (ι 0) (hsurj (ι 0))
  have hsc0 : GeneralLinear.IsSupercuspidal (splitPlaceComponent p P (ι 0)) := by
    rw [hcomp]
    exact GeneralLinear.isSupercuspidal_comp_fieldEquiv (r + 1) _ _ _ _ (hrep (ι 0)).2
  have hirr0 : (splitPlaceComponent p P (ι 0)).IsIrreducible := by
    rw [hcomp]
    exact (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr (hrep (ι 0)).1
  refine ⟨hsc0, hirr0, ?_⟩
  intro _ μF _ μE _ hμ
  have : (Measure.map (Matrix.GeneralLinearGroup.map Θ.toRingHom) μE).IsHaarMeasure := by
    have hmap : Measure.map (Matrix.GeneralLinearGroup.map Θ.toRingHom) μE =
        Measure.map (splitCoordinatesGLEquiv p Θ (r + 1)) μE :=
      congrArg (Measure.map · μE) (funext fun g => (splitCoordinatesGLEquiv_apply p Θ g).symm)
    rw [hmap]
    exact (splitCoordinatesGLEquiv p Θ (r + 1)).isHaarMeasure_map μE
  have aux := splitSupercuspidalAuxiliaryTests.{u, v} (p.adicCompletion K) (r + 1) m
    (Nat.succ_pos r) μF (Measure.map (Matrix.GeneralLinearGroup.map Θ.toRingHom) μE) hμ
    (P.localComponent (ι 0).1).Space (splitPlaceComponent p P (ι 0)) hsc0 hirr0
  constructor
  · obtain ⟨f, ⟨M⟩, hcusp, htr⟩ := aux.1
    obtain ⟨hA, hC, -⟩ :=
      isSplitPlaceMatchedArray_of_splitMatchedTensor p σ ι Θ hι hΘ μF μE f M
    exact ⟨f, M.factors, _, _, hA, hcusp, hC (ι 0) rfl hcusp, htr⟩
  · intro H
    obtain ⟨f, ⟨M⟩, hell, htr⟩ := aux.2 H
    obtain ⟨hA, -, hE⟩ :=
      isSplitPlaceMatchedArray_of_splitMatchedTensor p σ ι Θ hι hΘ μF μE f M
    exact ⟨f, M.factors, _, _, hA, hell, hE hell, htr⟩

end Langlands.BaseChange
