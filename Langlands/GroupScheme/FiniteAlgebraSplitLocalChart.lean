import Langlands.GroupScheme.FiniteAlgebraLocalPointTopology
import Langlands.Automorphic.GeneralLinearLocalChart
import Langlands.Global.AdelicSpaceLevelTopologyProof
import Langlands.Global.AdelesSecondCountable

/-! # Local charts of the unit group of a finite algebra over a number field

Let `E` be a number field, `A` a finite-dimensional `E`-algebra, `G = FiniteAlgebraUnits.groupScheme
(Module.finBasis E A)` its unit group scheme, and `p` a finite place of `E`.

* For every `E_p`-algebra isomorphism `t : E_p ⊗[E] A ≃ₐ C` onto a finite free `E_p`-algebra with
  its module topology, the local points `G(E_p)` and `Cˣ` are isomorphic topological groups
  (`placeChart`).
* `G(E_p)` is totally disconnected (`totallyDisconnectedSpace`).
* For a split chart `s : E_p ⊗[E] A ≃ₐ M_{r+1}(E_p)`, the local points and `FiniteLocalGL E (r + 1) p`
  with its canonical `p`-adic topology are isomorphic topological groups (`splitChart`). The
  subgroup corresponding to `GL_{r+1}(O_p)` and the pulled-back spherical Haar measure turn corner
  characters of representations of `G(E_p)` into spherical Hecke characters in the sense of
  `HasSphericalHeckeCharacterOn` (`hasSphericalHeckeCharacterOn_comp_symm`).
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme.FiniteAlgebraUnits.PlaceChart

open Langlands.Global Langlands.GroupScheme

variable {E : Type} [Field E] [NumberField E] (A : Type) [Ring A] [Algebra E A]
  [FiniteDimensional E A] (p : Langlands.Global.FinitePlace E)

local instance completionSecondCountable :
    SecondCountableTopology (FiniteCompletion E p) :=
  finiteCompletion_secondCountableTopology E p

local instance completionLocallyCompact : LocallyCompactSpace (FiniteCompletion E p) :=
  AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace E p

/-- The local points of the unit group scheme at `p` and `Cˣ`, for an `E_p`-algebra isomorphism
`t : E_p ⊗[E] A ≃ₐ C` onto a finite free `E_p`-algebra with its module topology. -/
def placeChart {C : Type} [Ring C] [Algebra (FiniteCompletion E p) C]
    [Module.Finite (FiniteCompletion E p) C] [Module.Free (FiniteCompletion E p) C]
    [TopologicalSpace C] [IsModuleTopology (FiniteCompletion E p) C]
    (t : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p] C) :
    PlaceGroupPoints E (groupScheme (Module.finBasis E A)) (.inr p) ≃ₜ* Cˣ :=
  pointChartHomeomorph (Module.finBasis E A) (FiniteCompletion E p) t

@[simp]
theorem placeChart_apply {C : Type} [Ring C] [Algebra (FiniteCompletion E p) C]
    [Module.Finite (FiniteCompletion E p) C] [Module.Free (FiniteCompletion E p) C]
    [TopologicalSpace C] [IsModuleTopology (FiniteCompletion E p) C]
    (t : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p] C)
    (g : PlaceGroupPoints E (groupScheme (Module.finBasis E A)) (.inr p)) :
    placeChart A p t g = Units.mapEquiv t.toRingEquiv.toMulEquiv
      (affinePointsEquiv (Module.finBasis E A) (placeCompletion E (.inr p)) g) := rfl

/-- The local points of the unit group scheme at a finite place are totally disconnected. -/
theorem totallyDisconnectedSpace :
    TotallyDisconnectedSpace
      (PlaceGroupPoints E (groupScheme (Module.finBasis E A)) (.inr p)) := by
  let C := FiniteCompletion E p ⊗[E] A
  let : TopologicalSpace C := moduleTopology (FiniteCompletion E p) C
  have : IsModuleTopology (FiniteCompletion E p) C := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing (FiniteCompletion E p) C
  let := FiniteCompletion.valuativeRel p
  have := FiniteCompletion.isNonarchimedeanLocalField p
  have : TotallyDisconnectedSpace (FiniteCompletion E p) :=
    Langlands.LocalFieldTopology.totallyDisconnectedSpace (FiniteCompletion E p)
  obtain ⟨m, ⟨h⟩⟩ := exists_coordinateHomeomorph (FiniteCompletion E p) (C := C)
  have : TotallyDisconnectedSpace C := h.symm.totallyDisconnectedSpace
  have : TotallyDisconnectedSpace Cˣ := by
    refine (totallyDisconnectedSpace_iff Cˣ).mpr ?_
    exact isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  exact (placeChart A p (AlgEquiv.refl : C ≃ₐ[FiniteCompletion E p] C)).symm.toHomeomorph.totallyDisconnectedSpace

section Split

open Langlands.Automorphic.GeneralLinearLocalChart

variable (r : ℕ) (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
  Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p))

local instance matrixModuleTopology :
    IsModuleTopology (FiniteCompletion E p)
      (Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)) :=
  inferInstanceAs (IsModuleTopology (FiniteCompletion E p)
    (Fin (r + 1) → Fin (r + 1) → FiniteCompletion E p))

/-- The split chart with the matrix-units topology on `GL_{r+1}(E_p)`. -/
def matrixChart :
    PlaceGroupPoints E (groupScheme (Module.finBasis E A)) (.inr p) ≃ₜ*
      (Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p))ˣ :=
  placeChart A p s

/-- The split chart as a group isomorphism onto `FiniteLocalGL E (r + 1) p`. -/
def matrixMulEquiv :
    PlaceGroupPoints E (groupScheme (Module.finBasis E A)) (.inr p) ≃*
      FiniteLocalGL E (r + 1) p :=
  (matrixChart A p r s).toMulEquiv

theorem continuous_matrixMulEquiv_canonical :
    @Continuous _ _ _ (canonicalTopology E r p) (matrixMulEquiv A p r s) := by
  rw [← topology_eq E r p]
  exact (matrixChart A p r s).continuous

theorem continuous_matrixMulEquiv_symm_canonical :
    @Continuous _ _ (canonicalTopology E r p) _ (matrixMulEquiv A p r s).symm := by
  rw [← topology_eq E r p]
  exact (matrixChart A p r s).symm.continuous

include s in
/-- The local points of the unit group scheme at a split place `p` and the matrix group
`FiniteLocalGL E (r + 1) p` with its canonical topology, through a split chart `s`. -/
def splitChart :
    @ContinuousMulEquiv (PlaceGroupPoints E (groupScheme (Module.finBasis E A)) (.inr p)) _
      (FiniteLocalGL E (r + 1) p) (canonicalTopology E r p) _ _ :=
  letI : TopologicalSpace (FiniteLocalGL E (r + 1) p) := canonicalTopology E r p
  { toMulEquiv := matrixMulEquiv A p r s
    continuous_toFun := continuous_matrixMulEquiv_canonical A p r s
    continuous_invFun := continuous_matrixMulEquiv_symm_canonical A p r s }

@[simp]
theorem splitChart_apply (g : PlaceGroupPoints E (groupScheme (Module.finBasis E A)) (.inr p)) :
    splitChart A p r s g = Units.mapEquiv s.toRingEquiv.toMulEquiv
      (affinePointsEquiv (Module.finBasis E A) (placeCompletion E (.inr p)) g) := rfl

/-- The subgroup of the local points corresponding to `GL_{r+1}(O_p)` under the split chart. -/
def integralOpenSubgroup :
    OpenSubgroup (PlaceGroupPoints E (groupScheme (Module.finBasis E A)) (.inr p)) where
  toSubgroup := (Langlands.GeneralLinearGroup.integralSubgroup (Fin (r + 1))
      (p.adicCompletionIntegers E).toSubring).comap (matrixChart A p r s).toMonoidHom
  isOpen' := (Langlands.GeneralLinearGroup.isOpen_integralSubgroup (Fin (r + 1))
      ((p.adicCompletionIntegers E).toSubring)
      (Valued.isOpen_valuationSubring _)).preimage (matrixChart A p r s).continuous

theorem mem_integralOpenSubgroup_iff
    (g : PlaceGroupPoints E (groupScheme (Module.finBasis E A)) (.inr p)) :
    g ∈ integralOpenSubgroup A p r s ↔
      splitChart A p r s g ∈ Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r := by
  change _ ↔ splitChart A p r s g ∈ Correspondence.sphericalSubgroup (CompletionPadic.padicField p) r
  rw [← FiniteAdelicGL.localIntegral_eq_sphericalSubgroup E p r]
  exact Iff.rfl

theorem isCompact_integralOpenSubgroup :
    IsCompact ((integralOpenSubgroup A p r s : OpenSubgroup _) :
      Set (PlaceGroupPoints E (groupScheme (Module.finBasis E A)) (.inr p))) :=
  (matrixChart A p r s).toHomeomorph.isCompact_preimage.mpr
    (Langlands.GeneralLinearGroup.isCompact_integralSubgroup (Fin (r + 1))
      ((p.adicCompletionIntegers E).toSubring)
      (Langlands.Global.isCompact_adicCompletionIntegers E p))

local instance localGLTopology : TopologicalSpace (FiniteLocalGL E (r + 1) p) :=
  canonicalTopology E r p
local instance localGLTopologicalGroup : IsTopologicalGroup (FiniteLocalGL E (r + 1) p) :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopologicalGroup (r + 1)
local instance localGLMeasurable : MeasurableSpace (FiniteLocalGL E (r + 1) p) := borel _
local instance localGLBorel : BorelSpace (FiniteLocalGL E (r + 1) p) := ⟨rfl⟩
local instance localSphericalHaar :
    (Unramified.sphericalHaar (CompletionPadic.padicField p) r).IsHaarMeasure :=
  Unramified.sphericalHaar_isHaar (CompletionPadic.padicField p) r

/-- The Haar measure on the local points corresponding to the spherical Haar measure under the
split chart. -/
def localHaar : Measure (PlaceGroupPoints E (groupScheme (Module.finBasis E A)) (.inr p)) :=
  Measure.map (splitChart A p r s).symm
    (Unramified.sphericalHaar (CompletionPadic.padicField p) r)

instance localHaar_isHaarMeasure : (localHaar A p r s).IsHaarMeasure :=
  (splitChart A p r s).symm.isHaarMeasure_map _

theorem measurePreserving_splitChart :
    MeasurePreserving (splitChart A p r s) (localHaar A p r s)
      (Unramified.sphericalHaar (CompletionPadic.padicField p) r) :=
  ⟨(splitChart A p r s).continuous.measurable,
    MeasurableEquiv.map_map_symm (splitChart A p r s).toHomeomorph.toMeasurableEquiv⟩

theorem localHaar_integralOpenSubgroup :
    localHaar A p r s ((integralOpenSubgroup A p r s : OpenSubgroup _) : Set _) = 1 := by
  have hpre : (splitChart A p r s : _ → FiniteLocalGL E (r + 1) p) ⁻¹'
      (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r :
        Set (FiniteLocalGL E (r + 1) p)) =
      ((integralOpenSubgroup A p r s : OpenSubgroup _) : Set _) := by
    ext g
    exact (mem_integralOpenSubgroup_iff A p r s g).symm
  rw [← hpre, (measurePreserving_splitChart A p r s).measure_preimage
    (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r).isOpen.measurableSet.nullMeasurableSet]
  exact Unramified.sphericalHaar_self (CompletionPadic.padicField p) r

/-- A corner character of a representation of the local points at a split place, for the
integral subgroup of the split chart and `localHaar`, gives a spherical Hecke character of the
representation read in the matrix model through the chart. -/
theorem hasSphericalHeckeCharacterOn_comp_symm {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (PlaceGroupPoints E (groupScheme (Module.finBasis E A)) (.inr p)) V)
    (W : Submodule ℂ V)
    (χ : Hecke.HeckeAlgebra.Corner (localHaar A p r s) (integralOpenSubgroup A p r s)
      (isCompact_integralOpenSubgroup A p r s) →ₐ[ℂ] ℂ)
    (h : Hecke.HasCornerCharacterOn (localHaar A p r s) (integralOpenSubgroup A p r s)
      (isCompact_integralOpenSubgroup A p r s) ρ W χ) :
    Langlands.Automorphic.DiscreteHeckeIsolation.HasSphericalHeckeCharacterOn
      (ρ.comp (splitChart A p r s).symm.toMonoidHom) W
      (χ.comp (Hecke.cornerCoordinateEquiv (splitChart A p r s) (localHaar A p r s)
        (Unramified.sphericalHaar (CompletionPadic.padicField p) r)
        (integralOpenSubgroup A p r s)
        (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r)
        (isCompact_integralOpenSubgroup A p r s)
        (Unramified.sphericalOpenSubgroup_isCompact (CompletionPadic.padicField p) r)
        (fun g => (mem_integralOpenSubgroup_iff A p r s g).symm)
        (measurePreserving_splitChart A p r s)).toAlgHom) :=
  Hecke.HasCornerCharacterOn.comp_symm (splitChart A p r s) (localHaar A p r s)
    (Unramified.sphericalHaar (CompletionPadic.padicField p) r)
    (measurePreserving_splitChart A p r s) (integralOpenSubgroup A p r s)
    (isCompact_integralOpenSubgroup A p r s)
    (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r)
    (Unramified.sphericalOpenSubgroup_isCompact (CompletionPadic.padicField p) r)
    (mem_integralOpenSubgroup_iff A p r s) h

end Split

end Langlands.GroupScheme.FiniteAlgebraUnits.PlaceChart
