import Langlands.TraceFormula.GeneralLinearBaseChangeLocal
import Langlands.Global.FiniteAdelicGL.PadicComparison
import Langlands.Automorphic.GeneralLinearDiscreteCuspidalHeckeIsolationStatement
import Langlands.Representation.Hecke.CornerGroupTransport
import Langlands.GroupScheme.AffinePointTopologicalGroup
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Global.FiniteCompletionLocalField

/-! # The local points of `GL_{r+1}` at a finite place and the matrix group `GL_{r+1}(F_p)`

For a number field `F` and a finite place `p`, the local points `PlaceGroupPoints F GL (.inr p)`
of the group scheme `GL_{r+1}` and the matrix group `FiniteLocalGL F (r + 1) p`, with the
canonical `p`-adic topology used by `HasSphericalHeckeCharacterOn`, are identified by an
isomorphism of topological groups (`localChart`). It is the Library's coordinate isomorphism
`GroupScheme.GeneralLinear.affinePointsEquiv`. It carries `GL_{r+1}(O_p)`
(`glIntegralSubgroup`) onto the spherical subgroup (`mem_glIntegralSubgroup_iff`).
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Automorphic.GeneralLinearLocalChart

open Langlands.Global Langlands.GroupScheme

local instance generalLinearLocalChartIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

variable (F : Type) [Field F] [NumberField F] (r : ℕ) (p : Langlands.Global.FinitePlace F)

/-- The canonical `p`-adic topology on `GL_{r+1}(F_p)`, as in
`GeneralLinearDiscreteCuspidalHeckeIsolationStatement`. -/
abbrev canonicalTopology : TopologicalSpace (FiniteLocalGL F (r + 1) p) :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopology (r + 1)

/-- The matrix-units topology of `GL_{r+1}(F_p)` is the canonical `p`-adic topology. -/
theorem topology_eq :
    (inferInstance : TopologicalSpace (GL (Fin (r + 1)) (placeCompletion F (.inr p)))) =
      canonicalTopology F r p :=
  FiniteAdelicGL.localGL_topology_eq F p (r + 1)

/-- The local points of `GL_{r+1}` at `p` and the matrix group `GL_{r+1}(F_p)` with its
canonical topology, as topological groups. -/
def localChart :
    @ContinuousMulEquiv (PlaceGroupPoints F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) (.inr p)) _
      (FiniteLocalGL F (r + 1) p) (canonicalTopology F r p) _ _ :=
  letI : TopologicalSpace (FiniteLocalGL F (r + 1) p) := canonicalTopology F r p
  { toMulEquiv := GroupScheme.GeneralLinear.affinePointsEquiv (Fin (r + 1)) (CommRingCat.of F)
      (placeCompletion F (.inr p))
    continuous_toFun := by
      have h := (Langlands.TraceFormula.localGLHomeomorph F (r + 1) (.inr p)).continuous
      change @Continuous _ _ _ (canonicalTopology F r p) _
      rw [← topology_eq F r p]
      exact h
    continuous_invFun := by
      have h := (Langlands.TraceFormula.localGLHomeomorph F (r + 1) (.inr p)).symm.continuous
      change @Continuous _ _ (canonicalTopology F r p) _ _
      rw [← topology_eq F r p]
      exact h }

@[simp]
theorem localChart_apply
    (g : PlaceGroupPoints F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) (.inr p)) :
    localChart F r p g = GroupScheme.GeneralLinear.affinePointsEquiv (Fin (r + 1))
      (CommRingCat.of F) (placeCompletion F (.inr p)) g := rfl

/-- `GL_{r+1}(O_p)` corresponds to the spherical subgroup. -/
theorem mem_glIntegralSubgroup_iff
    (g : PlaceGroupPoints F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) (.inr p)) :
    g ∈ Langlands.TraceFormula.glIntegralSubgroup F (r + 1) p ↔
      localChart F r p g ∈ Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r := by
  change _ ↔ localChart F r p g ∈ Correspondence.sphericalSubgroup (CompletionPadic.padicField p) r
  rw [← FiniteAdelicGL.localIntegral_eq_sphericalSubgroup F p r]
  exact Iff.rfl

section Measure

local instance localGLTopology : TopologicalSpace (FiniteLocalGL F (r + 1) p) :=
  canonicalTopology F r p
local instance localGLTopologicalGroup : IsTopologicalGroup (FiniteLocalGL F (r + 1) p) :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopologicalGroup (r + 1)
local instance localGLMeasurable : MeasurableSpace (FiniteLocalGL F (r + 1) p) := borel _
local instance localGLBorel : BorelSpace (FiniteLocalGL F (r + 1) p) := ⟨rfl⟩
local instance localSphericalHaar :
    (Unramified.sphericalHaar (CompletionPadic.padicField p) r).IsHaarMeasure :=
  Unramified.sphericalHaar_isHaar (CompletionPadic.padicField p) r

/-- The local points of `GL_{r+1}` at a finite place form a totally disconnected space. -/
theorem totallyDisconnectedSpace :
    TotallyDisconnectedSpace (PlaceGroupPoints F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) (.inr p)) := by
  let := FiniteCompletion.valuativeRel p
  have := FiniteCompletion.isNonarchimedeanLocalField p
  have : TotallyDisconnectedSpace (GL (Fin (r + 1)) (placeCompletion F (.inr p))) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (FiniteCompletion F p) (r + 1)
  exact (Langlands.TraceFormula.localGLHomeomorph F (r + 1) (.inr p)).symm.toHomeomorph.totallyDisconnectedSpace

/-- `GL_{r+1}(O_p)` as an open subgroup of the local points. -/
def integralOpenSubgroup :
    OpenSubgroup (PlaceGroupPoints F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) (.inr p)) where
  toSubgroup := Langlands.TraceFormula.glIntegralSubgroup F (r + 1) p
  isOpen' := Langlands.TraceFormula.isOpen_glIntegralSubgroup F (r + 1) p

theorem isCompact_integralOpenSubgroup :
    IsCompact ((integralOpenSubgroup F r p : OpenSubgroup _) :
      Set (PlaceGroupPoints F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) (.inr p))) :=
  Langlands.TraceFormula.isCompact_glIntegralSubgroup F (r + 1) p

/-- The Haar measure on the local points corresponding to the spherical Haar measure (mass one
on `GL_{r+1}(O_p)`). -/
def localHaar : Measure (PlaceGroupPoints F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) (.inr p)) :=
  Measure.map (localChart F r p).symm (Unramified.sphericalHaar (CompletionPadic.padicField p) r)

instance localHaar_isHaarMeasure : (localHaar F r p).IsHaarMeasure :=
  (localChart F r p).symm.isHaarMeasure_map _

theorem measurePreserving_localChart :
    MeasurePreserving (localChart F r p) (localHaar F r p)
      (Unramified.sphericalHaar (CompletionPadic.padicField p) r) :=
  ⟨(localChart F r p).continuous.measurable,
    MeasurableEquiv.map_map_symm (localChart F r p).toHomeomorph.toMeasurableEquiv⟩

/-- `GL_{r+1}(O_p)` has mass one for `localHaar`. -/
theorem localHaar_integralOpenSubgroup :
    localHaar F r p ((integralOpenSubgroup F r p : OpenSubgroup _) : Set _) = 1 := by
  have hpre : (localChart F r p : _ → FiniteLocalGL F (r + 1) p) ⁻¹'
      (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r :
        Set (FiniteLocalGL F (r + 1) p)) =
      ((integralOpenSubgroup F r p : OpenSubgroup _) : Set _) := by
    ext g
    exact (mem_glIntegralSubgroup_iff F r p g).symm
  rw [← hpre, (measurePreserving_localChart F r p).measure_preimage
    (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r).isOpen.measurableSet.nullMeasurableSet]
  exact Unramified.sphericalHaar_self (CompletionPadic.padicField p) r

/-- A corner character of a representation of the local points of `GL_{r+1}` at `p`, for
`GL_{r+1}(O_p)` and `localHaar`, gives a spherical Hecke character, in the sense of
`HasSphericalHeckeCharacterOn`, of the same representation read in the matrix model. -/
theorem hasSphericalHeckeCharacterOn_comp_symm {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (PlaceGroupPoints F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) (.inr p)) V)
    (W : Submodule ℂ V)
    (χ : Hecke.HeckeAlgebra.Corner (localHaar F r p) (integralOpenSubgroup F r p)
      (isCompact_integralOpenSubgroup F r p) →ₐ[ℂ] ℂ)
    (h : Hecke.HasCornerCharacterOn (localHaar F r p) (integralOpenSubgroup F r p)
      (isCompact_integralOpenSubgroup F r p) ρ W χ) :
    DiscreteHeckeIsolation.HasSphericalHeckeCharacterOn
      (ρ.comp (localChart F r p).symm.toMonoidHom) W
      (χ.comp (Hecke.cornerCoordinateEquiv (localChart F r p) (localHaar F r p)
        (Unramified.sphericalHaar (CompletionPadic.padicField p) r)
        (integralOpenSubgroup F r p)
        (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r)
        (isCompact_integralOpenSubgroup F r p)
        (Unramified.sphericalOpenSubgroup_isCompact (CompletionPadic.padicField p) r)
        (fun g => (mem_glIntegralSubgroup_iff F r p g).symm)
        (measurePreserving_localChart F r p)).toAlgHom) :=
  Hecke.HasCornerCharacterOn.comp_symm (localChart F r p) (localHaar F r p)
    (Unramified.sphericalHaar (CompletionPadic.padicField p) r)
    (measurePreserving_localChart F r p) (integralOpenSubgroup F r p)
    (isCompact_integralOpenSubgroup F r p)
    (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r)
    (Unramified.sphericalOpenSubgroup_isCompact (CompletionPadic.padicField p) r)
    (mem_glIntegralSubgroup_iff F r p) h

end Measure

end Langlands.Automorphic.GeneralLinearLocalChart
