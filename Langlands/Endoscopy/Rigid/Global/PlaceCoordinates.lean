import Langlands.Endoscopy.Rigid.Global.DualDiagonal
import Langlands.Endoscopy.Rigid.Global.ModelDescent

/-! # Local refined centers in the coordinates of a single global torus -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.PlusDescent

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Stabilization.Elliptic Galois

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

variable {F : Type} [Field F] [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))
  {X : ReductiveObject F} (h : X.IsValid (AlgebraicClosure F)) (a : CompatibleChoices X.q)
  (v : Place F)

local notation "K" => AlgebraicClosure F
local notation "C" => reductiveCoefficients h
local notation "hv" => completedReductivePair_valid X v h
local notation "P" => project K h.reductive a.source
local notation "Q" => project K h.reductive_bar a.target
local notation "qπ" => fundamentalGroupMap F K X.G X.Gbar h.reductive h.reductive_bar X.q
local notation "e" => completedReductivePlus ιF h a v

/-- From the global quotient torus to the local plus lattice. -/
def placeProject : a.target.lattice K →ₗ[ℤ] YbarPlusRed hv :=
  (e).toLinearMap.comp (((C).augmentationAt ((absoluteSystem ιF).dot v)).mkQ.comp Q)

theorem placeProject_surjective : Function.Surjective (placeProject ιF h a v) :=
  (e).surjective.comp (((C).augmentationAt ((absoluteSystem ιF).dot v)).mkQ_surjective.comp (project_surjective _ _))

/-- Local plus characters evaluated in global quotient torus coordinates. -/
def placeCoordinates (s : ReductiveDualPlus hv) : TorusDualPoints a.target :=
  s.comp (placeProject ιF h a v).toAddMonoidHom.toMultiplicative

theorem placeCoordinates_injective : Function.Injective (placeCoordinates ιF h a v) := by
  intro s t he
  apply MonoidHom.ext
  intro x
  obtain ⟨y, hy⟩ := placeProject_surjective ιF h a v x.toAdd
  change s (ofAdd x.toAdd) = t (ofAdd x.toAdd)
  rw [← hy]
  exact DFunLike.congr_fun he (ofAdd y)

theorem placeCoordinates_diagonal (s : ReductiveDualPlus h) :
    placeCoordinates ιF h a v (diagonalPlus ιF h a v s) = modelCoordinates h a s := by
  apply MonoidHom.ext
  intro x
  change s (ofAdd (plusProjection ιF h a v (e (((C).augmentationAt ((absoluteSystem ιF).dot v)).mkQ (Q x.toAdd))))) = _
  rw [completedReductivePlus_mk, plusProjection_mk]
  rfl

variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (m : DualModel F X.G L)

/-- Only invariance of the restriction under the decomposition group is
needed for descent to the local plus center. -/
theorem existsUnique_place (t : TorusDualPoints a.target)
    (hc : ∀ g ∈ L.dual, ordinaryPoint a m t * g = g * ordinaryPoint a m t)
    (hfixed : ∀ (σ : Gal(AlgebraicClosure (Completion v)/Completion v)) (x : a.source.lattice K),
      t (ofAdd (latticeMap a.torusMap (torusAction a.source (decomp ιF v σ) x))) =
        t (ofAdd (latticeMap a.torusMap x))) :
    ∃! s : ReductiveDualPlus hv, placeCoordinates ιF h a v s = t := by
  let f := (MonoidHom.toAdditiveRight t).toIntLinearMap
  have hk : a.target.corootImage K ≤ LinearMap.ker f := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := lift_coroot h a x hx
    exact congrArg Additive.ofMul (trivial_coroot a m
      (t.comp (latticeMap («K» := K) a.torusMap).toAddMonoidHom.toMultiplicative) hc y hy)
  let c := chosenChoice F X.Gbar h.reductive_bar
  let d := ((a.target.corootImage K).liftQ f hk).comp (changePresentation K a.target c).symm.toLinearMap
  have hd (x : a.target.lattice K) : d (Q x) = Additive.ofMul (t (ofAdd x)) := by
    change ((a.target.corootImage K).liftQ f hk)
      ((changePresentation K a.target c).symm (changePresentation K a.target c
        (a.target.projection K x))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have ha : (C).augmentationAt ((absoluteSystem ιF).dot v) ≤ LinearMap.ker d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, y, hσ, hy, rfl⟩
    obtain ⟨τ, rfl⟩ := (absoluteSystem_stabilizer ιF v σ).mp hσ
    obtain ⟨u, rfl⟩ := hy
    obtain ⟨x, rfl⟩ := project_surjective h.reductive a.source u
    let γ := decomp ιF v τ
    have hg : fundamentalGroupGalois F X.Gbar K h.reductive_bar γ (qπ (P x)) =
        qπ (fundamentalGroupGalois F X.G K h.reductive γ (P x)) :=
      ((algebraicFundamentalGroupMap F K X.G X.Gbar h.reductive h.reductive_bar
        (chosenChoice F X.G h.reductive) c X.q).2.2.1 γ (P x)).symm
    have hx : fundamentalGroupGalois F X.G K h.reductive γ (P x) = P (torusAction a.source γ x) := by
      unfold project
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [← Choice.galoisRepresentation_projection, changePresentation_action]
    change d (fundamentalGroupGalois F X.Gbar K h.reductive_bar γ (qπ (P x)) - qπ (P x)) = 0
    rw [hg, hx, map_sub, ← project_map h a, ← project_map h a, hd, hd, hfixed τ x, sub_self]
  let l := (((C).augmentationAt ((absoluteSystem ιF).dot v)).liftQ d ha).comp (e).symm.toLinearMap
  let s : ReductiveDualPlus hv := MonoidHom.toAdditiveRight.symm l.toAddMonoidHom
  have hs : placeCoordinates ιF h a v s = t := by
    apply MonoidHom.ext
    intro x
    change Additive.toMul ((((C).augmentationAt ((absoluteSystem ιF).dot v)).liftQ d ha) ((e).symm (e (((C).augmentationAt ((absoluteSystem ιF).dot v)).mkQ (Q x.toAdd))))) = t x
    rw [LinearEquiv.symm_apply_apply]
    exact congrArg Additive.toMul (hd x.toAdd)
  exact ⟨s, hs, fun s' hs' => placeCoordinates_injective ιF h a v (hs'.trans hs.symm)⟩

end Langlands.Endoscopy.Rigid.Global.PlusDescent
