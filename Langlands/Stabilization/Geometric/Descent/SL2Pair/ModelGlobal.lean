import Langlands.Stabilization.Geometric.Descent.SL2Pair.ModelComponent
import Langlands.Stabilization.Geometric.Descent.SL2Pair.Global
import Langlands.Stabilization.Geometric.Descent.CentralizerProduct

/-! # Global K-group and induced levels for the quarter-turn centralizer -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison Langlands.Global

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

open SingleComponent

set_option backward.isDefEq.respectTransparency false

attribute [local instance 2000] AtPlace.algebra

variable (hc : CentralizerStatement)

/-- The local groups of the centralizer model. -/
abbrev modelLocal (v : Place ℚ) := modelAt hc (AtPlace ℚ v)

/-- The inclusion at a place with respect to the two chosen localizations. -/
def modelLocalMap := localMap (C := modelComponent hc) (D := component ℚ)
  (B := modelLocal hc) (E := localComponent ℚ)
  (fun v => modelLocalization hc (AtPlace ℚ v))
  (fun v => componentLocalization ℚ (AtPlace ℚ v)) (modelι ℚ)

/-- Intersection with the ambient split level at the identity conjugator. -/
def modelLevel (v : FinitePlace ℚ) : Subgroup (modelLocal hc (.inr v)).points :=
  (localLevel ℚ v).comap (modelLocalMap hc (.inr v))

theorem modelLevel_compactOpen (v : FinitePlace ℚ) :
    letI := (modelLocal hc (.inr v)).pointTopology
    IsCompact (modelLevel hc v : Set (modelLocal hc (.inr v)).points) ∧
      IsOpen (modelLevel hc v : Set (modelLocal hc (.inr v)).points) := by
  let l := modelLocalization hc (AtPlace ℚ (.inr v))
  let m := componentLocalization ℚ (AtPlace ℚ (.inr v))
  have hm := represents_precomp_iso (m.centralizer_represents (c ℚ) hc.2.2.2.1) l.iso.symm
  exact Component.centralizer_compactOpen (C := modelLocal hc (.inr v))
    (D := localComponent ℚ (.inr v)) hm _ (localLevel_compactOpen ℚ v)

theorem modelLevel_restricted (hr : RestrictedProductStatement.{0})
    (a : ∀ v, (modelLocal hc v).points) :
    (∃ z : AdelicGroupPoints ℚ (model ℚ), ∀ v,
      (modelLocalization hc (AtPlace ℚ v)).atPlace (v := v) z = a v) ↔
      ∀ᶠ v : FinitePlace ℚ in Filter.cofinite, a (.inr v) ∈ modelLevel hc v :=
  centralizer_restricted (C := modelComponent hc) (D := component ℚ)
    (B := modelLocal hc) (E := localComponent ℚ) (x := c ℚ) (f := modelι ℚ)
    (fun v => modelLocalization hc (AtPlace ℚ v))
    (fun v => componentLocalization ℚ (AtPlace ℚ v)) hc.2.2.2.1
    (localLevel ℚ) (localLevel_restricted ℚ hr) a

variable (h : Hilbert90Statement.{0}) (hr : RestrictedProductStatement.{0})

/-- The one-component global K-group of the centralizer with the induced levels. -/
def modelGlobal : GlobalKGroup ℚ :=
  SingleComponent.global (C := modelComponent hc) (D := modelLocal hc)
    (modelComponent_trivialImage hc h) (fun v => modelAt_trivialImage hc (AtPlace ℚ v) h)
    (fun v => ClosureMap.ofAlgebra ℚ (AtPlace ℚ v)) (fun v => modelLocalization hc (AtPlace ℚ v))
    (modelLevel hc) (modelLevel_compactOpen hc) (modelLevel_restricted hc hr)

/-- Identification with the unique component, for transporting the shear. -/
def modelGlobalIso : model ℚ ≅ ((modelGlobal hc h hr).component ()).G := Iso.refl _

theorem modelGlobal_single : Subsingleton (modelGlobal hc h hr).Index :=
  inferInstanceAs (Subsingleton Unit)

theorem modelLocalMap_coeff (v : FinitePlace ℚ)
    (a : PlaceGroupPoints ℚ (model ℚ) (.inr v)) :
    modelLocalMap hc (.inr v) ((baseChangeCoeffEquiv ℚ (AtPlace ℚ (.inr v)) (model ℚ)).symm a) =
      placeComparison ℚ (.inr v)
        (affinePointsTarget (model ℚ) (modelι ℚ) (placeCompletion ℚ (.inr v)) a) := by
  let K := AtPlace ℚ (.inr v)
  let e := baseChangeCoeffEquiv ℚ K (model ℚ)
  let d := baseChangeCoeffEquiv ℚ K (group ℚ)
  let f := (GroupScheme.baseChange (algebraBaseMap ℚ K)).map (modelι ℚ)
  have he : rationalPoints.map f (e.symm a) =
      d.symm (affinePointsTarget (model ℚ) (modelι ℚ) (CommAlgCat.of ℚ K) a) := by
    apply d.injective
    rw [MulEquiv.apply_symm_apply]
    exact (baseChangeCoeffEquiv_map ℚ K (modelι ℚ) (e.symm a)).trans
      (congrArg _ (e.apply_symm_apply a))
  change rationalPoints.map (𝟙 _ ≫ f ≫ (changeIso ℚ K).hom) (e.symm a) = _
  rw [Category.id_comp, rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc]
  exact congrArg (fun y => y ≫ (changeIso ℚ K).hom.hom.hom) he

variable (hG : IsConnectedReductive (group ℚ))

/-- Compare points of the canonical descendant with the chosen local component. -/
def descendantComparison (v : FinitePlace ℚ) :
    PlaceGroupPoints ℚ (descendant hG (c ℚ) (𝟙 _)) (.inr v) ≃*
      (modelLocal hc (.inr v)).points :=
  (isoPointsEquiv
    (ConnectedCentralizer.descendantIso hG (c ℚ) hc.2.2.2.1 (hc.2.2.2.2.2 hG).1)
    ((algSpec (CommRingCat.of ℚ)).obj (op (placeCompletion ℚ (.inr v))))).trans
    (baseChangeCoeffEquiv ℚ (AtPlace ℚ (.inr v)) (model ℚ)).symm

theorem descendantComparison_mem (v : FinitePlace ℚ)
    (a : PlaceGroupPoints ℚ (descendant hG (c ℚ) (𝟙 _)) (.inr v)) :
    descendantComparison hc hG v a ∈ (modelGlobal hc h hr).integral v () ↔
      a ∈ descendantLevels hG (c ℚ) (𝟙 _) (splitLevels ℚ) 1 (.inr v) := by
  change modelLocalMap hc (.inr v) (descendantComparison hc hG v a) ∈ localLevel ℚ v ↔ _
  rw [descendantComparison, MulEquiv.trans_apply]
  erw [modelLocalMap_coeff hc v]
  refine (placeComparison_mem ℚ v _).trans ?_
  rw [mem_descendantLevels, map_one, inv_one, one_mul, mul_one]
  simp only [affinePointsTarget_apply, isoPointsEquiv_apply, Category.assoc,
    ← Grp.comp_hom_hom, ConnectedCentralizer.descendantIso_hom_comp]

end Langlands.Stabilization.Geometric.Descent.SL2Pair
