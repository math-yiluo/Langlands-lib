import Langlands.BaseChange.Unitary.SimilitudeGlobalDatum
import Langlands.Global.FiniteWeilPointComparison
import Langlands.TraceFormula.LocalTensorRationalDensity

/-! # Weak approximation for the restricted group in the similitude comparison -/

open AlgebraicGeometry CategoryTheory NumberField Topology
open _root_.Algebra
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.Global.AdelicWeilRestriction Langlands.GroupScheme
open scoped CategoryTheory.MonObj

open private upperPlaceLabel_injective from Langlands.TraceFormula.LocalTensorRationalDensity

namespace Langlands.BaseChange.Unitary

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

/-- The upper places over a finite set of base places, without repetition. -/
def upperFinitePlaceEmbedding (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L]
    [Algebra k L] (S : Finset (Langlands.Global.FinitePlace k)) :
    (Σ v : S, FinitePlacesAbove L v.val) ↪ Langlands.Global.FinitePlace L :=
  ⟨fun j => j.2.val, upperPlaceLabel_injective k L S⟩

/-- Weak approximation on the original group implies weak approximation
on its Weil restriction for finite-place points. -/
theorem finitePointWeakApproximation_weilRestriction
    (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
    (G : GroupScheme (Spec (CommRingCat.of L))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (h : HasFinitePointWeakApproximation L G) :
    HasFinitePointWeakApproximation k (AffineWeil.groupScheme k L G) := by
  intro S
  classical
  let R := AffineWeil.groupScheme k L G
  let J := Σ v : S, FinitePlacesAbove L v.val
  let : Fintype J := Fintype.ofFinite J
  let label : J ↪ Langlands.Global.FinitePlace L :=
    upperFinitePlaceEmbedding k L S
  let W := Finset.univ.map label
  let idx : J ≃ W := Equiv.ofBijective
    (fun j => ⟨label j, Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h' => label.injective (congrArg Subtype.val h'), by
      rintro ⟨w, hw⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hw
      exact ⟨j, Subtype.ext hj⟩⟩
  let C (w : Langlands.Global.FinitePlace L) := PlaceGroupPoints L G (.inr w)
  let reindex := (Homeomorph.piCongrLeft (Y := fun w : W => C w.val) idx).symm
  let loc (w : Langlands.Global.FinitePlace L) (g : RationalGroupPoints L G) : C w :=
    atFinitePlace L G w (rational L G g)
  have hFlat : DenseRange (fun g : RationalGroupPoints L G => fun j : J => loc (label j) g) :=
    reindex.surjective.denseRange.comp (h W) reindex.continuous
  let regroup (x : ∀ j : J, C (label j)) : ∀ v : S, ∀ w : FinitePlacesAbove L v.val, C w.val :=
    fun v w => x ⟨v, w⟩
  have hregroup : Function.Surjective regroup := fun x => ⟨fun j => x j.1 j.2, rfl⟩
  have hc : Continuous regroup :=
    continuous_pi fun v => continuous_pi fun q => continuous_apply (⟨v, q⟩ : J)
  have hGrouped : DenseRange (fun g : RationalGroupPoints L G => fun v : S =>
      fun w : FinitePlacesAbove L v.val => loc w.val g) :=
    hregroup.denseRange.comp hFlat hc
  let e := rationalPointsEquiv k L G
  let t (g : RationalGroupPoints L G) (v : S) (w : FinitePlacesAbove L v.val) := loc w.val g
  have hDense : DenseRange (t ∘ e) := by
    rw [DenseRange, Set.range_comp, e.surjective.range_eq, Set.image_univ]
    exact hGrouped
  let chart := Homeomorph.piCongrRight fun v : S =>
    (finitePlacePointsHomeomorph k L v.val G).toHomeomorph
  let locR (g : RationalGroupPoints k R) (v : S) : PlaceGroupPoints k R (.inr v.val) :=
    atPlace k R (.inr v.val) (rational k R g)
  change DenseRange locR
  have hl : locR = chart.symm ∘ (t ∘ e) := by
    funext g
    apply chart.injective
    rw [Function.comp_apply, chart.apply_symm_apply]
    funext v w
    exact finitePlacePointsHomeomorph_rational k L v.val G g w
  rw [hl]
  exact chart.symm.surjective.denseRange.comp hDense chart.symm.continuous

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}

/-- The upper rational similitudes approximate prescribed finite-place
points in the actual restricted group. -/
theorem SimilitudeStableBaseChangeGlobalDatum.restrictedWeakApproximation
    (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l) :
    HasFinitePointWeakApproximation k (restrictedSimilitudeGroup D.basis D.involution.involution L) :=
  finitePointWeakApproximation_weilRestriction k L _ D.extendedWeakApproximation

end

end Langlands.BaseChange.Unitary
