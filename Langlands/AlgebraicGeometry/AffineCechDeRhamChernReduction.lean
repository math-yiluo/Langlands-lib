import Langlands.AlgebraicGeometry.AffineDeRhamFramePullback
import Langlands.AlgebraicGeometry.AffineCechDeRhamSquareZeroChern
import Langlands.AlgebraicGeometry.AffineCechDeRhamInfinitesimalMorphism
import Langlands.AlgebraicGeometry.Picard.NilpotentUnitReduction

/-! # Corrected Chern pullback from an isomorphism on the reduction -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_apply)
open Langlands.Cohomology

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} {V : Scheme.AffineOpenCover.{u} Y}
  [Smooth g] [IsSeparated f] (I : Ideal R) (hI : I * I = ⊥)
  (m : quotientReduction f I ⟶ Y)
  (hm : m ≫ g = quotientReductionMap f I ≫ f)
  (β : U.I₀ → V.I₀)
  (hβ : ∀ i, quotientReductionMap f I ⁻¹ᵁ coverOpens U i ≤ m ⁻¹ᵁ coverOpens V (β i))
  {LX : LineBundle X} {LY : LineBundle Y}
  (α : (Scheme.Modules.pullback (quotientReductionMap f I)).obj LX.obj ≅
    (Scheme.Modules.pullback m).obj LY.obj)
  (eX : CoverTrivialization U LX) (eY : CoverTrivialization V LY)

local notation "r" => quotientReductionMap f I

omit [IsSeparated f] in
include hI in
private lemma reductionUnits_surjective (W : X.Opens) (hW : IsAffineOpen W) :
    Function.Surjective (Units.map ((r).appLE W (r ⁻¹ᵁ W) le_rfl).hom.toMonoidHom) := by
  obtain ⟨hs, hk⟩ := quotientReductionMap_appLE f I W hW
  apply NilpotentUnitReduction.unitsMap_surjective _ hs
  refine ⟨2, ?_⟩
  rw [hk]
  change (I.map (Scheme.TwoAffineOpenCover.algebraOfHom f W).algebraMap) ^ 2 = ⊥
  rw [pow_two, ← Ideal.map_mul, hI, Ideal.map_bot]

private abbrev reducedTargetFrame (i : U.I₀) :=
  (eY (β i)).pullbackOn m (hβ i)

private def prescribedFrame (i : U.I₀) :
    LocalFrame ((LineBundle.pullback r).obj LX) (r ⁻¹ᵁ coverOpens U i) :=
  (reducedTargetFrame I m β hβ eY i).mapIso α.symm

private abbrev cPullbacks : LocalPullbacks (f := f) (g := g) I β :=
  localPullbacksOfReduction (U := U) (V := V) f I hI m hm β hβ

include α eX in
/-- If the two line bundles become isomorphic after pullback to the
reduction, the source frames can be rescaled to have congruent transitions. -/
theorem exists_congruentTransitions_of_pullbackIso :
    ∃ eX' : CoverTrivialization U LX, (cPullbacks I hI m hm β hβ).CongruentTransitions eX' eY := by
  have hLift (i : U.I₀) : ∃ a : Γ(X, coverOpens U i)ˣ,
      ((eX i).rescale a).pullbackOn r le_rfl = prescribedFrame I m β hβ α eY i := by
    apply (eX i).exists_rescale_pullbackOn_eq r le_rfl
    exact reductionUnits_surjective I hI (coverOpens U i)
      (AlgebraicGeometry.isAffineOpen_opensRange (U.f i))
  choose a ha using hLift
  let E : CoverTrivialization U LX := fun i => (eX i).rescale (a i)
  refine ⟨E, ?_⟩
  intro τ
  let W := inter (coverOpens U) τ
  let Z := inter (coverOpens V) (β ∘ τ)
  let W' := r ⁻¹ᵁ W
  have e : W' ≤ m ⁻¹ᵁ Z := by
    intro x hx
    exact (Cech.mem_inter (β ∘ τ) _).2 fun j =>
      hβ (τ j) ((Cech.mem_inter τ _).1 hx j)
  let h₁ (j : Fin 2) : W ≤ coverOpens U (τ j) := inter_le_apply τ j
  let h₂ (j : Fin 2) : Z ≤ coverOpens V (β (τ j)) := inter_le_apply (β ∘ τ) j
  let h' (j : Fin 2) : W' ≤ r ⁻¹ᵁ coverOpens U (τ j) := (r).preimage_mono (h₁ j)
  have hs := LocalFrame.transition_pullbackOn r (E (τ 0)) (E (τ 1))
    (h₁ 0) (h₁ 1) le_rfl le_rfl (h' 0) (h' 1) (le_rfl : W' ≤ r ⁻¹ᵁ W)
  have ht := LocalFrame.transition_pullbackOn m (eY (β (τ 0))) (eY (β (τ 1)))
    (h₂ 0) (h₂ 1) (hβ (τ 0)) (hβ (τ 1)) (h' 0) (h' 1) e
  have heq (i : U.I₀) : (E i).pullbackOn r le_rfl =
      prescribedFrame I m β hβ α eY i := ha i
  have htrans :
      Units.map ((r).appLE W W' le_rfl).hom.toMonoidHom (tupleTransition E E τ 0 1) =
        Units.map (m.appLE Z W' e).hom.toMonoidHom
          (tupleTransition eY eY (β ∘ τ) 0 1) := by
    refine hs.symm.trans (Eq.trans ?_ ht)
    rw [heq, heq, prescribedFrame, prescribedFrame]
    exact LocalFrame.transition_mapIso (M := (LineBundle.pullback r).obj LX)
      (reducedTargetFrame I m β hβ eY (τ 0)) (reducedTargetFrame I m β hβ eY (τ 1)) α.symm
      (h' 0) (h' 1)
  have hval := congrArg (fun u : Γ(quotientReduction f I, W')ˣ => u.val) htrans
  let red := ((r).appLE W W' le_rfl).hom
  let aX : tupleSections f U τ := (tupleTransition E E τ 0 1).val
  let aY : tupleSections g V (β ∘ τ) := (tupleTransition eY eY (β ∘ τ) 0 1).val
  change red aX = (m.appLE Z W' e).hom aY at hval
  rw [← localPullbacksOfReduction_reduce_sections f I hI m hm β hβ τ 0 aY e] at hval
  let x : Γ(X, W) := aX
  let y : Γ(X, W) := (cPullbacks I hI m hm β hβ).sections τ 0 aY
  have hzero : red (x - y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hval
  have hk := (quotientReductionMap_appLE f I W (isAffineOpen_inter f U τ)).2
  exact hk ▸ RingHom.mem_ker.mpr hzero

include α in
/-- Corrected pullback carries the first Chern class of the target line
bundle to that of the source line bundle if the reductions are identified. -/
theorem degreeTwoQuotientPullback_firstChern_of_pullbackIso :
    (cPullbacks I hI m hm β hβ).degreeTwoQuotientPullback hI
        ((D1 g V).range.mkQ (firstChernCocycle g V LY eY)) =
      (D1 f U).range.mkQ (firstChernCocycle f U LX eX) := by
  obtain ⟨E, hE⟩ := exists_congruentTransitions_of_pullbackIso I hI m hm β hβ α eX eY
  rw [LocalPullbacks.degreeTwoQuotientPullback_firstChern _ _ _ hI hE]
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact firstChernCocycle_sub_mem_range_D1 f eX E

end Langlands.AlgebraicGeometry.AffineCechDeRham
