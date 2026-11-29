import Langlands.GroupScheme.SimplyConnected.MiddleExteriorIntertwiner
import Langlands.GroupScheme.SimplyConnected.SpecialLinearTitsCocyclePresentationWeights
import Langlands.GroupScheme.SimplyConnected.TypeD4CentralCharacters
import Langlands.GroupScheme.Reductive.SpecialLinearExteriorWeights
import Langlands.GroupScheme.Reductive.GaloisPinningIso
import Langlands.GroupScheme.Rational.BasedFundamentalWeightTransport

/-! # Numbered fundamental weights in the exterior representations of a split chart -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.SpecialLinearTitsCocycle

open MatrixRepresentation

local instance exteriorBaseChangeAffine (K L : Type u) [Field K] [Field L] [Algebra K L]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap K L)).obj G).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap K L)))

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d : TitsIndexData G} {n : ℕ} {e : d.Vertex ≃ Fin n}
  (p : Presentation d e)

local notation "q" => p.stage.toSplitPinning
local notation "c" => p.coordinate
local notation "f" => p.coordinate.pinningIso

private abbrev coordPinning :=
  coordinatePinning n p.coordinate.rootDatum p.coordinate.isRootDatum
    p.coordinate.isReduced p.coordinate.base

local notation "p_coord" => coordPinning p

private theorem stageCorootSpan (hsc : IsSimplyConnected G) : (q).rootDatum.corootSpan ℤ = ⊤ :=
  Langlands.LinearAlgebra.SimplyConnectedRootDatum.corootSpan_eq_top_of_equiv
    (RootPairing.Equiv.symm _ _ p.rootEquiv) (d.pinning_corootSpan_eq_top hsc)

/-- The numbered integral fundamental character in the finite-stage pinning. -/
def Presentation.stageFundamentalCharacter (hsc : IsSimplyConnected G) (a : Fin n) :
    characterLattice (q).torus :=
  Langlands.RootDatum.fundamentalWeightBasis (q).rootDatum (q).base
    (stageCorootSpan p hsc) (p.numbering.symm a)

/-- The finite-stage fundamental character has the corresponding absolute number. -/
theorem Presentation.stageFundamentalCharacter_weightMap (hsc : IsSimplyConnected G) (a : Fin n) :
    p.rootEquiv.weightMap (p.stageFundamentalCharacter hsc a) =
      d.absoluteFundamentalCharacter hsc (e.symm a) := by
  classical
  let F := Langlands.RootDatum.fundamentalWeightBasis d.pinning.rootDatum d.pinning.base
    (d.pinning_corootSpan_eq_top hsc)
  let s := p.rootEquiv.indexEquiv.subtypeEquiv p.base_iff
  have ha : s (p.numbering.symm a) = e.symm a := Subtype.ext (p.numbering_index a)
  change p.rootEquiv.weightEquiv (p.stageFundamentalCharacter hsc a) = F (e.symm a)
  rw [← ha]
  apply F.repr.injective
  ext v
  obtain ⟨b, rfl⟩ := s.surjective v
  simp only [F, Langlands.RootDatum.fundamentalWeightBasis_repr,
    Langlands.RootDatum.fundamentalWeightBasis_pairing]
  change d.pinning.toSplitPinning.rootDatum.coroot' (p.rootEquiv.indexEquiv b)
    (p.rootEquiv.weightEquiv (p.stageFundamentalCharacter hsc a)) = _
  rw [p.rootEquiv.coroot'_weightEquiv]
  change (q).rootDatum.toLinearMap
    (Langlands.RootDatum.fundamentalWeightBasis (q).rootDatum (q).base (stageCorootSpan p hsc)
      (p.numbering.symm a)) ((q).rootDatum.coroot (b : (q).rootIndex)) = _
  rw [Langlands.RootDatum.fundamentalWeightBasis_pairing, if_congr s.apply_eq_iff_eq rfl rfl]

private def coordinateRootEquiv : RootPairing.Equiv (q).rootDatum (p_coord).rootDatum :=
  rootDatumEquivOfTorusCompatibleIso (p_coord).isConnectedReductive (q).isConnectedReductive
    (p_coord).isSplitTorus (q).isSplitTorus (p_coord).isMaximalTorus (q).isMaximalTorus
    (f).groupIso (f).torusIso (f).square (p_coord).isRootDatum (q).isRootDatum

private theorem coordinateRootEquiv_weightMap (χ : characterLattice (q).torus) :
    (coordinateRootEquiv p).weightMap χ = (characterLattice.congr (f).torusIso).symm χ :=
  rootDatumEquivOfTorusCompatibleIso_weightMap (p_coord).isConnectedReductive (q).isConnectedReductive
    (p_coord).isSplitTorus (q).isSplitTorus (p_coord).isMaximalTorus (q).isMaximalTorus
    (f).groupIso (f).torusIso (f).square (p_coord).isRootDatum (q).isRootDatum χ

private theorem coordinateRootEquiv_index (j : (q).rootIndex) :
    (coordinateRootEquiv p).indexEquiv j = (f).indexEquiv.symm j := by
  have h := congrArg (characterLattice.congr (f).torusIso).symm
    ((f).root_eq ((f).indexEquiv.symm j))
  rw [AddEquiv.symm_apply_apply, Equiv.apply_symm_apply] at h
  apply (p_coord).rootDatum.root.injective
  exact (RootPairing.Hom.root_weightMap_apply _ _ j (coordinateRootEquiv p).toHom).symm.trans
    ((coordinateRootEquiv_weightMap p _).trans h.symm)

private theorem coordinateRootEquiv_base_iff (j : (q).rootIndex) :
    j ∈ (q).base.support ↔ (coordinateRootEquiv p).indexEquiv j ∈ (p_coord).base.support := by
  rw [coordinateRootEquiv_index]
  simpa only [Equiv.apply_symm_apply] using ((f).simple_iff ((f).indexEquiv.symm j)).symm

private theorem inclusion_comp_groupIso_inv :
    (q).inclusion ≫ (f).groupIso.inv = CommGroupScheme.groupHom (f).torusIso.inv ≫ (p_coord).inclusion := by
  rw [← cancel_mono (f).groupIso.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, (f).square, ← Category.assoc]
  change (q).inclusion = CommGroupScheme.groupHom ((f).torusIso.inv ≫ (f).torusIso.hom) ≫ (q).inclusion
  rw [Iso.inv_hom_id]
  exact (Category.id_comp _).symm

private theorem exteriorOnChart_eq_coordinate_restrict (j : ℕ) :
    exteriorOnChart p.localIso j =
      (SpecialLinear.FinSucc.exteriorColumnRepresentation n j p.L).restrict (f).groupIso.inv := by
  rw [exteriorOnChart, p.localIso_toBaseChangeIso, Presentation.baseChangeIso, Iso.trans_inv,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- The finite numbered chart has the indicated fundamental weight with multiplicity one.
Every weight of the exterior representation lies below it in the positive-root order. -/
theorem Presentation.exteriorOnChart_fundamentalWeight (hsc : IsSimplyConnected G) (a : Fin n) :
    let lam := p.stageFundamentalCharacter hsc a
    let ρ := exteriorOnChart p.localIso (a.val + 1)
    Module.finrank p.L ((q).representationWeightSpace ρ lam) = 1 ∧
      ∀ mu, (q).representationWeightSpace ρ mu ≠ ⊥ → lam - mu ∈ (q).positiveRootMonoid := by
  classical
  let R := coordinateRootEquiv p
  let hb := coordinateRootEquiv_base_iff p
  have hq := stageCorootSpan p hsc
  have hp : (p_coord).rootDatum.corootSpan ℤ = ⊤ :=
    Langlands.LinearAlgebra.SimplyConnectedRootDatum.corootSpan_eq_top_of_equiv R hq
  have hi : R.indexEquiv.subtypeEquiv hb (p.numbering.symm a) = (c).numbering.symm a := by
    apply Subtype.ext
    change R.indexEquiv (p.numbering.symm a).val = ((c).numbering.symm a).val
    apply (f).indexEquiv.injective
    exact (congrArg (f).indexEquiv (coordinateRootEquiv_index p _)).trans
      (((f).indexEquiv.apply_symm_apply _).trans
        ((congrArg (fun a : Fin n => (p.numbering.symm a).val)
          ((c).numbering.apply_symm_apply a)).symm.trans
            ((c).index_eq ((c).numbering.symm a)).symm))
  have hweight := (q).weightEquiv_fundamentalWeightBasis p_coord R hb hq hp (p.numbering.symm a)
  rw [hi] at hweight
  have hspace (mu : characterLattice (q).torus) :
      (q).representationWeightSpace (exteriorOnChart p.localIso (a.val + 1)) mu =
        (p_coord).representationWeightSpace
          (SpecialLinear.FinSucc.exteriorColumnRepresentation n (a.val + 1) p.L)
          (R.weightMap mu) := by
    rw [exteriorOnChart_eq_coordinate_restrict]
    exact SplitPinning.representationWeightSpace_restrict_iso_weightMap
      (f).groupIso.symm (f).torusIso.symm (inclusion_comp_groupIso_inv p) R
      (coordinateRootEquiv_weightMap p) _ mu
  have h := SpecialLinear.FinSucc.exteriorColumn_fundamentalWeight (c).isRootDatum (c).isReduced
    (c).base (c).numbering (c).root_eq hp a
  dsimp only at h ⊢
  constructor
  · rw [hspace]
    exact (congrArg (fun χ => Module.finrank p.L
      ((p_coord).representationWeightSpace _ χ)) hweight).trans h.1
  · intro mu hmu
    rw [hspace] at hmu
    apply (SplitPinning.weightMap_mem_positiveRootMonoid_iff R hb _).mp
    rw [map_sub]
    exact hweight.symm ▸ h.2 _ hmu

end Langlands.GroupScheme.SpecialLinearTitsCocycle
