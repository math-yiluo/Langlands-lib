import Langlands.Endoscopy.Weighted.FacetSplitChart
import Langlands.Geometry.Building.KPZeroDatumConstruction
import Langlands.GroupScheme.Rational.RootFixedTorusSplitting
import Langlands.GroupScheme.Rational.TorusQuotientKernelSplitDomination
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof
import Langlands.GroupScheme.Torus.LatticeBaseInvariants
import Langlands.GroupScheme.Torus.MultiplicativeTypeGaloisFullFaithfulnessProof
import Langlands.GroupScheme.Torus.SplitPartGaloisCharacter

/-! # Realizing a subgroup of geometric characters as the kernel of restriction -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet.SplitChart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard

universe i x y r

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 240000

variable {D : BasedDatum.{i,x,y}} {W : Set D.I} {k : Type r} [Field k]

local notation "K" => AlgebraicClosure k
local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap k K)

/-- The trivial action on the full datum of a split chart makes its torus split over `k`. -/
theorem isSplitTorus (M : SplitChart W k) : IsSplitTorus M.p.torus.toGrp := by
  let T := M.p.torus
  have hT : IsTorus T.toGrp := ⟨K, inferInstance, inferInstance, M.p.isSplitTorus⟩
  obtain ⟨L, hfin, hgal, hL⟩ :=
    Geometry.Building.exists_finiteGaloisSplittingField_inside K T.toGrp hT
  apply IsSplitTorus.of_galoisFixedCharacters (k := k) (L := L) hL
  intro σ χ
  obtain ⟨τ, hτ⟩ := (AlgEquiv.restrictNormalHom_surjective K :
    Function.Surjective (AlgEquiv.restrictNormalHom (F := k) (K₁ := K) L)) σ
  have hr : τ.restrictNormal L = σ := hτ
  have hinj : Function.Injective (fun ψ : characterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj T) =>
      (characterTowerEquiv k L K T).symm (characterLattice.baseChange (algebraBaseMap L K)
        ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj T) ψ)) :=
    (characterTowerEquiv k L K T).symm.injective.comp
      (hL.characterLattice_baseChange_bijective (algebraBaseMap L K) _).injective
  apply hinj
  have e := characterLattice.towerExtension_restrictNormal (k := k) («K» := L) (E := K) τ χ
  rw [hr] at e
  simp only
  rw [e]
  have hfix (ψ : characterLattice M.p.toSplitPinning.torus) :
      characterLattice.galoisRepresentation k K T τ ψ = ψ := by
    have he := StarActionIndependence.galoisAction_weightMap_apply M.p τ ψ
    rw [M.split] at he
    exact he.symm
  exact hfix _

/-- The character homomorphism given by geometric base change, quotient by `L`,
and evaluation on the diagonalizable group attached to that quotient. -/
def quotientCharacterMap (M : SplitChart W k)
    (L : AddSubgroup (characterLattice M.p.toSplitPinning.torus)) :
    characterLattice M.p.torus →+ characterLattice (Diagonalizable.groupScheme
      (CommRingCat.of k) (characterLattice M.p.toSplitPinning.torus ⧸ L)) :=
  (DiagonalizableCharacter.evalCharacterEquiv k _).toAddMonoidHom.comp
    ((QuotientAddGroup.mk' L).comp
      (characterLattice.baseChange (algebraBaseMap k K) M.p.torus))

/-- Restriction to a diagonalizable group over `k` kills exactly the prescribed subgroup
of geometric characters. The quotient indexing the source can have torsion. -/
theorem exists_diagonalizable (M : SplitChart W k)
    (L : AddSubgroup (characterLattice M.p.toSplitPinning.torus)) :
    ∃ (Q : Type r) (_ : AddCommGroup Q) (_ : AddGroup.FG Q)
      (f : Diagonalizable.groupScheme (CommRingCat.of k) Q ⟶ M.p.torus),
      ∀ χ : characterLattice M.p.toSplitPinning.torus, (BC).map f ≫ χ = 0 ↔ χ ∈ L := by
  let Q := characterLattice M.p.toSplitPinning.torus ⧸ L
  let q := QuotientAddGroup.mk' L
  let N := Diagonalizable.groupScheme (CommRingCat.of k) Q
  let e := DiagonalizableCharacter.evalCharacterEquiv k Q
  let b := characterLattice.baseChange (algebraBaseMap k K) M.p.torus
  have hT := M.isSplitTorus
  have := Diagonalizable.splitTorusCharacterLattice_fg M.p.toSplitPinning.torus M.p.isSplitTorus
  have hQ : AddGroup.FG Q := AddGroup.fg_of_surjective (f := q) (QuotientAddGroup.mk'_surjective L)
  obtain ⟨f, hf⟩ := MultiplicativeTypeGaloisFullFaithfulness.exists_hom_of_characterMap
    (Iso.refl N) (CommGroupScheme.isoOfGroupIso
      (Diagonalizable.splitTorusDiagonalizableIso M.p.torus hT)) (M.quotientCharacterMap L)
  refine ⟨Q, inferInstance, hQ, f, ?_⟩
  intro χ
  obtain ⟨ψ, rfl⟩ := (hT.characterLattice_baseChange_bijective (algebraBaseMap k K)
    M.p.torus).surjective χ
  rw [← characterLattice.baseChange_precomp, hf,
    map_eq_zero_iff _ (characterLattice.algebraBaseChange_injective k K N)]
  change e (q (b ψ)) = 0 ↔ b ψ ∈ L
  rw [map_eq_zero_iff _ e.injective]
  exact QuotientAddGroup.eq_zero_iff _

end Langlands.Endoscopy.Weighted.Facet.SplitChart
