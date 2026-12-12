import Langlands.BaseChange.Unitary.SimilitudeGlobalRealizationReductive
import Langlands.Global.AdelicNormOneCompactCover
import Langlands.Global.AdelicSplitCenterQuotient
import Langlands.Global.AdelicSpringerCentralCompactnessProof
import Langlands.GroupScheme.Rational.AffineWeilSplitRankProof
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Rational.CharacterRestrictionFiniteIndex
import Langlands.GroupScheme.Rational.CharacterRestrictionInjective
import Langlands.GroupScheme.Rational.SplitRankMaximality
import Langlands.GroupScheme.Rational.SplitRankReduction
import Langlands.GroupScheme.Reductive.AffineWeilConnectedReductive
import Langlands.GroupScheme.SplitComponent.SchemeBridge
import Langlands.Shimura.Unitary.DivisionSimilitudeSplitCentre

/-!
# Compact adelic similitude quotients

Division bounds the split rank by one. Finite separable Weil restriction preserves
the split rank, and the same scalar in every factor gives a central split subtorus.
The norm-one compact cover for these maximal split tori gives compactness of
the positive scalar quotients.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Global Langlands.Shimura
open Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

private theorem splitRank_similitude_le_one {k B : Type} [Field k] [Infinite k] [Ring B]
    [Nontrivial B] [Algebra k B] {d : ℕ} (b : Module.Basis (Fin d) k B)
    (s : AlgebraInvolution k B) (hdiv : ∀ x : B, x ≠ 0 → IsUnit x) :
    splitRank (globalSimilitudeGroup b s) ≤ 1 := by
  refine iSup_le fun I => iSup_le fun hI => iSup_le fun i => iSup_le fun hi => ?_
  let : Finite I := hI
  have hsplit : IsSplitTorus (splitTorus (Spec (CommRingCat.of k)) I) :=
    ⟨I, hI, ⟨Iso.refl _⟩⟩
  obtain ⟨p, hp⟩ := AlgebraInvolution.SchemeModel.exists_factor_scalarTorus b s hdiv hsplit i
  have hcard := card_le_card_of_split_factorization PUnit I
    (splitTorus.gmIso (Spec (CommRingCat.of k))) i hi _ p hp
  exact_mod_cast hcard.trans_eq (Nat.card_unique (α := PUnit))

set_option backward.isDefEq.respectTransparency false in
private theorem central_comp_weilUnit (k L : Type) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] {D G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffine D.X.left] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {f : D ⟶ G} (hf : IsCentral f) : IsCentral (f ≫ AffineWeil.unit k L G) := by
  let e := AffineCoordinates.groupSchemeIso D
  let H := AffineWeil.unitBaseChange k L G
  suffices IsCentral (e.hom ≫ f ≫ AffineWeil.unit k L G) by
    have h := this.comp e.inv
    rwa [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h
  rw [← SplitComponent.groupSchemeMap_natOfHom (AffineCoordinates.corepresentation D)
    (AffineWeil.corepresentableBy k L H) (e.hom ≫ f ≫ AffineWeil.unit k L G)]
  apply Corepresented.isCentral_groupSchemeMap
  intro A x y
  let p : D.affinePoints A :=
    (Corepresented.affinePointsEquiv _ (AffineCoordinates.corepresentation D) A).symm x ≫ e.hom.hom.hom
  change Commute (AffineWeil.pointsEquiv k L H A
    (G.affinePointsTarget (AffineWeil.unit k L G) A (D.affinePointsTarget f A p))) y
  rw [AffineWeil.unit_affinePoints]
  let c := affinePointsBaseChangeMulEquiv k L (L ⊗[k] A) G
  obtain ⟨z, rfl⟩ := c.surjective y
  let a : A ⟶ CommAlgCat.of k (L ⊗[k] A) := CommAlgCat.ofHom
    (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A)
  change Commute (c ((G.affinePointMap a).comp (D.affinePointsTarget f A) p)) (c z)
  rw [D.affinePointsTarget_naturality f a]
  exact (commute_of_mem_center (hf _ (D.affinePointMap a p)) z).map c.toMonoidHom

private theorem compact_positiveQuotient_of_splitRank_le_one {k : Type} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (hG : IsConnectedReductive G) (hrank : splitRank G ≤ 1)
    (hi : IsClosedSubgroup i) (hc : IsCentral i) :
    CompactSpace (PositiveRationalQuotient k G (Gm (Spec (CommRingCat.of k))) i) := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let e := splitTorus.gmIso (Spec (CommRingCat.of k))
  have hs : IsSplitSubtorus i := ⟨isSplitTorus_gm, hi⟩
  have hm : IsMaximalSplitTorus i :=
    hs.isMaximalSplitTorus_of_splitRank_le PUnit e (by simpa using hrank)
  have hsc : IsSplitComponent i :=
    ⟨⟨hs, hc⟩, fun T j hj f hf => hm.2 T j hj.1 f hf⟩
  have hinj := characterRestrict_injective_of_centralSplitTorusCharacter
    centralSplitTorusCharacter hG hsc
  let := hsc.finiteIndex_range_characterRestrict hG
  let : CompactSpace (NormOneRationalQuotient k G) :=
    HasCompactNormOneRationalCover.compactSpace
      (AdelicSiegelFactors.centralSplitCompactQuotient k G hG _ i hm hc)
  exact (positiveQuotientHomeomorph k G _ i hinj PUnit e hc).compactSpace

open AlgebraInvolution

variable {k L B : Type} [Field k] [NumberField k] [Ring B] [Nontrivial B] [Algebra k B]
  {d : ℕ} (b : Module.Basis (Fin d) k B) (s : AlgebraInvolution k B)

/-- Compactness of the positive scalar quotient of a division similitude group. -/
theorem compact_similitudeQuotient (hG : IsConnectedReductive (globalSimilitudeGroup b s))
    (hdiv : ∀ x : B, x ≠ 0 → IsUnit x) :
    CompactSpace (PositiveRationalQuotient k (globalSimilitudeGroup b s)
      (Gm (Spec (CommRingCat.of k))) (SchemeModel.scalarTorus b s)) :=
  compact_positiveQuotient_of_splitRank_le_one _ hG (splitRank_similitude_le_one b s hdiv)
    (SchemeModel.scalarTorus_isClosedSubgroup b s) (SchemeModel.scalarTorus_isCentral b s)

variable (L) [Field L] [Algebra k L] [FiniteDimensional k L]

/-- Compactness after finite separable scalar extension and Weil restriction, with the
diagonal scalar subtorus. -/
theorem compact_restrictedSimilitudeQuotient (hG : IsConnectedReductive (globalSimilitudeGroup b s))
    (hdiv : ∀ x : L ⊗[k] B, x ≠ 0 → IsUnit x) :
    CompactSpace (PositiveRationalQuotient k (restrictedSimilitudeGroup b s L)
      (Gm (Spec (CommRingCat.of k))) (restrictedScalarTorus b s L)) := by
  let G := globalSimilitudeGroup b s
  let H := extendedSimilitudeGroup b s L
  let W := restrictedSimilitudeGroup b s L
  let : Infinite L := Infinite.of_injective (algebraMap k L) (algebraMap k L).injective
  have hH : IsConnectedReductive H := connectedReductiveFieldExtensionStatement k L G hG
  have hW : IsConnectedReductive W := AffineWeil.isConnectedReductive_restriction k L H hH
  have hHrank : splitRank H ≤ 1 := by
    rw [splitRank_eq_of_iso (similitudeBaseChangeIso (L := L) b s)]
    exact splitRank_similitude_le_one (b.baseChange L) (s.baseChange L) hdiv
  have hWrank : splitRank W ≤ 1 := by
    rw [affineWeilSplitRank k L H hH]
    exact hHrank
  apply compact_positiveQuotient_of_splitRank_le_one _ hW hWrank
  · exact (SchemeModel.scalarTorus_isClosedSubgroup b s).comp
      (AffineWeil.isClosedImmersion_unit_of_field k L G)
  · let h := isSplitTorus_gm (S := Spec (CommRingCat.of k))
    let := h.isAffineHom
    let : IsAffine (Gm (Spec (CommRingCat.of k))).X.left :=
      isAffine_of_isAffineHom (Gm (Spec (CommRingCat.of k))).X.hom
    exact central_comp_weilUnit k L (SchemeModel.scalarTorus_isCentral b s)

end Langlands.BaseChange.Unitary
