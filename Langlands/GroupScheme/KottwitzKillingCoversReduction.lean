import Langlands.GroupScheme.KottwitzKillingCoversStatement
import Langlands.GroupScheme.KottwitzKillingCentralizers
import Langlands.GroupScheme.InnerCentralizerCenter
import Langlands.GroupScheme.InnerCocharacterTransfer
import Langlands.GroupScheme.InnerDerivedCover
import Langlands.GroupScheme.DerivedCoverRank
import Langlands.GroupScheme.SplitCentralizerRank
import Langlands.GroupScheme.Adjoint.GeometricBaseChange
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicConjugacyAssembly
import Langlands.GroupScheme.Rational.TorusCentralizerFactorization
import Langlands.GroupScheme.Rational.SplitTorusFiniteRank
import Langlands.GroupScheme.Reductive.CenterExistenceProof
import Langlands.GroupScheme.SimplyConnected.CoverComparison
import Langlands.GroupScheme.SimplyConnected.DerivedCoverProof

/-! # Reduction of the ambient Killing comparison to simply connected covers -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme
open GaloisCocycle KottwitzHilbert
open scoped Lie.FieldLie

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace KillingCovers

variable {K : Type u} [Field K] {G H M N Z D A : GroupScheme (Spec (CommRingCat.of K))}

/-- A local isomorphism suffices to identify the dimensions, by extension of scalars. -/
theorem finrank_eq {L : Type u} [Field L] [Algebra K L]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] (φ : LocalGroupIso G H (cover K L)) :
    Module.finrank K (Additive (lieKernel G K)) = Module.finrank K (Additive (lieKernel H K)) := by
  let F := baseChange (algebraBaseMap K L)
  have : IsAffineHom (F.obj G).X.hom := by
    change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap K L))
    infer_instance
  have : IsAffineHom (F.obj H).X.hom := by
    change IsAffineHom (Limits.pullback.snd H.X.hom (algebraBaseMap K L))
    infer_instance
  let e : F.obj G ≅ F.obj H := φ.toBaseChangeIso
  let l := (Lie.kernelScalarExtensionLieEquiv G L).trans (Lie.kernelBaseChangeLieEquiv K L G).symm
  let r := (Lie.kernelScalarExtensionLieEquiv H L).trans (Lie.kernelBaseChangeLieEquiv K L H).symm
  have he := ((l.trans (lieKernelLieEquivOfIso e L)).trans r.symm).toLinearEquiv.finrank_eq
  rwa [Module.finrank_baseChange, Module.finrank_baseChange] at he

/-- The differential of the composite from a derived cover to an ambient
    group is injective when the centralizer is embedded. -/
theorem injective [CharZero K] [IsAffineHom G.X.hom] [IsAffineHom A.X.hom]
    {m : M ⟶ G} {d : D ⟶ M} {p : A ⟶ D} (hm : Mono m.hom.hom)
    (h : IsSimplyConnectedDerivedCover d p) :
    Function.Injective (Lie.targetMapLinear (p ≫ d ≫ m) K) := by
  have hD := h.isSimplyConnectedCover.isSemisimple.isConnectedReductive
  have := hD.smooth
  have := hD.isAffineHom
  have := h.isConnectedReductive.isAffineHom
  have : IsClosedImmersion d.hom.hom.left := h.isDerivedSubgroup.1
  have : Mono d.hom.hom := Over.mono_of_mono_left _
  have hp := Lie.targetMapLinear_bijective_of_isogeny p h.isSimplyConnectedCover.isCentralIsogeny.isIsogeny
  intro x y hxy
  simp only [Lie.CentralDerived.map_comp] at hxy
  exact hp.1 (Lie.targetMapLinear_injective d K (Lie.targetMapLinear_injective m K hxy))

/-- A maximal split torus embeds in the full center of its centralizer. -/
theorem rank_le_center {T : CommGroupScheme (Spec (CommRingCat.of K))}
    (hH : IsConnectedReductive H) {t : T.toGrp ⟶ H} (ht : IsMaximalSplitTorus t)
    {n : N ⟶ H} (hn : (torusCentralizer t).IsRepresentedBy n) (hnc : IsClosedSubgroup n)
    {z : Z ⟶ N} (hz : IsSchemeTheoreticCenter z) : splitRank H ≤ splitRank Z := by
  let a := torusCentralizerFactor t hn
  have ha := ht.isSplitSubtorus.isCentralSplitTorus_torusCentralizerFactor hn hnc
  let b := hz.isRepresentedBy.factorHom a ((isCentral_iff_range_le_center a).1 ha.2)
  have hb : b ≫ z = a := hz.isRepresentedBy.factorHom_comp _ _
  have hbt : IsSplitSubtorus b :=
    ⟨ha.1.1, IsClosedSubgroup.of_comp hz.1 (by rw [hb]; exact ha.1.2)⟩
  obtain ⟨I, _, ⟨e⟩⟩ := ht.isSplitSubtorus.1
  rw [splitRank_eq_splitTorusRank_of_conjugacyStatement maximalSplitTorusConjugacy hH t ht,
    splitTorusRank_eq_card_of_splitting e]
  exact hbt.card_le_splitRank I e

/-- The common central rank accounts for the entire rank on the original side. -/
theorem rank_cancel {B : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (h : splitRank H = splitRank B + splitRank Z) (hle : splitRank H ≤ splitRank Z) :
    IsAnisotropic B ∧ splitRank H = splitRank Z ∧ splitRank Z ≠ ⊤ := by
  have hr : splitRank H = splitRank Z := le_antisymm hle (by rw [h]; exact le_add_self)
  have hf : splitRank Z ≠ ⊤ := by
    rw [← hr]
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (splitRank_le_finrank_lieKernel H)
  refine ⟨?_, hr, hf⟩
  apply le_antisymm _ zero_le
  rw [← ENat.add_le_add_iff_right hf, zero_add, ← h, hr]

end KillingCovers

open KillingCovers

/-- Use an inner transfer of a cocharacter cutting out the centralizer of a
maximal split torus. The original derived cover is anisotropic and the
quasi-split derived cover accounts for the full rank difference. -/
theorem kottwitzKillingCoversReduction : KottwitzKillingCoversReductionStatement.{u} := by
  intro compare K _ _ _ _ _ H _ hH _ q _
  have hG := q.isQuasiSplit.isConnectedReductive
  have := hH.smooth
  have := hG.smooth
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : IsAffine q.model.X.left := isAffine_of_isAffineHom q.model.X.hom
  obtain ⟨T, t, ht⟩ := exists_maximalSplitTorus H
  obtain ⟨ν, hν⟩ := ht.isSplitSubtorus.1.exists_cocharacter_centralizer t
  let j := CommGroupScheme.groupHom ν ≫ t
  obtain ⟨_, b, hb⟩ := q.isQuasiSplit.exists_isGeometricBorelSubgroup
  obtain ⟨i, L, _, _, _, _, φ, _, hmatch, hφ⟩ := innerCocharacterTransfer q b hb j
  let M := Dynamic.Affine.centralizerScheme i
  let N := Dynamic.Affine.centralizerScheme j
  let m : M ⟶ q.model := Dynamic.Affine.centralizerHom i
  let n : N ⟶ H := Dynamic.Affine.centralizerHom j
  have hm : (torusCentralizer i).IsRepresentedBy m := by
    rw [torusCentralizer_gm_eq_dynamicCentralizer]
    exact Dynamic.Affine.isRepresentedBy_centralizerHom i
  have hn : (torusCentralizer j).IsRepresentedBy n := by
    rw [torusCentralizer_gm_eq_dynamicCentralizer]
    exact Dynamic.Affine.isRepresentedBy_centralizerHom j
  have ht' : (torusCentralizer t).IsRepresentedBy n := by
    rw [← hν]
    exact Dynamic.Affine.isRepresentedBy_centralizerHom j
  have hM := splitTorusCentralizerReductive K q.model hG _ i isSplitTorus_gm M m hm
  have hN := splitTorusCentralizerReductive K H hH _ j isSplitTorus_gm N n hn
  have : IsAffineHom M.X.hom := hM.isAffineHom
  obtain ⟨Z, z, hz⟩ := schemeTheoreticCenterExistence K M hM
  obtain ⟨W, w, hw⟩ := schemeTheoreticCenterExistence K N hN
  have : IsClosedImmersion z.hom.hom.left := hz.1
  have : IsAffineHom Z.X.hom := by rw [← Over.w z.hom.hom]; infer_instance
  obtain ⟨ψ, c, hψ, _, hcenter⟩ := innerCentralizerCenter i j m n z w hm hn
    hz.isRepresentedBy hw.isRepresentedBy φ hmatch hφ
  have hw' := hw.iso_comp c
  obtain ⟨D, A, d, p, hp⟩ := simplyConnectedDerivedCoverExistence K M hM
  obtain ⟨D', B, d', p', hp'⟩ := simplyConnectedDerivedCoverExistence K N hN
  obtain ⟨hMr, hMq⟩ := splitCentralizerRank hG isSplitTorus_gm i m hm
  obtain ⟨hNr, _⟩ := splitCentralizerRank hH isSplitTorus_gm j n hn
  obtain ⟨hAr, hAq⟩ := derivedCoverRank hp hz
  obtain ⟨hBr, _⟩ := derivedCoverRank hp' hw'
  obtain ⟨hBan, hr, hf⟩ := rank_cancel (hNr.symm.trans hBr)
    (rank_le_center hH ht ht' (Dynamic.Affine.isClosedSubgroup_centralizerHom j) hw')
  have hA := hp.isSimplyConnectedCover.isSimplyConnected
  have hB := hp'.isSimplyConnectedCover.isSimplyConnected
  have := hA.isSemisimple.isConnectedReductive.isAffineHom
  have := hB.isSemisimple.isConnectedReductive.isAffineHom
  obtain ⟨E, _, _, _, _, _, _, χ, hχ, hinner⟩ := innerDerivedCover hp hp' ψ
    (φ.discrepancy_on_restriction ψ hm hn hψ hφ)
  have hsquare {U : Over (Spec (CommRingCat.of K))} (a : U ⟶ cover K E) (x : U ⟶ A.X) :
      χ.toFun a x ≫ (p' ≫ d' ≫ n).hom.hom =
        (φ.refine (coverMap K L E)).toFun a (x ≫ (p ≫ d ≫ m).hom.hom) := by
    rw [← Category.assoc p', ← Category.assoc p, Grp.comp_hom_hom (p' ≫ d') n,
      Grp.comp_hom_hom (p ≫ d) m, ← Category.assoc, hχ, hψ, Category.assoc]
    rfl
  obtain ⟨I, _, C, C', _, _, l, s, r, hrank, hcomp⟩ :=
    compare (p ≫ d ≫ m) (p' ≫ d' ≫ n) hG hH hA hB (hAq (hMq q.isQuasiSplit)) hBan
      (injective hm.1 hp) (injective hn.1 hp') (φ.refine (coverMap K L E)) χ hsquare hinner
  refine ⟨∑ t, r t, 0, ?_, ?_⟩
  · rw [← hMr, hAr, hrank, hr, ENat.toNat_add (ENat.natCast_ne_top _) hf, ENat.toNat_natCast]
    simp
  · refine kottwitzKillingCentralizers i j m n z (c.hom ≫ w) C C' d (l.hom ≫ p) d'
      (s.hom ≫ p') r hG hH (finrank_eq φ) isSplitTorus_gm isSplitTorus_gm hm hn hz hw'
      ⟨hM, hp.isDerivedSubgroup, hp.isSimplyConnectedCover.iso_comp l⟩
      ⟨hN, hp'.isDerivedSubgroup, hp'.isSimplyConnectedCover.iso_comp s⟩ ?_ ?_
    · intro x
      simpa only [Category.assoc] using hcenter x x
    · intro t
      simpa only [Category.assoc] using hcomp t

end Langlands.GroupScheme
