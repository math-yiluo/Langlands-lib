import Langlands.Endoscopy.SimultaneousTransfer.InvariantBorelExistence
import Langlands.Endoscopy.Weighted.DiagramPinnedNormalizerProof
import Langlands.GroupScheme.Reductive.SplitPinningExistenceProof
import Langlands.Stabilization.TwistedElliptic.PinnedTwist
import Langlands.Stabilization.TwistedElliptic.PreservedPairCentre

/-! # An invariant regular cocharacter for a preserved Borel pair -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer

open GroupScheme Weighted.DiagramPinnedNormalizerProof
open Stabilization.TwistedElliptic

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace InvariantBorelDirection

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}

/-- The negative of the invariant regular dominant cocharacter defines the
negative Borel used by the pinning. -/
private theorem negative_parabolic [IsAlgClosed k] [IsAffineHom G.X.hom]
    (p : SplitPinning G) (ν : cocharacterLattice p.torus)
    (hr : IsRegularCocharacter p.inclusion ν)
    (hd : ∀ i ∈ p.base.support, 0 ≤ latticePairing p.torus (p.rootDatum.root i) ν) :
    Dynamic.parabolic (CommGroupScheme.groupHom (-ν) ≫ p.inclusion) =
      Dynamic.parabolic (Dynamic.oppositeCocharacter p.positiveGm) := by
  unfold SplitPinning.positiveGm
  rw [← groupHom_neg_comp_eq_oppositeCocharacter]
  have hsign (α : characterLattice p.torus) (hα : α ∈ relativeRoots p.inclusion) :
      0 ≤ latticePairing p.torus α (-ν) ↔
      0 ≤ latticePairing p.torus α (-p.positiveCocharacter) := by
    obtain ⟨i, rfl⟩ : ∃ i, p.rootDatum.root i = α := by
      rw [← Set.mem_range, p.isRootDatum.2.1]
      exact hα
    have hpos := p.latticePairing_root_positiveCocharacter_pos_iff i
    rw [RootPairing.Base.isPos_iff] at hpos
    simpa only [LinearMap.map_neg, neg_nonneg, not_lt] using
      not_congr ((pos_iff_height p ν hr hd i).trans hpos.symm)
  have h := relativeRootSignInclusions k G p.isConnectedReductive p.torus p.inclusion
    (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus)
  exact le_antisymm ((h _ _).1.mpr fun α hα => (hsign α hα).mp)
    ((h _ _).1.mpr fun α hα => (hsign α hα).mpr)

/-- If an automorphism is pinned up to an inner twist preserving the pinned
pair, it acts on that torus just as its pinned part does. -/
private theorem conjugate_fixed (a : G ≅ G) (q x : rationalPoints G)
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (hχ : χ ≫ a.hom = χ)
    (ht : χ ≫ (G.innerIso (x⁻¹ * (q * rationalPoints.mapEquiv a x))).hom = χ) :
    (χ ≫ (G.innerIso x).hom) ≫ (adjointAt a q).hom = χ ≫ (G.innerIso x).hom := by
  rw [adjointAt, Iso.trans_hom, Category.assoc, ← Category.assoc (G.innerIso x).hom,
    innerIso_hom_comp, Category.assoc a.hom, ← innerIso_mul_hom, ← Category.assoc, hχ]
  have h := congrArg (fun f => f ≫ (G.innerIso x).hom) ht
  rw [Category.assoc, ← innerIso_mul_hom, mul_inv_cancel_left] at h
  exact h

/-- Move the pinned pair and its negative regular cocharacter together. -/
private theorem of_pinned_twist [IsAlgClosed k] [IsAffineHom G.X.hom]
    (p : SplitPinning G) (a : p.Iso p) (q : rationalPoints G)
    {B : GroupScheme (Spec (CommRingCat.of k))} {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {b : B ⟶ G} {t : T.toGrp ⟶ G}
    (hp : IsBorelPair b t)
    (hb : SubgroupFunctor.range (b ≫ (adjointAt a.groupIso q).hom) = SubgroupFunctor.range b)
    (ht : SubgroupFunctor.range (t ≫ (adjointAt a.groupIso q).hom) = SubgroupFunctor.range t) :
    Nonempty (InvariantBorelDirection (adjointAt a.groupIso q) b t) := by
  let hG := p.isConnectedReductive
  have := hG.smooth
  have := hG.connectedSpace
  obtain ⟨x, φ, ψ, hx, hy⟩ :=
    borelPairConjugacy k G _ _ _ _ _ _ b t p.isBorelPair_negativeBorelHom hp
  have hB := PreservedPairCentre.conjugated_range a.groupIso q x φ hx
    a.range_negativeBorelHom_comp hb
  have hT := PreservedPairCentre.conjugated_range a.groupIso q x (CommGroupScheme.groupIso ψ) hy
    (by rw [a.square]; exact SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso a.torusIso) _) ht
  have hc := PreservedPairCentre.pair_centralizes hG p.isBorelPair_negativeBorelHom _ _ hB hT
  obtain ⟨ν, hr, hi, hd⟩ := exists_regular_fixed_dominant p a
  let χ := CommGroupScheme.groupHom (-ν) ≫ p.inclusion
  have hf : χ ≫ a.groupIso.hom = χ := by
    have hi' : cocharacterLattice.congr a.torusIso ν = ν := hi
    unfold χ
    rw [a.cocharacter_comp, AddEquiv.map_neg, hi']
  have hr' : IsRegularCocharacter p.inclusion (-ν) := by
    intro α hα
    simpa only [map_neg, neg_ne_zero] using hr α hα
  have hz : Dynamic.centralizer χ = SubgroupFunctor.range p.inclusion :=
    (genericCentralizer k G hG p.torus p.inclusion
      (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus) (-ν) hr').trans
      (maximalTorusCentralizer k G hG p.torus p.inclusion p.isMaximalTorus)
  have hb' : (Dynamic.parabolic χ).IsRepresentedBy p.negativeBorelHom := by
    rw [show Dynamic.parabolic χ = _ from negative_parabolic p ν hr hd]
    exact p.isRepresentedBy_negativeBorelHom
  have ht' : (Dynamic.centralizer χ).IsRepresentedBy p.inclusion :=
    ⟨p.isMaximalTorus.2.1.mono_overHom, hz.symm⟩
  refine ⟨⟨χ ≫ (G.innerIso x).hom, conjugate_fixed a.groupIso q x χ hf
    (by unfold χ; rw [Category.assoc, hc]), ⟨hp.1.isClosedSubgroup.mono_overHom, ?_⟩,
    ⟨hp.2.1.2.1.mono_overHom, ?_⟩⟩⟩
  · rw [Dynamic.parabolic_eq_comap_of_iso _ (G.innerIso x).symm, Iso.symm_hom,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, ← (hb'.comp_iso (G.innerIso x)).2,
      hx, SubgroupFunctor.range_iso_comp]
  · change p.inclusion ≫ (G.innerIso x).hom = (CommGroupScheme.groupIso ψ).hom ≫ t at hy
    rw [Dynamic.centralizer_eq_comap_of_iso _ (G.innerIso x).symm, Iso.symm_hom,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, ← (ht'.comp_iso (G.innerIso x)).2,
      hy, SubgroupFunctor.range_iso_comp]

end InvariantBorelDirection

/-- An automorphism preserving a geometric Borel pair fixes a regular
cocharacter defining the pair, with no restriction on its outer order. -/
theorem invariantBorelExistence : InvariantBorelExistenceStatement.{u} := by
  intro k _ _ G B T b t a e d hG hp hb ht
  have := hG.isAffineHom
  have hs := hp.2.1.1.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  obtain ⟨p⟩ := splitPinningExistence k G hG T hs t hp.2.1
  obtain ⟨f, q, rfl⟩ := PinnedTwist.exists_pinned p a
  exact InvariantBorelDirection.of_pinned_twist p f q hp
    (by rw [adjointAt, hb, SubgroupFunctor.range_iso_comp])
    (by rw [adjointAt, ht, SubgroupFunctor.range_iso_comp])

end Langlands.Endoscopy.SimultaneousTransfer
