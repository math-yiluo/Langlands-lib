import Langlands.Endoscopy.TwistedTransferFactor.Setup
import Langlands.Endoscopy.SimultaneousTransfer.OrbitProperCriterion
import Langlands.GroupScheme.Reductive.PinnedGeometricBorel
import Langlands.GroupScheme.Reductive.PinnedDynamicTransport
import Langlands.GroupScheme.Absolute.BorelPairConjugacyProof
import Langlands.GroupScheme.Absolute.BorelTransport
import Langlands.GroupScheme.Absolute.WeylBorelSimplyTransitiveProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Absolute.ParabolicIntersectionTorusReduction
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.InnerAutomorphismHom

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme SimultaneousTransfer

universe u
variable {K : Type u} [Field K] {G B C : GroupScheme (Spec (CommRingCat.of K))}
  {T : CommGroupScheme (Spec (CommRingCat.of K))} {θ : G ≅ G}

/-- Conjugation of the twisted element transports its adjoint automorphism. -/
theorem conj_adjointAt (θ : G ≅ G) (x p : rationalPoints G) :
    (G.innerIso x).hom ≫ (adjointAt θ p).hom =
      (adjointAt θ ((rationalTwist θ).conj x p)).hom ≫ (G.innerIso x).hom := by
  change (G.innerIso x).hom ≫ θ.hom ≫ (G.innerIso p).hom =
    (θ.hom ≫ (G.innerIso (x⁻¹ * p * (x ≫ θ.hom.hom.hom))).hom) ≫ (G.innerIso x).hom
  rw [← Category.assoc, innerIso_hom_comp, Category.assoc, ← innerIso_mul_hom,
    Category.assoc, ← innerIso_mul_hom, ← mul_assoc, mul_inv_cancel_left]

private def Preserves (i : B ⟶ G) (α : G ≅ G) : Prop :=
  ∃ b : B ≅ B, i ≫ α.hom = b.hom ≫ i

private theorem pull_preserves {i : B ⟶ G} {j : C ⟶ G} {p : rationalPoints G}
    {x : rationalPoints G} (d : B ≅ C) (hd : i ≫ (G.innerIso x).hom = d.hom ≫ j)
    (h : Preserves j (adjointAt θ p)) :
    Preserves i (adjointAt θ ((rationalTwist θ).conj x p)) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨d ≪≫ b ≪≫ d.symm, ?_⟩
  rw [← cancel_mono (G.innerIso x).hom, Category.assoc, ← conj_adjointAt,
    ← Category.assoc, hd, Category.assoc, hb, Category.assoc, hd]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

/-- Preservation of a pair is invariant under twisted conjugation. -/
theorem PreservesPair.conj {p : rationalPoints G} (h : PreservesPair θ p) (x : rationalPoints G) :
    PreservesPair θ ((rationalTwist θ).conj x p) := by
  obtain ⟨B, T, i, j, ⟨hi, hj, f, hf⟩, b, t, hb, ht⟩ := h
  let d := (G.innerIso x).symm
  refine ⟨B, T, i ≫ d.hom, j ≫ d.hom, ⟨hi.comp_iso d,
    (IsMaximalTorus.comp_iso_iff j d).mpr hj, f, by rw [← Category.assoc, hf]⟩, b, t, ?_, ?_⟩
  · rw [← cancel_mono (G.innerIso x).hom, Category.assoc, ← conj_adjointAt]
    simp only [d, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id, hb]
  · rw [← cancel_mono (G.innerIso x).hom, Category.assoc, ← conj_adjointAt]
    simp only [d, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id, ht]

private theorem diff_preserves {i : B ⟶ G} {p e : rationalPoints G}
    (hp : Preserves i (adjointAt θ p)) (he : Preserves i (adjointAt θ e)) :
    Preserves i (G.innerIso (p * e⁻¹)) := by
  obtain ⟨b, hb⟩ := hp
  obtain ⟨c, hc⟩ := he
  refine ⟨c.symm ≪≫ b, ?_⟩
  have hd : (adjointAt θ e).hom ≫ (G.innerIso (p * e⁻¹)).hom = (adjointAt θ p).hom := by
    simp only [adjointAt, Iso.trans_hom, Category.assoc, ← innerIso_mul_hom, inv_mul_cancel_right]
  rw [← cancel_epi c.hom, ← Category.assoc, ← hc, Category.assoc, hd, hb]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

private theorem mul_preserves {i : B ⟶ G} {p : rationalPoints G}
    (hp : Preserves i (adjointAt θ p)) (y : rationalPoints B) :
    Preserves i (adjointAt θ (rationalPoints.map i y * p)) := by
  obtain ⟨b, hb⟩ := hp
  refine ⟨b ≪≫ B.innerIso y, ?_⟩
  change i ≫ θ.hom ≫ (G.innerIso ((y ≫ i.hom.hom) * p)).hom =
    (b.hom ≫ (B.innerIso y).hom) ≫ i
  rw [innerIso_mul_hom, ← Category.assoc θ.hom, ← Category.assoc]
  change (i ≫ (adjointAt θ p).hom) ≫ _ = _
  rw [hb, Category.assoc, Category.assoc, innerIso_hom_comp]

private theorem pair_stabilizer [IsAlgClosed K] [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) {i : B ⟶ G} {j : T.toGrp ⟶ G}
    (h : IsBorelPair i j) (n : rationalPoints G) (hi : Preserves i (G.innerIso n))
    (hj : Preserves j (G.innerIso n)) : ∃ t, rationalPoints.map j t = n := by
  let := hG.smooth
  let := hG.connectedSpace
  obtain ⟨hb, ht, f, hf⟩ := h
  obtain ⟨b, hbi⟩ := hi
  obtain ⟨s, hsj⟩ := hj
  have hle : SubgroupFunctor.range j ≤ SubgroupFunctor.range i := by
    intro U x hx
    obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp hx
    exact SubgroupFunctor.mem_range.mpr ⟨z ≫ f.hom.hom, by
      rw [← hz, ← hf, Grp.comp_hom_hom, Category.assoc]⟩
  have hn : n ∈ normalizerPoints j := ⟨GroupScheme.CommGroupScheme.isoOfGroupIso s, hsj⟩
  have heq : SubgroupFunctor.range (i ≫ (G.innerIso n).hom) = SubgroupFunctor.range i := by
    rw [hbi, SubgroupFunctor.range_iso_comp]
  have hc := (weylBorelSimplyTransitive K G T j ht B i hb hle).2.2 n hn heq
  have hm := centralizerPoints_le_torusCentralizer j hc
  rw [maximalTorusCentralizer K G hG T j ht] at hm
  exact SubgroupFunctor.mem_range.mp hm

/-- The full stabilizers at twisted conjugates are conjugate by the same element. -/
theorem commutative_conj {A X : Type*} [Group A] (D : Endoscopy.TwistedSpace A X)
    (p : X) (x : A) (h : IsMulCommutative (D.centralizer p)) :
    IsMulCommutative (D.centralizer (D.conj x p)) := by
  have hc (y : A) (hy : y ∈ D.centralizer (D.conj x p)) :
      MulAut.conj x y ∈ D.centralizer p := by
    change D.conj y (D.conj x p) = D.conj x p at hy
    rw [← D.conj_mul, SimultaneousTransfer.TwistedSpace.conj_eq_conj_iff] at hy
    exact hy
  rw [isMulCommutative_iff_of_setLike] at h ⊢
  intro y hy z hz
  apply (MulAut.conj x).injective
  rw [map_mul, map_mul, h _ (hc y hy) _ (hc z hz)]

/-- Torus reduction for any Borel pair stabilized by the automorphism at the origin. -/
theorem torus_reduction_of_pair [IsAlgClosed K] [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) {i : B ⟶ G} {j : T.toGrp ⟶ G}
    (h : IsBorelPair i j) (e : rationalPoints G) (b : B ≅ B) (s : T.toGrp ≅ T.toGrp)
    (hb : i ≫ (adjointAt θ e).hom = b.hom ≫ i)
    (hs : j ≫ (adjointAt θ e).hom = s.hom ≫ j) (p : rationalPoints G) :
    PreservesPair θ p ↔ ∃ t x, (rationalTwist θ).conj x (rationalPoints.map j t * e) = p := by
  let := hG.smooth
  let := hG.connectedSpace
  have hi : Preserves i (adjointAt θ e) := ⟨b, hb⟩
  have hj : Preserves j (adjointAt θ e) := ⟨s, hs⟩
  constructor
  · rintro ⟨B', T', i', j', h', b', t', hb', ht'⟩
    obtain ⟨x, d, f, hd, hf⟩ := borelPairConjugacy K G B B' T T' i j i' j' h h'
    have hbi := pull_preserves (θ := θ) (p := p) d hd ⟨b', hb'⟩
    have htj := pull_preserves (θ := θ) (p := p) (CommGroupScheme.groupIso f) hf ⟨t', ht'⟩
    obtain ⟨t, ht⟩ := pair_stabilizer hG h _ (diff_preserves hbi hi) (diff_preserves htj hj)
    exact ⟨t, x⁻¹, by rw [ht, inv_mul_cancel_right,
      SimultaneousTransfer.TwistedSpace.conj_inv_conj]⟩
  · rintro ⟨t, x, rfl⟩
    obtain ⟨f, hf⟩ := h.2.2
    have he : rationalPoints.map i (rationalPoints.map f t) = rationalPoints.map j t := by
      rw [← hf]
      exact Category.assoc t f.hom.hom i.hom.hom
    obtain ⟨b', hb'⟩ := mul_preserves hi (rationalPoints.map f t)
    rw [he] at hb'
    obtain ⟨s', hs'⟩ := mul_preserves hj t
    exact PreservesPair.conj ⟨B, T, i, j, h, b', s', hb', hs'⟩ x

theorem torusReduction : TorusReductionStatement.{u} := by
  intro K _ _ _ G _ θ P e a ha
  have hb := a.negativeBorelIso_hom_comp.symm
  refine ⟨⟨_, _, _, P.isBorelPair_negativeBorelHom, hb⟩, fun p => ?_⟩
  have hs := a.square
  rw [ha] at hb hs
  have iff := torus_reduction_of_pair P.isConnectedReductive P.isBorelPair_negativeBorelHom
    e a.negativeBorelIso (CommGroupScheme.groupIso a.torusIso) hb hs p
  refine ⟨iff, ?_⟩
  constructor
  · rintro ⟨h, hc⟩
    obtain ⟨t, x, rfl⟩ := iff.mp h
    refine ⟨t, x, rfl, ?_⟩
    have hm := commutative_conj _ _ x⁻¹ hc
    rwa [SimultaneousTransfer.TwistedSpace.conj_inv_conj] at hm
  · rintro ⟨t, x, rfl, hc⟩
    exact ⟨iff.mpr ⟨t, x, rfl⟩, commutative_conj _ _ x hc⟩

end Langlands.Endoscopy.TwistedTransferFactor
