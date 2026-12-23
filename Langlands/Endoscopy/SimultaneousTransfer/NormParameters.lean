import Langlands.Endoscopy.SimultaneousTransfer.NormCocharacter
import Langlands.Endoscopy.SimultaneousTransfer.StableClassRestriction
import Langlands.Endoscopy.SimultaneousTransfer.TransitionClass
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.GroupScheme.Absolute.BorelPairConjugacyProof
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme GaloisPointComparison
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace NormChart
variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
  (N : NormChart α θ)

private theorem stabilizes {X Y : GroupScheme (Spec (CommRingCat.of K))}
    (i : X ⟶ G) (j : Y ⟶ G) (w : X ≅ X) (a : X ≅ Y) (v : Y ≅ Y)
    (x p : rationalPoints G) (hi : i ≫ N.a.groupIso.hom = w.hom ≫ i)
    (ha : i ≫ (G.innerIso x).hom = a.hom ≫ j)
    (hj : j ≫ (adjointAt α p).hom = v.hom ≫ j) :
    ∃ l : X ≅ X, i ≫ (G.innerIso ((rationalTwist α).conj x p * N.e⁻¹)).hom = l.hom ≫ i := by
  let n := (rationalTwist α).conj x p * N.e⁻¹
  have hs : N.a.groupIso.hom ≫ (G.innerIso n).hom =
      (adjointAt α ((rationalTwist α).conj x p)).hom := by
    rw [N.pinned, adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, Category.assoc,
      ← innerIso_mul_hom, show n * N.e = _ from inv_mul_cancel_right _ _]
  refine ⟨w.symm ≪≫ a ≪≫ v ≪≫ a.symm, ?_⟩
  apply (cancel_epi w.hom).mp
  apply (cancel_mono (G.innerIso x).hom).mp
  rw [← Category.assoc w.hom i, ← hi, Category.assoc i N.a.groupIso.hom, hs,
    Category.assoc i, adjointAt_conj, ← Category.assoc, ha, Category.assoc, hj]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    ha, Iso.inv_hom_id_assoc]

/-- An invariant Borel pair puts the source point in pinned torus coordinates. -/
theorem parameter_of_pair [IsAlgClosed K] (p : rationalPoints G)
    {B : GroupScheme (Spec (CommRingCat.of K))} {T : CommGroupScheme (Spec (CommRingCat.of K))}
    (i : B ⟶ G) (j : T.toGrp ⟶ G) (hp : IsBorelPair i j) (b : B ≅ B) (t : T.toGrp ≅ T.toGrp)
    (hi : i ≫ (adjointAt α p).hom = b.hom ≫ i)
    (hj : j ≫ (adjointAt α p).hom = t.hom ≫ j) :
    ∃ s x, (rationalTwist α).conj x (N.sourceT s * N.e) = p := by
  have hG := N.P.isConnectedReductive
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  let C := N.P.negativeBorelHom
  let J := N.P.inclusion
  have hCJ : IsBorelPair C J := N.P.isBorelPair_negativeBorelHom
  obtain ⟨x, a, d, ha, hd⟩ := borelPairConjugacy K G _ _ _ _ _ _ _ _ hCJ hp
  obtain ⟨c, hc⟩ := N.stabilizes C i N.a.negativeBorelIso a b x p
    N.a.negativeBorelIso_hom_comp.symm ha hi
  obtain ⟨e, he⟩ := N.stabilizes J j (CartanConjugacyDensity.groupIso N.a.torusIso)
    (CartanConjugacyDensity.groupIso d) t x p N.a.square hd hj
  let n := (rationalTwist α).conj x p * N.e⁻¹
  have hn : n ∈ normalizerPoints J := ⟨CommGroupScheme.isoOfGroupIso e, he⟩
  have hle : SubgroupFunctor.range J ≤ SubgroupFunctor.range C := by
    obtain ⟨f, hf⟩ := hCJ.2.2
    rw [← hf]
    exact SubgroupFunctor.range_comp_le _ _
  have hn' := (weylBorelSimplyTransitive K G N.P.torus J hCJ.2.1 _ C hCJ.1 hle).2.2 n hn
    (by rw [hc, SubgroupFunctor.range_iso_comp])
  have hm := (mem_torusCentralizer_base_iff J n).mpr ((mem_centralizerPoints J).mp hn')
  rw [maximalTorusCentralizer K G hG N.P.torus J hCJ.2.1] at hm
  obtain ⟨s, hs⟩ := SubgroupFunctor.mem_range.mp hm
  have hs' : N.sourceT s = n := hs
  refine ⟨s, x⁻¹, ?_⟩
  rw [hs', show n * N.e = _ from inv_mul_cancel_right _ _, ← TwistedSpace.conj_mul,
    mul_inv_cancel, TwistedSpace.conj, inv_one, TwistedSpace.one_left, TwistedSpace.right_one]

end NormChart

namespace NormData
variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
  (N : NormData α θ)
local notation "up" => baseChangeBasePoint (toAlgebraicClosure F)
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

theorem source_parameter {p : rationalPoints G} (hp : TwistedSemisimple α p) :
    ∃ s x, (rationalTwist (geometricTwist α)).conj x (N.chart.sourceT s * N.chart.e) = up G p := by
  obtain ⟨B, T, i, j, h, b, t, hi, hj⟩ := hp
  have ha : ((bc).mapIso (adjointAt α p)).hom = (adjointAt (geometricTwist α) (up G p)).hom := by
    rw [Functor.mapIso_hom, adjointAt, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom]
    rfl
  rw [ha] at hi hj
  exact N.chart.parameter_of_pair _ i j h b t hi hj

/-- Agreement of a homomorphism with the two twists and with the norm on
translates of the pinned torus over the algebraic closure. -/
def Aligns (f : G ⟶ H) : Prop :=
  α.hom ≫ f = f ≫ θ.hom ∧ ∀ s,
    rationalPoints.map ((bc).map f) (N.chart.sourceT s * N.chart.e) =
      N.chart.targetT (N.chart.ξPoints s) * N.chart.e'

variable {N}

theorem Aligns.related {f : G ⟶ H} (h : N.Aligns f) {p : rationalPoints G}
    (hp : TwistedSemisimple α p) : N.Related (rationalPoints.map f p) p := by
  obtain ⟨s, x, hx⟩ := N.source_parameter hp
  have hf : (geometricTwist α).hom ≫ (bc).map f = (bc).map f ≫ (geometricTwist θ).hom := by
    simp only [geometricTwist, Functor.mapIso_hom, ← Functor.map_comp, h.1]
  refine ⟨s, x, rationalPoints.map ((bc).map f) x, hx, ?_⟩
  rw [← h.2, ← map_conj_of_comm _ hf, hx]
  simpa only [rationalExtend_eq_baseChangeBasePoint] using
    (Langlands.GroupScheme.GaloisPointComparison.rationalExtend_map
      F (AlgebraicClosure F) f p).symm

theorem strong_of_related {p : Regular α} {δ : rationalPoints H} (h : N.Related δ p.val) :
    N.Strong δ := ⟨up G p.val, h, p.property.some.geometric⟩

end NormData
end Langlands.Endoscopy.SimultaneousTransfer
