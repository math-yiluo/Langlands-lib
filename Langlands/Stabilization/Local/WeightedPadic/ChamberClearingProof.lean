import Langlands.Stabilization.Local.WeightedPadic.ScaledArrow
import Langlands.Stabilization.Local.WeightedPadic.ChamberFactorsProof
import Langlands.Stabilization.Local.WeightedPadic.ReturnBoundsProof
import Langlands.Stabilization.Local.WeightedPadic.ReturnSplittingProof

/-! # Clearing the two standard operators on each simultaneous return eigenspace -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open WeightedReal.RegularWeight TwistPolynomial
open scoped Endoscopy.SimultaneousTransfer.PointInstances ComplexTwist
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v r

namespace RationalChambers
open ChamberScalar
open private base_arrows from Langlands.Stabilization.Local.WeightedPadic.GenericWall

private theorem mixed {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] (T B : H →L[ℂ] H) (J : H →L[ℂ] K) (O : K →L[ℂ] H)
    (hi : T * T = T) (hc : Commute T (O.comp J)) {b p q z : ℂ}
    (hb : b ≠ 0) (he : B * T = b • T) (hp : p ≠ 0) (hq : q ≠ 0) :
    let W := O.comp (J.comp T)
    W = (p⁻¹ * q⁻¹) • (p • T.comp O).comp (q • J.comp T) ∧
      (z ^ 2 * b)⁻¹ • (B * W) = (z⁻¹) ^ 2 • W := by
  intro W
  have hw : T * W = W := by
    change T * (O.comp J * T) = O.comp J * T
    rw [← mul_assoc,hc.eq,mul_assoc,hi]
  constructor
  · rw [ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,smul_smul p,
      ← mul_inv,inv_smul_smul₀ (mul_ne_zero hp hq)]
    exact hw.symm
  · have he' : B * W = b • W := by
      calc
        _ = B * (T * W) := by rw [hw]
        _ = b • W := by rw [← mul_assoc,he,smul_mul_assoc,hw]
    rw [he',smul_smul,mul_inv,mul_assoc,inv_mul_cancel₀ hb,mul_one,inv_pow]


variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {e : Weighted.HeightImage M.α ≃+ Λ}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} {C : RationalChambers L e R a} {τ : TemperedOmega.{u} M}
  {N : OpenSubgroup (rationalPoints X.G)} {D : C.Block τ} {S : Set (RealTorus Λ)}
  {T : D.H →L[ℂ] D.H} {b : ↥(parabolics R a) → RealTorus Λ → ℂ}

private theorem estimates (h : C.HasStandardPairs τ N D S) (hT : T ≠ 0)
    (P : ↥(parabolics R a))
    (hc : ∀ s ∈ S, ∀ t ∈ S, Commute T ((D.opp s P.val 0).comp (D.J t P.val 0)))
    (he : ∀ s ∈ S, product a (D.J s) (D.opp s) P.val 0 * T = b P s • T) :
    ∃ (k : ℂ) (M : ℝ), k ≠ 0 ∧ 0 < M ∧ ∀ s ∈ S,
      b P s = k * (‖b P s‖ : ℂ) ∧ 1 ≤ M * ‖b P s‖ ∧
      ‖(D.J s P.val 0).comp T‖ ^ 2 ≤ M * ‖b P s‖ ∧
      ‖T.comp (D.opp s P.val 0)‖ ^ 2 ≤ M * ‖b P s‖ := by
  have : FiniteDimensional ℂ (D.K P.val) := (h.2.2.2.2.2.1 P).1
  obtain ⟨j,hj,hj'⟩ := base_arrows h P
  have hL : CommonLevi C.baseChart (C.chart P) :=
    ⟨(C.inclusions C.A.base).trans (C.inclusions P).symm,
     (C.origins C.A.base).trans (C.origins P).symm,
     (C.A.sameCompact C.A.base).trans (C.A.sameCompact P).symm⟩
  exact returnBounds hL h.1 hj hj' T (b P) hT hc he

set_option maxHeartbeats 900000 in
private theorem clear_part (hl : FullLattice Λ) (h : C.HasStandardPairs τ N D S) (hT : T ≠ 0)
    (hi : T * T = T)
    (hc : ∀ P : ↥(parabolics R a), ∀ s ∈ S, ∀ t ∈ S,
      Commute T ((D.opp s P.val 0).comp (D.J t P.val 0)))
    (hb : ∀ P, ContinuousOn (b P) S ∧ ∀ s ∈ S, b P s ≠ 0 ∧
      product a (D.J s) (D.opp s) P.val 0 * T = b P s • T) :
    C.ClearedPart τ D S T := by
  have ds := h.2.2.2.1
  obtain ⟨hc₀,hr⟩ := returnRatio C τ hl N D S h T b hT hb
  have hm (P : ↥(parabolics R a)) := estimates (b := b) h hT P (hc P)
    (fun s hs => ((hb P).2 s hs).2)
  obtain ⟨g,d,hd,hu⟩ := chamberFactors C.A.roots C.A.flat C.A.base C.realize hl S b ds hc₀
    (fun P => by
      obtain ⟨k,M,hk,_,hM⟩ := hm P
      exact ⟨k,M,hk,fun s hs => ⟨(hM s hs).1,(hM s hs).2.1⟩⟩)
    (fun P Q v hv x hx => by
      obtain ⟨p,q,hq⟩ := hr P Q v hv x hx
      refine ⟨p,q,fun s hs => ⟨(hq s hs).1,(hq s hs).2.1,?_⟩⟩
      rw [← mul_div_assoc,eq_div_iff ((hb P).2 s hs).1,(hq s hs).2.2])
  refine ⟨fun P s => (scale g d P s)⁻¹,scale_shift hd,fun P hP => ?_⟩
  let Q : ↥(parabolics R a) := ⟨P,hP⟩
  have : FiniteDimensional ℂ (D.K P) := (h.2.2.2.2.2.1 Q).1
  have hn (s : RealTorus Λ) (hs : s ∈ S) : scale g d P s ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun β hβ => (hd β (root_mem Q hβ)).2 s hs
  obtain ⟨j,hj,hj'⟩ := base_arrows h Q
  obtain ⟨_,M,_,hM,he⟩ := hm Q
  have hunit : TorusUnit S (fun s => scale g d P s ^ 2 * b Q s) := hu Q
  have hjb := scale_bound g d (J := fun s => (D.J s P 0).comp T) hl hunit hM
    (fun s hs => (he s hs).2.2.1)
  have hob := scale_bound g d (J := fun s => T.comp (D.opp s P 0)) hl hunit hM
    (fun s hs => (he s hs).2.2.2)
  have hjf := scaled_arrow (C := C) (P := C.A.base) (Q := Q) hl h.1 ds hj
    ((ContinuousLinearMap.compL ℂ D.H D.H (D.K P)).flip T) g d P hjb
  have hof := scaled_arrow (C := C) (P := Q) (Q := C.A.base) hl h.1 ds hj'
    (ContinuousLinearMap.compL ℂ (D.K P) D.H D.H T) g d P hob
  refine ⟨fun s => scale g d P s • (D.J s P 0).comp T,fun s => scale g d P s • T.comp (D.opp s P 0),
    fun s => (scale g d P s ^ 2 * b Q s)⁻¹,hjf,hof,hunit.inv_pole,
    fun s hs => inv_ne_zero (hn s hs),fun s hs t ht => ?_⟩
  have aux (z : RealTorus Λ) (hz : z ∈ S) := mixed (z := scale g d P z) T
    (product a (D.J z) (D.opp z) P 0) (D.J t P 0) (D.opp s P 0) hi (hc Q s hs t ht)
    ((hb Q).2 z hz).1 ((hb Q).2 z hz).2 (hn s hs) (hn t ht)
  exact ⟨(aux s hs).1,fun z hz => (aux z hz).2⟩

end RationalChambers

open RationalChambers in
/-- Simultaneous return projections admit coherent clearing of both standard families. -/
theorem chamberClearing : ChamberClearingStatement.{u,v,r} := by
  intro F _ _ _ _ _ X M L E _ _ Λ e B _ _ _ R a C τ hl N D S h
  obtain ⟨n,T,hsum,hT⟩ := returnSplitting C τ hl N D S h
  refine ⟨n,T,hsum,fun i => ?_⟩
  obtain ⟨ht,hi,_,hp⟩ := hT i
  choose b hb using (fun P : ↥(parabolics R a) => (hp P.val P.prop).2)
  exact clear_part hl h ht hi (fun P => (hp P.val P.prop).1) hb

end Langlands.Stabilization.Local.WeightedPadic
