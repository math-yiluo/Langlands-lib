import Langlands.GroupScheme.Rational.ChevalleyConjugateSums
import Langlands.GroupScheme.Rational.AdjacentSimpleRootSpecialLinearProof
import Langlands.GroupScheme.Rational.PartnerOrbitRootProducts
import Langlands.GroupScheme.Rational.SteinbergRootRepresentatives

/-! # Stabilizers of root coordinate signs -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj commutatorElement

universe u

namespace Langlands.GroupScheme

open GaloisPointComparison LinearAlgebra.RootDatumPairedPaths
open SpecialLinear SpecialLinear.BinaryPresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem EqOrInv.aut_eq_ite_inv {H : Type*} [Group H] {a b : H} (h : EqOrInv a b)
    (φ : MulAut H) (q : Prop) [Decidable q] (hb : φ b = if q then b else b⁻¹) :
    φ a = if q then a else a⁻¹ := by
  rcases h with h | h
  · rwa [h]
  · rw [h, map_inv, hb]
    split <;> simp

namespace SplitPinning

private theorem commutator_upper_eq_corner {K : Type*} [Field K] (s t : K) :
    ⁅TernaryPresentation.left (upper s), TernaryPresentation.right (upper t)⁆ =
      cornerUpper (s * t) := by
  let l := TernaryPresentation.left (upper s)
  let r := TernaryPresentation.right (upper t)
  have h : l * r = cornerUpper (s * t) * (r * l) := by
    change TernaryPresentation.left (upper s) * TernaryPresentation.right (upper t) = _
    dsimp only [l, r]
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mul, TernaryPresentation.coe_left,
      TernaryPresentation.coe_right, coe_cornerUpper]
    fin_cases i <;> fin_cases j <;>
      simp [TernaryPresentation.leftMatrix, TernaryPresentation.rightMatrix,
        Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_three]
  change ⁅l, r⁆ = _
  rw [commutatorElement_def, h]
  group

variable {K : Type u} [Field K]
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom] {p : SplitPinning H}

private local instance : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono

private theorem coe_titsNormalizerPoint_eq_weylInvPoint
    (m : p.NormalizedSimpleRootParametrizations) (a : p.base.support) :
    (p.titsNormalizerPoint a : rationalPoints H) = (weylInvPoint m a : rationalPoints H) := by
  unfold titsNormalizerPoint titsReflectionRepresentatives
  rw [p.normalizedSimpleRootParametrizations_eq m]
  change (m a).reflectionRepresentative.point = _
  rw [coe_weylInvPoint, rootSL2_weylMatrix_inv, (m a).reflectionRepresentative_point,
    ← (m a).eq_oppositeFactorPair (m a).isOppositeFactorPair_unitPoint]

theorem commutator_unitPoints_eqOrInv {x : ∀ α, p.RootParametrization α}
    (hx : p.IsChevalleySystem x) (m : p.NormalizedSimpleRootParametrizations)
    (hm : ∀ a : p.base.support, EqOrInv (x a).unitPoint (m a).unitPoint)
    (a c : p.base.support) (hac : p.rootDatum.pairing a c = -1)
    (hca : p.rootDatum.pairing c a = -1) :
    EqOrInv ⁅(m a).unitPoint, (m c).unitPoint⁆
      (x (p.rootDatum.reflectionPerm a c)).unitPoint := by
  let f := pairSL3 adjacentSimpleRootSpecialLinear m a c
  have h := congrArg f (commutator_upper_eq_corner (1 : K) 1)
  have he : ⁅(m a).unitPoint, (m c).unitPoint⁆ =
      MulAut.conj (p.titsNormalizerPoint a : rationalPoints H) (m c).unitPoint := by
    dsimp only [f] at h
    rw [map_commutatorElement, one_mul,
      pairSL3_left_upper adjacentSimpleRootSpecialLinear m hac hca,
      pairSL3_right_upper adjacentSimpleRootSpecialLinear m hac hca,
      pairSL3_cornerUpper adjacentSimpleRootSpecialLinear m hac hca] at h
    rw [coe_titsNormalizerPoint_eq_weylInvPoint m, MulAut.conj_apply]
    simpa only [rankData_xp, NormalizedRootParametrization.unitPoint] using h
  rw [he]
  exact ((hm c).symm.map (MulAut.conj (p.titsNormalizerPoint a : rationalPoints H))).trans
    (hx.conj_titsNormalizerPoint m hm a c)

end SplitPinning

namespace GaloisCompatiblePinningData

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (P : GaloisCompatiblePinningData k K G)

local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G
local notation "D" => P.pinning.rootDatum
local notation "b" => P.pinning.base
local notation "J" => P.pinning.rootIndex
local notation "Γ" => (K ≃ₐ[k] K)
local notation "partnerOf" => partner P.action

private local instance : Mono P.pinning.inclusion.hom.hom.left := P.pinning.isMaximalTorus.2.1.mono
private local instance : InvolutiveNeg J := (D).indexNeg

open Classical in
/-- The sign prescribed by a root stabilizer on an individual coordinate-one point. -/
def HasSteinbergStabilizerSign (σ : Γ) (α : J) (z : rationalPoints (G_K)) : Prop :=
  ((∀ δ δ', ¬ P.IsConjugateSum α δ δ') → rationalConjugate k K G σ z = z) ∧
    ∀ δ δ', P.IsConjugateSum α δ δ' → rationalConjugate k K G σ z =
      if P.rootIndexAction σ δ = δ then z else z⁻¹

variable {x : ∀ α, P.pinning.RootParametrization α}

private theorem simpleUnitPoint_stabilizer_sign (hm : P.RefinesPinning x)
    (σ : Γ) (a : (b).support) (hσ : P.rootIndexAction σ a = a) :
    P.HasSteinbergStabilizerSign σ a (x a).unitPoint := by
  have he : P.action σ a = a := Subtype.ext ((P.rootIndexAction_simple σ a).symm.trans hσ)
  refine ⟨fun _ => ?_, fun δ δ' h => (P.not_isConjugateSum_simple a δ δ' h).elim⟩
  have hp := P.rationalConjugate_simpleUnitPoint σ a
  rw [he] at hp
  rcases hm a with h | h <;> rw [h] <;> simp only [map_inv, hp]

private theorem simpleBlockRootUnitPoint_stabilizer_sign (hx : P.pinning.IsChevalleySystem x)
    (hm : P.RefinesPinning x) (σ : Γ) (a : (b).support)
    (hσ : P.rootIndexAction σ (P.simpleBlockRoot a) = P.simpleBlockRoot a) :
    P.HasSteinbergStabilizerSign σ (P.simpleBlockRoot a) (x (P.simpleBlockRoot a)).unitPoint := by
  classical
  by_cases ha : partnerOf a = a
  · rw [P.simpleBlockRoot_of_eq ha] at hσ ⊢
    exact P.simpleUnitPoint_stabilizer_sign hm σ a hσ
  refine ⟨fun h => (h _ _ (P.isConjugateSum_simpleBlockRoot ha)).elim, ?_⟩
  intro δ δ' hd
  let z := ⁅(P.rootMaps a).unitPoint, (P.rootMaps (partnerOf a)).unitPoint⁆
  have hp := P.pairing_partnerOf ha
  have hsign : EqOrInv (x (P.simpleBlockRoot a)).unitPoint z := by
    rw [P.simpleBlockRoot_of_ne ha]
    exact (SplitPinning.commutator_unitPoints_eqOrInv hx P.rootMaps hm a (partnerOf a)
      hp.1 hp.2).symm
  apply hsign.aut_eq_ite_inv
  have hz : rationalConjugate k K G σ z =
      ⁅(P.rootMaps (P.action σ a)).unitPoint,
        (P.rootMaps (P.action σ (partnerOf a))).unitPoint⁆ := by
    simp only [z, map_commutatorElement, P.rationalConjugate_simpleUnitPoint]
  rcases P.eq_or_swap_of_isConjugateSum_simpleBlockRoot ha hd with hδ | hδ <;>
    rcases P.action_eq_or_swap_of_fixing_simpleBlockRoot ha σ hσ with hfix | hswap
  · rw [hz, hfix.1, hfix.2, hδ.1, P.rootIndexAction_simple, hfix.1, ite_eq_left rfl]
  · rw [hz, hswap.1, hswap.2, hδ.1, P.rootIndexAction_simple, hswap.1,
      ite_eq_right (fun h => ha (Subtype.ext h)), commutatorElement_inv]
  · rw [hz, hfix.1, hfix.2, hδ.1, P.rootIndexAction_simple, hfix.2, ite_eq_left rfl]
  · rw [hz, hswap.1, hswap.2, hδ.1, P.rootIndexAction_simple, hswap.2,
      ite_eq_right (fun h => ha (Subtype.ext h.symm)), commutatorElement_inv]

private theorem unitPoint_stabilizer_sign_of_isPos [FiniteDimensional k K]
    (hx : P.pinning.IsChevalleySystem x) (hm : P.RefinesPinning x)
    (σ : Γ) (α : J) (hσ : P.rootIndexAction σ α = α) (hpos : (b).IsPos α) :
    P.HasSteinbergStabilizerSign σ α (x α).unitPoint := by
  classical
  obtain ⟨n, hn, hfixed, a, ha⟩ := P.exists_fixed_titsNormalizer_simpleBlockRoot α hpos
  let f := P.pinning.normalizerRootPerm n
  have hβ : P.rootIndexAction σ (f α) = f α := by
    rw [P.rootIndexAction_normalizerRootPerm n hfixed, hσ]
  have hs : P.HasSteinbergStabilizerSign σ (f α) (x (f α)).unitPoint := by
    change f α = a ∨ f α = P.simpleBlockRoot a at ha
    rcases ha with ha | ha
    · rw [ha] at hβ ⊢
      exact P.simpleUnitPoint_stabilizer_sign hm σ a hβ
    · rw [ha] at hβ ⊢
      exact P.simpleBlockRootUnitPoint_stabilizer_sign hx hm σ a hβ
  let w := MulAut.conj (n : rationalPoints (G_K))
  let φ := rationalConjugate k K G σ
  have hw : φ (n : rationalPoints (G_K)) = (n : rationalPoints (G_K)) := by
    change rationalConjugate k K G σ _ = _
    rw [← P.pinningNormalizerGaloisAut_coe, hfixed]
  have hcomm (z : rationalPoints (G_K)) : φ (w z) = w (φ z) := by
    simp only [w, MulAut.conj_apply, map_mul, map_inv, hw]
  have hsign : EqOrInv (w (x α).unitPoint) (x (f α)).unitPoint :=
    conj_rootPoints_of_refinesPinning hx hm hn α
  have hback (q : Prop) [Decidable q]
      (hq : φ (x (f α)).unitPoint = if q then (x (f α)).unitPoint else (x (f α)).unitPoint⁻¹) :
      φ (x α).unitPoint = if q then (x α).unitPoint else (x α).unitPoint⁻¹ := by
    have h := hsign.aut_eq_ite_inv φ q hq
    apply w.injective
    rw [← hcomm, h]
    split <;> simp
  refine ⟨fun h => ?_, fun δ δ' hd => ?_⟩
  · have hβns (e e' : J) : ¬ P.IsConjugateSum (f α) e e' := by
      intro he
      have he' : P.IsConjugateSum (f α) (f (f.symm e)) (f (f.symm e')) := by simpa using he
      exact h _ _ ((P.isConjugateSum_normalizerRootPerm_iff n hfixed _ _ _).mp he')
    simpa only [ite_true] using hback True (by simpa only [ite_true] using hs.1 hβns)
  · have he := (P.isConjugateSum_normalizerRootPerm_iff n hfixed _ _ _).mpr hd
    have hiff : P.rootIndexAction σ (f δ) = f δ ↔ P.rootIndexAction σ δ = δ := by
      rw [P.rootIndexAction_normalizerRootPerm n hfixed, f.injective.eq_iff]
    have hs' := hs.2 (f δ) (f δ') he
    exact hback _ (by simpa only [hiff] using hs')

theorem unitPoint_opposite_rationalConjugate (hx : P.pinning.IsChevalleySystem x)
    (σ : Γ) {α β : J} (hβ : P.rootIndexAction σ α = β) (s : Bool)
    (h : rationalConjugate k K G σ (x α).unitPoint = ((x β).changeSign s).unitPoint) :
    rationalConjugate k K G σ (x (-α)).unitPoint = ((x (-β)).changeSign s).unitPoint := by
  let y (e : J) := (x e).changeSign s
  have hy : P.pinning.IsChevalleySystem y := hx.changeSign (fun _ => s) (fun _ _ _ => rfl)
  have hαpair := (x α).eq_oppositeFactorPair (hx.1 α (-α) (P.root_neg α))
  have hβpair := (y β).eq_oppositeFactorPair (hy.1 β (-β) (P.root_neg β))
  have htransport := SplitPinning.RootParametrization.oppositeFactorPair_rationalConjugate
    k K P.inclusion P.pinning P.torusIso P.inclusion_eq (x α) (y β) σ
    ((P.isGaloisImage_iff σ α β).mpr hβ) h
  rw [← hαpair, ← hβpair] at htransport
  have hfst := congrArg Prod.fst htransport
  change rationalConjugate k K G σ (x (-α)).unitPoint⁻¹ = (y (-β)).unitPoint⁻¹ at hfst
  rw [map_inv, inv_inj] at hfst
  exact hfst

theorem unitPoint_stabilizer_sign [FiniteDimensional k K] (hx : P.pinning.IsChevalleySystem x)
    (hm : P.RefinesPinning x) (σ : Γ) (α : J) (hσ : P.rootIndexAction σ α = α) :
    P.HasSteinbergStabilizerSign σ α (x α).unitPoint := by
  classical
  by_cases hpos : (b).IsPos α
  · exact P.unitPoint_stabilizer_sign_of_isPos hx hm σ α hσ hpos
  have hneg : (b).IsPos (-α) := (RootPairing.Base.IsPos.neg_iff_not b α).mpr hpos
  have hσneg : P.rootIndexAction σ (-α) = -α := by rw [P.rootIndexAction_neg, hσ]
  have h := P.unitPoint_stabilizer_sign_of_isPos hx hm σ (-α) hσneg hneg
  have hback (s : Bool)
      (hh : rationalConjugate k K G σ (x (-α)).unitPoint = ((x (-α)).changeSign s).unitPoint) :
      rationalConjugate k K G σ (x α).unitPoint = ((x α).changeSign s).unitPoint := by
    have hh' := P.unitPoint_opposite_rationalConjugate hx σ hσneg s hh
    rw [show -(-α) = α from neg_neg α] at hh'
    exact hh'
  refine ⟨fun hns => ?_, fun δ δ' hd => ?_⟩
  · have hp := h.1 (fun e e' he => hns (-e) (-e') (by
      have he' := he.neg
      rw [show -(-α) = α from neg_neg α] at he'
      exact he'))
    simpa only [SplitPinning.RootParametrization.changeSign_unitPoint, ite_false, Bool.false_eq_true]
      using hback false (by simpa only [SplitPinning.RootParametrization.changeSign_unitPoint,
        ite_false, Bool.false_eq_true] using hp)
  · have hp := h.2 (-δ) (-δ') hd.neg
    rw [P.rootIndexAction_neg, neg_inj] at hp
    by_cases hδ : P.rootIndexAction σ δ = δ <;> simp only [hδ, ite_true, ite_false] at hp ⊢
    · simpa only [SplitPinning.RootParametrization.changeSign_unitPoint, ite_false,
        Bool.false_eq_true] using hback false (by
          simpa only [SplitPinning.RootParametrization.changeSign_unitPoint, ite_false,
            Bool.false_eq_true] using hp)
    · simpa only [SplitPinning.RootParametrization.changeSign_unitPoint, ite_true] using
        hback true (by simpa only [SplitPinning.RootParametrization.changeSign_unitPoint,
          ite_true] using hp)

end GaloisCompatiblePinningData
end Langlands.GroupScheme
