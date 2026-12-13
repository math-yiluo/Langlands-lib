import Langlands.Geometry.EtaleFrobeniusPointSheetCounit
import WeilConjectures.TraceFormula.BaseChangeCoherence
import WeilConjectures.TraceFormula.SourceExchangeCoherence
import WeilConjectures.SixFunctors.NearbyCycles.ExchangeCoherence

/-! # Evaluation after proper base change on a point fibre -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory Limits
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open LambdaAdicRealization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "U[" f "]" => boundedConstructibleUpperStar Λ ℓ f
local notation "L[" f "]" => boundedConstructibleLowerShriek ℓ f
local notation "R[" f "]" => boundedConstructibleLowerStar ℓ f
local notation "I[" f "]" => boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ f
local notation "B[" f "]" => boundedConstructibleUpperStarLowerStarAdjunction ℓ f
local notation "C[" f ", " g "]" => boundedConstructibleUpperStarComp Λ ℓ f g
local notation "BC[" s "]" => boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ s
local notation "S[" s "]" => boundedConstructiblePullbackSquareComparison Λ ℓ s
local notation "D[" w "]" => boundedConstructibleUpperStarCompOfEq ℓ w

variable {X Y Z : SeparatedFiniteType Ω} {W : Over (Spec (.of Ω))}
  [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] [IsSeparated W.hom]
  (a : Z.base ⟶ Y.base) (p : Z.base ⟶ W) (f : Y.base ⟶ X.base)
  (x : W ⟶ X.base) (b : W ⟶ Z.base)

set_option maxHeartbeats 850000 in
private theorem section_paste (sq : CommSq a p f x) (w : b ≫ p = 𝟙 W)
    (h : (b ≫ a) ≫ f = x) (M : Realized ℓ X.base.left) :
    (boundedConstructibleUpperStarId Λ ℓ W).inv.app ((U[x]).obj M) ≫
        eqToHom (congrArg (fun q => (U[q]).obj ((U[x]).obj M)) w.symm) ≫
        (C[b, p]).hom.app ((U[x]).obj M) ≫
        (U[b]).map ((S[sq]).hom.app M) =
      eqToHom (congrArg (fun q => (U[q]).obj M) h.symm) ≫ (C[b ≫ a, f]).hom.app M ≫
        (C[b, a]).hom.app ((U[f]).obj M) := by
  have hw := boundedConstructibleUpperStarComp_hom_app_eqToHom_id Λ ℓ w x M
  have hu := boundedConstructibleUpperStarComp_assoc_app Λ ℓ b p x M
  have hv := boundedConstructibleUpperStarComp_assoc_app Λ ℓ b a f M
  have ht := boundedConstructibleUpperStarComp_hom_app_map_eqToHom ℓ Λ sq.w.symm b M
  rw [← cancel_epi ((C[b ≫ p, x]).hom.app M ≫
    eqToHom (congrArg (fun q => (U[q]).obj ((U[x]).obj M)) w) ≫
    (boundedConstructibleUpperStarId Λ ℓ W).hom.app ((U[x]).obj M))]
  conv_rhs => rw [hw]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, boundedConstructiblePullbackSquareComparison_hom_app, Functor.map_comp]
  rw [reassoc_of% hu, ← (U[b]).map_comp_assoc, Iso.hom_inv_id_app, (U[b]).map_id,
    Category.id_comp, reassoc_of% ht, hv]
  simp only [eqToHom_trans_assoc]

private theorem compOfEq_app {V W T : Over (Spec (.of Ω))}
    [LocallyOfFiniteType V.hom] [QuasiCompact V.hom] [IsSeparated V.hom]
    [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] [IsSeparated W.hom]
    [LocallyOfFiniteType T.hom] [QuasiCompact T.hom] [IsSeparated T.hom]
    {u : V ⟶ W} {v : W ⟶ T} {r : V ⟶ T} (w : u ≫ v = r) (M : Realized ℓ T.left) :
    (D[w]).hom.app M = eqToHom (congrArg (fun q => (U[q]).obj M) w.symm) ≫
      (C[u, v]).hom.app M := by
  subst r
  simp [boundedConstructibleUpperStarCompOfEq]

set_option maxHeartbeats 600000 in
private theorem section_paste_comp (sq : CommSq a p f x) (w : b ≫ p = 𝟙 W)
    (h : (b ≫ a) ≫ f = x) (M : Realized ℓ X.base.left) :
    (boundedConstructibleUpperStarId Λ ℓ W).inv.app ((U[x]).obj M) ≫
        (D[w]).hom.app ((U[x]).obj M) ≫ (U[b]).map ((S[sq]).hom.app M) =
      (D[h]).hom.app M ≫ (C[b, a]).hom.app ((U[f]).obj M) := by
  rw [compOfEq_app, compOfEq_app, Category.assoc, Category.assoc]
  exact section_paste a p f x b sq w h M

set_option maxHeartbeats 650000 in
private theorem section_exchange (sq : CommSq a p f x) (w : b ≫ p = 𝟙 W)
    (h : (b ≫ a) ≫ f = x) (K : Realized ℓ Y.base.left)
    (bc : (U[x]).obj ((R[f]).obj K) ⟶ (R[p]).obj ((U[a]).obj K))
    (hc : (U[p]).map bc ≫ (B[p]).counit.app ((U[a]).obj K) =
      (S[sq]).hom.app ((R[f]).obj K) ≫ (U[a]).map ((B[f]).counit.app K)) :
    bc ≫
        (boundedConstructibleUpperStarId Λ ℓ W).inv.app ((R[p]).obj ((U[a]).obj K)) ≫
        (D[w]).hom.app ((R[p]).obj ((U[a]).obj K)) ≫
        (U[b]).map ((B[p]).counit.app ((U[a]).obj K)) =
      (D[h]).hom.app ((R[f]).obj K) ≫ (U[b ≫ a]).map ((B[f]).counit.app K) ≫
        (C[b, a]).hom.app K := by
  have hn := (C[b, a]).hom.naturality ((B[f]).counit.app K)
  simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at hn
  have e := (D[w]).hom.naturality bc
  have ei := (boundedConstructibleUpperStarId Λ ℓ W).inv.naturality bc
  simp only [Functor.id_map, Functor.comp_map, Functor.comp_obj] at e ei
  rw [reassoc_of% ei, reassoc_of% e, ← (U[b]).map_comp, hc, (U[b]).map_comp,
    reassoc_of% section_paste_comp a p f x b sq w h, hn]

private theorem comp_transport {E : Type*} [Category E] {M N P Q T : E}
    {u : M ⟶ N} {v : M ⟶ P} {i : N ⟶ Q} {c : P ⟶ Q} {e : N ⟶ T} {d : Q ⟶ T} {r : P ⟶ T}
    (he : e = i ≫ d) (hu : u ≫ i = v ≫ c) (hc : c ≫ d = r) : u ≫ e = v ≫ r := by
  rw [he, ← Category.assoc, hu, Category.assoc, hc]

set_option maxHeartbeats 150000 in
private theorem bc_counit (K : Realized ℓ Y.base.left)
    (θ : U[x] ⋙ U[p] ≅ U[f] ⋙ U[a]) (bc : R[f] ⋙ U[x] ⟶ U[a] ⋙ R[p])
    (hbc : bc = Adjunction.exchangeRight (B[f]) (B[p]) θ) :
    (U[p]).map (bc.app K) ≫ (B[p]).counit.app ((U[a]).obj K) =
      θ.hom.app ((R[f]).obj K) ≫ (U[a]).map ((B[f]).counit.app K) := by
  exact Adjunction.exchangeRight_app_comp_counit' (B[f]) (B[p]) θ bc hbc K

set_option maxHeartbeats 500000 in
private theorem section_proper [IsProper f.left] [IsProper p.left]
    (sq : IsPullback a p f x) (w : b ≫ p = 𝟙 W)
    (h : (b ≫ a) ≫ f = x) (K : Realized ℓ Y.base.left)
    (ev : (L[p]).obj ((U[a]).obj K) ⟶ (U[b]).obj ((U[a]).obj K))
    (hev : ev = (I[p]).hom.app ((U[a]).obj K) ≫
        (boundedConstructibleUpperStarId Λ ℓ W).inv.app ((R[p]).obj ((U[a]).obj K)) ≫
        (D[w]).hom.app ((R[p]).obj ((U[a]).obj K)) ≫
        (U[b]).map ((B[p]).counit.app ((U[a]).obj K))) :
    (BC[sq]).app K ≫ ev =
      (U[x]).map ((I[f]).hom.app K) ≫ (D[h]).hom.app ((R[f]).obj K) ≫
        (U[b ≫ a]).map ((B[f]).counit.app K) ≫ (C[b, a]).hom.app K := by
  exact comp_transport hev
    (boundedConstructibleLowerShriekBaseChange_padicAlgCl_of_isProper ℓ sq K)
    (section_exchange a p f x b sq.toCommSq w h K _ (bc_counit a p f x K _ _
      (boundedConstructibleBaseChange_eq_exchangeRight ℓ sq.toCommSq)))

/-- Proper base change followed by evaluation at a section computes the original counit
at the corresponding lift of the point. -/
def PointSheetBaseChangeStatement {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)] {X Y Z : SeparatedFiniteType Ω}
    (a : Z.base ⟶ Y.base) (f : Y.base ⟶ X.base) [IsProper f.left]
    (x : RationalPoint X.base) [IsProper (toPoint Z.base).left]
    (sq : IsPullback a (toPoint Z.base) f x) (b : RationalPoint Z.base) [IsProper b.left]
    (h : (b ≫ a) ≫ f = x) (K : Realized ℓ Y.base.left) : Prop :=
  (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq).app K ≫
      pointSheetEvaluation b
        ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ a).obj K) =
    (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ x).map
        ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ f).hom.app K) ≫
      (boundedConstructibleUpperStarCompOfEq ℓ h).hom.app
        ((boundedConstructibleLowerStar ℓ f).obj K) ≫
      (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (b ≫ a)).map
        ((boundedConstructibleUpperStarLowerStarAdjunction ℓ f).counit.app K) ≫
      (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ b a).hom.app K

set_option maxHeartbeats 650000 in
theorem baseChange_comp_pointSheetEvaluation [IsProper f.left]
    (x : RationalPoint X.base) [IsProper (toPoint Z.base).left]
    (sq : IsPullback a (toPoint Z.base) f x) (b : RationalPoint Z.base) [IsProper b.left]
    (h : (b ≫ a) ≫ f = x) (K : Realized ℓ Y.base.left) :
    (BC[sq]).app K ≫ pointSheetEvaluation b ((U[a]).obj K) =
      (U[x]).map ((I[f]).hom.app K) ≫ (D[h]).hom.app ((R[f]).obj K) ≫
        (U[b ≫ a]).map ((B[f]).counit.app K) ≫ (C[b, a]).hom.app K := by
  exact section_proper a (toPoint Z.base) f x b sq (toPoint_ext _ _) h K _
    (pointSheetEvaluation_eq_counit b ((U[a]).obj K))

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
