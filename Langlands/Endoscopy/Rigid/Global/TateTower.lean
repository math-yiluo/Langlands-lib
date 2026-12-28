import Langlands.Endoscopy.Rigid.Global.RatioCorrection
import Langlands.ClassFieldTheory.Global.IdeleCohomologyTower

/-! # Idèle entries and global components in a tower of indices -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index.TateTower

open NumberField Galois GaloisCohomology ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality RatioCorrection
open scoped NumberField

universe u

attribute [local instance] quotientIdeleAction quotientClassAction

variable {F : Type u} [Field F] [NumberField F]
    {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i j : Index F} (h : i ≤ j)

local notation "K" => AlgebraicClosure F
local notation "E" => i.field
local notation "L" => j.field
local notation "J" => IdeleGroup (𝓞 L) L
local notation "C" => IdeleClassGroup (𝓞 L) L
local notation "Q" => j.level.Quot
local notation "W" => i.PlacesAbove ι

omit [NumberField F] in
include h in
theorem field_le : i.field ≤ j.field := by
  intro x hx σ
  exact hx ⟨σ.val, h.1.1 σ.property⟩

/-- Weighted product of entries at the larger level, indexed by the smaller places. -/
def weighted {A : Type*} [CommMonoid A] (f : j.PlacesAbove ι → A) (w : W) : A :=
  ∏ s ∈ fibre h.1 (Quotient.out w.2 : i.level.Quot), f (placeOver h s w.1)

theorem weighted_class (x : j.TateValue ι) (b : j.PlacesAbove ι) (w : W) :
    j.classMap (weighted h x.val w) =
      j.classMap (x.val b) ^ (fibre h.1 1).card := by
  rw [weighted, map_prod, ← card_fibre h.1 (Quotient.out w.2 : i.level.Quot) 1]
  refine Eq.trans ?_ (Finset.prod_const (j.classMap (x.val b)))
  exact Finset.prod_congr rfl fun _ _ => x.class_eq _ _

private theorem product_ratio {A : Type*} [CommGroup A] (f : j.PlacesAbove ι → A)
    (b : j.PlacesAbove ι) (w : W) :
    weighted h (fun z => f z / f b) w = weighted h f w / f b ^ (fibre h.1 1).card := by
  rw [weighted, Finset.prod_div_distrib, Finset.prod_const, card_fibre h.1 _ 1]
  rfl

theorem presents_weighted (x : j.TateValue ι) (b : j.PlacesAbove ι) :
    Presents (j := j) (weighted h x.val) (pushRatios ι h (TateValue.toRatios x)) := by
  let ρ := Units.map (algebraMap L K).toMonoidHom
  let z (a : j.PlacesAbove ι) := x.ratio a b
  have hz : TateValue.toRatios x = PlaceRatios.ofFunction (fun a => ρ (z a)) := by
    refine Subtype.ext (funext fun a => funext fun d => ?_)
    change ρ (x.ratio a d) = ρ (x.ratio a b) / ρ (x.ratio d b)
    rw [← map_div, TateValue.ratio_div]
  rw [hz, pushRatios_ofFunction]
  intro a d
  refine ⟨weighted h z a / weighted h z d, ?_, ?_⟩
  · have he (w : W) : IdeleGroup.unitEmbedding (𝓞 L) L (weighted h z w) =
        weighted h x.val w / x.val b ^ (fibre h.1 1).card := by
      rw [← product_ratio h x.val b w, weighted, weighted, map_prod]
      exact Finset.prod_congr rfl fun _ _ => x.ratio_spec _ _
    rw [map_div, he, he, div_div_div_cancel_right]
  · change ρ _ = weighted h (fun a => ρ (z a)) a / weighted h (fun a => ρ (z a)) d
    simp only [map_div, weighted, map_prod]

private theorem card_quotient (k : Index F) :
    Fintype.card k.level.Quot = Module.finrank F k.field := by
  rw [Fintype.card_congr k.galEquiv.toEquiv, ← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank F k.field

variable [Algebra i.field j.field] [IsScalarTower F i.field j.field]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 600000 in
theorem card_kernel : (fibre h.1 1).card = Module.finrank E L := by
  classical
  have hs : ∑ _q : Q, (1 : ℕ) = ∑ _r : i.level.Quot, (fibre h.1 1).card := by
    rw [← Finset.sum_fiberwise Finset.univ (quotMap h.1)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← card_fibre h.1 r 1, Finset.sum_const, smul_eq_mul, mul_one]
    rfl
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    smul_eq_mul, smul_eq_mul, mul_one, card_quotient i, card_quotient j,
    ← Module.finrank_mul_finrank F E L] at hs
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hs.symm

variable [IsScalarTower i.field j.field (AlgebraicClosure F)]

theorem restrict (q : Q) :
    AlgEquiv.restrictNormalHom E (j.galEquiv q) = i.galEquiv (quotMap h.1 q) := by
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
  refine AlgEquiv.ext fun x => (algebraMap E K).injective ?_
  rw [IsScalarTower.algebraMap_apply E L K]
  refine (congrArg (algebraMap L K)
    (AlgEquiv.restrictNormal_commutes (j.galEquiv (QuotientGroup.mk σ)) E x)).trans ?_
  exact (quotientEquivGal_mk_apply j.level.subgroup σ (algebraMap E L x)).trans
    ((congrArg σ (IsScalarTower.algebraMap_apply E L K x).symm).trans
      (quotientEquivGal_mk_apply i.level.subgroup σ x).symm)

theorem include_smul (q : Q) (a : IdeleGroup (𝓞 E) E) :
    ideleInclusion (quotMap h.1 q • a) = q • (ideleInclusion («L» := L) a) := by
  change ideleInclusion (relativeIdeleAut F E (i.galEquiv (quotMap h.1 q)) a) = _
  rw [← restrict h q]
  exact ideleInclusion_relativeIdeleAut F E L _ _

omit [IsScalarTower F i.field j.field] in
theorem presents_lower (x : i.TateValue ι) :
    Presents (j := j) (fun w => ideleInclusion (x.val w)) (TateValue.toRatios x) := by
  intro w a
  refine ⟨Units.map (algebraMap E L).toMonoidHom (x.ratio w a), ?_, ?_⟩
  · rw [← ideleInclusion_diagonal, x.ratio_spec, map_div]
  · exact Units.ext (IsScalarTower.algebraMap_apply E L K _).symm

theorem global_comparison (c : i.TateCocycle ι) (d : j.TateCocycle ι)
    (hc : c.IsFundamental) (hd : d.IsFundamental) (a : W) (b : j.PlacesAbove ι) :
    ∃ t : Q → C, ∀ q r w,
      j.classMap (ideleInclusion ((c (quotMap h.1 q, quotMap h.1 r)).val w)) * t (q * r) =
        t q * (q • t r) * j.classMap (weighted h (d (q, r)).val w) := by
  obtain ⟨t, ht⟩ := tateFamily_spec.{u}.2.2.1 F E L (c.globalComponent a)
    (d.globalComponent b) (hc.1 a) (hd.1 b)
  refine ⟨fun q => t (j.galEquiv q), fun q r w => ?_⟩
  have e := ht (j.galEquiv q) (j.galEquiv r)
  rw [restrict h, restrict h, c.globalComponent_apply a w,
    d.globalComponent_apply b b, ← card_kernel h] at e
  rw [weighted_class h _ b]
  rw [← map_mul] at e
  exact e

/-- The global comparison supplies the common class needed to turn a comparison
of idèle entries into a comparison in geometric coefficients. -/
theorem ratios_of_entries (c : i.TateCocycle ι) (d : j.TateCocycle ι)
    (hc : c.IsFundamental) (hd : d.IsFundamental) (a : W) (b : j.PlacesAbove ι)
    (t : Q → W → J)
    (ht : ∀ q r w, ideleInclusion ((c (quotMap h.1 q, quotMap h.1 r)).val w) * t (q * r) w =
      t q w * (q • t r (i.shift ι (quotMap h.1 q)⁻¹ w)) * weighted h (d (q, r)).val w) :
    ∃ u : Q → i.PlaceRatios ι, ∀ (σ : Gal(K/F)) (r : Q),
      c.ratioComponent.a (i.quotient σ) (quotMap h.1 r) * u (j.quotient σ * r) =
        u (j.quotient σ) * (σ • u r) * pushRatios ι h (d.ratioComponent.a (j.quotient σ) r) := by
  obtain ⟨s, hs⟩ := global_comparison h c d hc hd a b
  exact comparison h a
    (fun q r w => ideleInclusion ((c (quotMap h.1 q, quotMap h.1 r)).val w))
    (fun q r => weighted h (d (q, r)).val)
    (fun q r => c.ratioComponent.a (quotMap h.1 q) (quotMap h.1 r))
    (fun q r => pushRatios ι h (d.ratioComponent.a q r))
    (fun _ _ => presents_lower _) (fun _ _ => presents_weighted h _ b) s t hs ht

end Langlands.Endoscopy.Rigid.Global.Index.TateTower
