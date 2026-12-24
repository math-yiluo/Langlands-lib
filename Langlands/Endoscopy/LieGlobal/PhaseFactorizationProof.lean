import Langlands.Endoscopy.LieGlobal.PhaseFactorization
import Langlands.Endoscopy.LieGlobal.FinitePhaseProof

/-! # Splitting off finite coordinates and evaluating the remaining Weil index -/

noncomputable section
open scoped Classical Topology

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic
open Global.RankinSelbergGlobal.SchwartzBruhatProof Global.HeckeFunctionalEquation
open HarmonicAnalysis Theta

universe u w
namespace PhaseFactorization

/-- Restrict a character of second degree along an orthogonal summand. -/
private theorem summand {X : Type u} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [CompactOpenExhaustion X] {q : X → ℂ}
    (hq : IsCharacterOfSecondDegree q)
    {Y : Type w} [AddCommGroup Y] [TopologicalSpace Y]
    (i : Y →+ X) (p : X → Y) (hi : Continuous i) (hp : Continuous p) (hpi : ∀ y, p (i y) = y)
    (ho : ∀ x y, secondDegreeBicharacter q (i (p x)) (i y) = secondDegreeBicharacter q x (i y)) :
    CompactOpenExhaustion Y ∧ IsCharacterOfSecondDegree (fun y => q (i y)) := by
  have hp0 : p 0 = 0 := by simpa using hpi 0
  have hc (L : AddSubgroup X) (hc : IsCompact (L : Set X)) (hl : IsOpen (L : Set X)) :
      IsCompact (L.comap i : Set Y) := by
    apply (hc.image hp).of_isClosed_subset ((AddSubgroup.isClosed_of_isOpen L hl).preimage hi)
    exact fun y hy => ⟨i y, hy, hpi y⟩
  have he := hq.isSelfDualBicharacter
  have hb (x y : Y) : secondDegreeBicharacter (fun y => q (i y)) x y =
      secondDegreeBicharacter q (i x) (i y) := by simp only [secondDegreeBicharacter, map_add]
  have ho' (x : X) (y : Y) : secondDegreeBicharacter (fun y => q (i y)) (p x) y =
      secondDegreeBicharacter q x (i y) := (hb _ _).trans (ho _ _)
  constructor
  · constructor
    · intro K hK
      obtain ⟨L, hL, hL', hsub⟩ := CompactOpenExhaustion.exists_superset _ (hK.image hi)
      exact ⟨L.comap i, hc L hL hL', hL'.preimage hi, fun y hy => hsub ⟨y, hy, rfl⟩⟩
    · intro U hU
      obtain ⟨L, hL, hL', hsub⟩ := CompactOpenExhaustion.exists_subset (p ⁻¹' U)
        (hp.continuousAt.preimage_mem_nhds (hp0.symm ▸ hU))
      refine ⟨L.comap i, hc L hL hL', hL'.preimage hi, fun y hy => ?_⟩
      simpa only [Set.mem_preimage, hpi] using hsub (show i y ∈ L from hy)
  · refine ⟨fun y => hq.norm_eq_one _, hq.isLocallyConstant.comp_continuous hi, ?_⟩
    constructor
    · intro x x' y
      simp only [hb, map_add, he.map_add_left]
    · exact fun x y => (hb x y).trans ((he.symm _ _).trans (hb y x).symm)
    · exact fun x y => by rw [hb, he.norm_eq_one]
    · simp only [hb]
      exact he.isLocallyConstant.comp_continuous
        ((hi.comp continuous_fst).prodMk (hi.comp continuous_snd))
    · intro U hU
      obtain ⟨K, hK, hsub⟩ := he.small (p ⁻¹' U)
        (hp.continuousAt.preimage_mem_nhds (hp0.symm ▸ hU))
      refine ⟨p '' K, hK.image hp, fun y hy => ?_⟩
      have hy' := hsub (i y) fun x hx => (ho' x y).symm.trans (hy _ ⟨x, hx, rfl⟩)
      simpa only [Set.mem_preimage, hpi] using hy'
    · intro U hU
      obtain ⟨K, hK, hsub⟩ := he.big (p ⁻¹' U)
        (hp.continuousAt.preimage_mem_nhds (hp0.symm ▸ hU))
      exact ⟨p '' K, hK.image hp, fun y hy =>
        ⟨i y, hsub (i y) (fun x hx => (ho' x y).symm.trans (hy _ hx)), hpi y⟩⟩

variable {k : Type u} [Field k] [NumberField k]

local instance : T2Space (FiniteAdeles k) := t2Space_finiteAdeles k
local instance : SecondCountableTopology (FiniteAdeles k) := finiteAdeles_secondCountableTopology k
local instance : LocallyCompactSpace (FiniteAdeles k) := finiteAdeles_locallyCompactSpace k
local instance (v : FinitePlace k) : SecondCountableTopology (FiniteCompletion k v) :=
  finiteCompletion_secondCountableTopology k v
local instance (v : FinitePlace k) : LocallyCompactSpace (FiniteCompletion k v) :=
  (isCompact_adicCompletionIntegers k v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers k).zero_mem)

private def emb (v : FinitePlace k) : FiniteCompletion k v →+ FiniteAdeles k :=
  (AddMonoidHom.snd _ _).comp (finiteAdditiveInclusion k v)

private theorem cont_emb (v : FinitePlace k) : Continuous (emb v) :=
  (continuous_finiteAdditiveInclusion k v).snd

private theorem emb_same (v : FinitePlace k) (x : FiniteCompletion k v) : emb v x v = x := by
  exact Pi.single_eq_same (M := FiniteCompletion k) v x

private theorem emb_ne (v : FinitePlace k) (x : FiniteCompletion k v) {w : FinitePlace k}
    (h : w ≠ v) : emb v x w = 0 := by
  exact Pi.single_eq_of_ne (M := FiniteCompletion k) h x

private theorem emb_mul (v : FinitePlace k) (x : FiniteCompletion k v) (y : FiniteAdeles k) :
    emb v x * y = emb v (x * y v) :=
  (RestrictedProduct.single_mul (fun w : FinitePlace k => w.adicCompletionIntegers k) v x y).symm

variable (ψ : AddChar (Adeles k) ℂ) (hψ : IsStandardAdditiveCharacter k ψ)

private theorem phase_emb (v : FinitePlace k) (x : FiniteCompletion k v) :
    finiteHalfPhase ψ (emb v x) = localHalfPhase ψ v x := by
  unfold finiteHalfPhase
  rw [emb_mul, emb_same, mul_comm, emb_mul, mul_comm]
  rfl

include hψ in
private theorem local_summand (v : FinitePlace k) : CompactOpenExhaustion (FiniteCompletion k v) ∧
    IsCharacterOfSecondDegree (localHalfPhase ψ v) := by
  obtain ⟨h, hq, he, -⟩ := finitePhase ψ hψ
  rw [show localHalfPhase ψ v = (fun x => finiteHalfPhase ψ (emb v x)) from
    (funext (phase_emb ψ v)).symm]
  refine summand hq (emb v) (fun a => a v) (cont_emb v) (RestrictedProduct.continuous_eval v)
    (emb_same v) ?_
  intro x y
  rw [he]
  dsimp only
  rw [mul_comm, emb_mul, emb_same, mul_comm x, emb_mul]

private def away (S : Finset (FinitePlace k)) : AddSubgroup (FiniteAdeles k) where
  carrier := {x | ∀ v ∈ S, x v = 0}
  zero_mem' _ _ := rfl
  add_mem' := by
    intro x y hx hy v hv
    change x v + y v = 0
    rw [hx v hv, hy v hv, zero_add]
  neg_mem' := by
    intro x hx v hv
    change -(x v) = 0
    rw [hx v hv, neg_zero]

private theorem away_closed (S : Finset (FinitePlace k)) : IsClosed (away S : Set (FiniteAdeles k)) := by
  have h (v : FinitePlace k) : IsClosed {x : FiniteAdeles k | x v = 0} :=
    isClosed_eq (RestrictedProduct.continuous_eval v) continuous_const
  change IsClosed {x : FiniteAdeles k | ∀ v ∈ S, x v = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun _ : v ∈ S => h v

local instance (S : Finset (FinitePlace k)) : LocallyCompactSpace (away S) :=
  (away_closed S).isClosedEmbedding_subtypeVal.locallyCompactSpace

local instance (S : Finset (FinitePlace k)) : SecondCountableTopology (away S) :=
  (away_closed S).isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology

private def mask (S : Finset (FinitePlace k)) : FiniteAdeles k :=
  ⟨fun v => if v ∈ S then 0 else 1, Filter.Eventually.of_forall fun v => by
    by_cases hv : v ∈ S <;> simp [hv]⟩

private def erase (S : Finset (FinitePlace k)) (x : FiniteAdeles k) : away S :=
  ⟨mask S * x, fun v hv => by
    change (if v ∈ S then (0 : FiniteCompletion k v) else 1) * x v = 0
    simp [hv]⟩

private theorem erase_off {S : Finset (FinitePlace k)} {v : FinitePlace k} (hv : v ∉ S)
    (x : FiniteAdeles k) : (erase S x).val v = x v := by
  change (if v ∈ S then (0 : FiniteCompletion k v) else 1) * x v = x v
  simp [hv]

private theorem erase_mul (S : Finset (FinitePlace k)) (x : FiniteAdeles k) (y : away S) :
    (erase S x).val * y.val = x * y.val := by
  ext v : 1
  change (erase S x).val v * y.val v = x v * y.val v
  by_cases hv : v ∈ S
  · simp [y.prop v hv]
  · rw [erase_off hv]

private def awayPhase (S : Finset (FinitePlace k)) (x : away S) : ℂ := finiteHalfPhase ψ x.val

include hψ in
private theorem away_summand (S : Finset (FinitePlace k)) : CompactOpenExhaustion (away S) ∧
    IsCharacterOfSecondDegree (awayPhase ψ S) := by
  obtain ⟨h, hq, he, -⟩ := finitePhase ψ hψ
  refine summand hq (away S).subtype (erase S) continuous_subtype_val
    ((continuous_const.mul continuous_id).subtype_mk _) ?_ ?_
  · intro y
    apply Subtype.ext
    ext v : 1
    by_cases hv : v ∈ S
    · exact ((erase S y.val).prop v hv).trans (y.prop v hv).symm
    · exact erase_off hv y.val
  · intro x y
    rw [he]
    exact congrArg (finiteCharacter k ψ) (erase_mul S x y)

private def awayEmpty : away (∅ : Finset (FinitePlace k)) ≃ₜ+ FiniteAdeles k where
  toFun x := x.val
  invFun x := ⟨x, fun _ hv => (Finset.notMem_empty _ hv).elim⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

private def split {S : Finset (FinitePlace k)} {v : FinitePlace k} (hv : v ∉ S) :
    (FiniteCompletion k v × away (insert v S)) ≃ₜ+ away S where
  toFun a := ⟨emb v a.1 + a.2.val, fun w hw => by
    change emb v a.1 w + a.2.val w = 0
    rw [emb_ne v _ (show w ≠ v from fun h => hv (h ▸ hw)),
      a.2.prop w (Finset.mem_insert_of_mem hw), zero_add]⟩
  invFun y := (y.val v, ⟨y.val - emb v (y.val v), fun w hw => by
    change y.val w - emb v (y.val v) w = 0
    by_cases h : w = v
    · subst w
      rw [emb_same, sub_self]
    · rw [emb_ne v _ h, y.prop w ((Finset.mem_insert.mp hw).resolve_left h), sub_zero]⟩)
  map_add' := by
    intro a b
    apply Subtype.ext
    change emb v (a.1 + b.1) + (a.2.val + b.2.val) = _
    rw [map_add, add_add_add_comm]
    rfl
  left_inv := by
    intro a
    have h : (emb v a.1 + a.2.val) v = a.1 := by
      change emb v a.1 v + a.2.val v = a.1
      rw [emb_same, a.2.prop v (Finset.mem_insert_self _ _), add_zero]
    refine Prod.ext h (Subtype.ext ?_)
    change emb v a.1 + a.2.val - emb v ((emb v a.1 + a.2.val) v) = _
    rw [h, add_sub_cancel_left]
  right_inv := by
    intro y
    apply Subtype.ext
    exact add_sub_cancel _ _
  continuous_toFun := ((cont_emb v |>.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := by
    have he : Continuous (fun y : away S => y.val v) :=
      (RestrictedProduct.continuous_eval v).comp continuous_subtype_val
    exact he.prodMk ((continuous_subtype_val.sub ((cont_emb v).comp he)).subtype_mk _)

include hψ in
private theorem split_index {S : Finset (FinitePlace k)} {v : FinitePlace k} (hv : v ∉ S) :
    weilIndex (awayPhase ψ S) = weilIndex (localHalfPhase ψ v) *
      weilIndex (awayPhase ψ (insert v S)) := by
  obtain ⟨h1, hl⟩ := local_summand ψ hψ v
  obtain ⟨h2, ha⟩ := away_summand ψ hψ S
  obtain ⟨h3, hb⟩ := away_summand ψ hψ (insert v S)
  let : CompactOpenExhaustion (FiniteCompletion k v × away (insert v S)) := CompactOpenExhaustion.prod
  rw [← weilIndex_comp_addEquiv ha (split hv), ← weilIndex_prod hl hb]
  congr 1
  funext a
  change finiteHalfPhase ψ (emb v a.1 + a.2.val) = _
  obtain ⟨-, hq, he, -⟩ := finitePhase ψ hψ
  rw [hq.map_add, phase_emb, he]
  dsimp only
  rw [emb_mul, a.2.prop v (Finset.mem_insert_self _ _), mul_zero, map_zero,
    finiteCharacter_zero, mul_one]
  rfl

include hψ in
private theorem split_finset (S : Finset (FinitePlace k)) :
    weilIndex (finiteHalfPhase ψ) = (∏ v ∈ S, weilIndex (localHalfPhase ψ v)) *
      weilIndex (awayPhase ψ S) := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨h, hq, -⟩ := finitePhase ψ hψ
    have h' := (away_summand ψ hψ ∅).1
    rw [Finset.prod_empty, one_mul]
    exact (weilIndex_comp_addEquiv hq awayEmpty).symm
  | @insert v S hv ih =>
    rw [ih, split_index ψ hψ hv, Finset.prod_insert hv]
    ac_rfl

private theorem erase_mem (S : Finset (FinitePlace k)) {m : FinitePlace k →₀ ℤ}
    {x : FiniteAdeles k} (hx : x ∈ finiteLattice m) : (erase S x).val ∈ finiteLattice m := by
  intro v
  by_cases hv : v ∈ S
  · rw [(erase S x).prop v hv]
    exact zero_mem _
  · rw [erase_off hv]
    exact hx v

include hψ in
private theorem away_trivial : ∃ S : Finset (FinitePlace k),
    ∀ T : Finset (FinitePlace k), S ⊆ T → weilIndex (awayPhase ψ T) = 1 := by
  obtain ⟨-, hq, he, -⟩ := finitePhase ψ hψ
  obtain ⟨m, hm⟩ := exists_finiteLattice_subset
    ((hq.isLocallyConstant.isOpen_fiber 1).mem_nhds hq.map_zero)
  let n := conductorDivisor ψ hψ - m
  refine ⟨m.support ∪ n.support, fun T hT => ?_⟩
  obtain ⟨h, hq'⟩ := away_summand ψ hψ T
  let L := (finiteLattice m).comap (away T).subtype
  have hc : IsCompact (L : Set (away T)) :=
    (away_closed T).isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_finiteLattice m)
  have ho : IsOpen (L : Set (away T)) :=
    (isOpen_finiteLattice m).preimage continuous_subtype_val
  have hL (x) (hx : x ∈ L) : awayPhase ψ T x = 1 := hm (show x.val ∈ finiteLattice m from hx)
  refine weilIndex_eq_one hq' hc ho hL (le_antisymm ?_ (hq'.subset_annihilator hL))
  intro y hy
  have hn : y.val ∈ finiteLattice n := by
    apply (forall_finiteCharacter_eq_one_iff ψ hψ m y.val).mp
    intro x hx
    have hh : secondDegreeBicharacter (finiteHalfPhase ψ) (erase T x).val y.val = 1 :=
      hy (erase T x) (erase_mem T hx)
    rw [he] at hh
    simpa only [erase_mul] using hh
  change y.val ∈ finiteLattice m
  intro v
  by_cases hv : v ∈ T
  · rw [y.prop v hv]
    exact zero_mem _
  · have hm0 := Finsupp.notMem_support_iff.mp (show v ∉ m.support from
      fun h => hv (hT (Finset.mem_union_left _ h)))
    have hn0 := Finsupp.notMem_support_iff.mp (show v ∉ n.support from
      fun h => hv (hT (Finset.mem_union_right _ h)))
    rw [hm0, ← hn0]
    exact hn v

end PhaseFactorization

open PhaseFactorization

theorem phaseFactorization : PhaseFactorizationStatement.{u} := by
  intro k _ _ ψ hψ
  refine ⟨fun v => (local_summand ψ hψ v).2, ?_⟩
  obtain ⟨S, hS⟩ := away_trivial ψ hψ
  refine ⟨S, fun v hv => ?_, fun T hT => ?_⟩
  · have h := split_index ψ hψ hv
    rw [hS S (Finset.Subset.refl _), hS (insert v S) (Finset.subset_insert _ _), mul_one] at h
    exact h.symm
  · have h := split_finset ψ hψ T
    rw [hS T hT, mul_one] at h
    exact h.symm

end Langlands.Endoscopy.LieGlobal
