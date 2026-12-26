import Langlands.Stabilization.Global.RestrictedHecke
import Langlands.Global.AdelicL2CommonLevel
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompositionEvaluation

/-! # Decomposing symmetric tests without separating the infinite places -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace

namespace Langlands.Stabilization.Global
namespace HeckeData

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {D : HeckeData F G} {σ : Symmetries F G}

local notation "A" => AdelicGroupPoints F G
local notation "H" => (D.symmetric σ)
local notation "P" => FinitePlace F
local notation:max "V" p:max => PlaceGroupPoints F G (Sum.inr p)
local notation:max "evalAt" p:max => atPlace F G (Sum.inr p)

private def sectionAt (p : P) (f : H) (y : awayKernel F G {.inr p}) (a : V p) : ℂ :=
  f.val (ofPlace F G (.inr p) a * y.val)

/-- All sections of one test at one place lie in a common finite-dimensional
subspace of the local tests. -/
private theorem finiteSections (ht : PlaceTestsStatement)
    (hp : StandardModel.FinitePlaceProductStatement) (p : P) (h : D.Splits σ (.inr p)) (f : H) :
    ∃ W : Submodule ℂ (V p → ℂ), W ≤ D.localTests σ (.inr p) ∧
      FiniteDimensional ℂ W ∧ ∀ y, sectionAt p f y ∈ W := by
  have hf : f ∈ Submodule.span ℂ (Set.range (fun x : D.localTests σ (.inr p) ×
      D.awayTests σ (.inr p) => D.prodAt σ (.inr p) h x.1 x.2)) := by
    rw [(hp D σ p h).1]
    exact Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨⟨u,v⟩,rfl⟩ := hg
    refine ⟨ℂ ∙ u.val, Submodule.span_le.mpr (Set.singleton_subset_iff.mpr u.property),
      inferInstance, fun y => ?_⟩
    refine Submodule.mem_span_singleton.mpr ⟨v.val y, ?_⟩
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, sectionAt, (ht D σ (.inr p)).2.2 h]
    exact mul_comm _ _
  | zero => exact ⟨⊥, bot_le, inferInstance, fun _ => Submodule.zero_mem _⟩
  | add g k _ _ hg hk =>
    obtain ⟨W, hw, hW, gw⟩ := hg
    obtain ⟨U, hu, hU, ku⟩ := hk
    exact ⟨W ⊔ U, sup_le hw hu, inferInstance,
      fun y => Submodule.mem_sup.mpr ⟨_, gw y, _, ku y, rfl⟩⟩
  | smul c g _ hg =>
    obtain ⟨W, hw, hW, gw⟩ := hg
    exact ⟨W, hw, hW, fun y => W.smul_mem c (gw y)⟩

/-- Sample at finitely many local points. The complementary factors are
actual rows of the original test, so later samples can keep them fixed. -/
private theorem sample (ht : PlaceTestsStatement)
    (hp : StandardModel.FinitePlaceProductStatement) (p : P) (h : D.Splits σ (.inr p))
    (f : H) (M : Submodule ℂ H)
    (hm : ∀ (g : H) (u : D.localTests σ (.inr p)) (t : A),
      (∀ x, g.val x = u.val (evalAt p x) * f.val (splice (.inr p) t x)) → g ∈ M) :
    f ∈ M := by
  obtain ⟨W, hW, hfin, hw⟩ := finiteSections ht hp p h f
  obtain ⟨n,z,e,he,_,hs⟩ :=
    NormalizedIntertwining.Archimedean.exists_evaluationCoordinates W
  let u : Fin n → D.localTests σ (.inr p) := fun i => ⟨e i, hW (he i)⟩
  let r : Fin n → D.awayTests σ (.inr p) := fun i =>
    ⟨fun y => f.val (ofPlace F G (.inr p) (z i) * y.val),
      Submodule.subset_span ⟨f, z i, rfl⟩⟩
  let g (i : Fin n) := D.prodAt σ (.inr p) h (u i) (r i)
  have eq : f = ∑ i, g i := by
    apply Subtype.ext
    change f.val = (D.symmetric σ).subtype (∑ i, g i)
    rw [map_sum]
    funext x
    rw [Finset.sum_apply]
    have hxs := congrFun (hs _ (hw (awayPart (.inr p) x))) (evalAt p x)
    rw [Finset.sum_apply] at hxs
    simp only [sectionAt, awayPart, mul_inv_cancel_left, Pi.smul_apply, smul_eq_mul] at hxs
    refine hxs.trans (Finset.sum_congr rfl fun i _ => ?_)
    exact mul_comm _ _
  rw [eq]
  refine M.sum_mem fun i _ => hm (g i) (u i) (ofPlace F G (.inr p) (z i)) (fun x => ?_)
  rw [splice, atPlace_ofPlace_same]
  rfl

private def block (S : Finset P) (a : A) : A :=
  let T : Finset (Place F) := S.image Sum.inr
  finiteSetInsertion F G T (finiteSetProjection F G T a)

private theorem inBlock {S : Finset P} {p : P} (hp : p ∈ S) (a : A) :
    evalAt p (block S a) = evalAt p a := by
  unfold block
  rw [atPlace_finiteSetInsertion_of_mem F G _ _ (Finset.mem_image_of_mem _ hp)]
  rfl

private theorem offBlock {S : Finset P} {p : P} (hp : p ∉ S) (a : A) :
    evalAt p (block S a) = 1 :=
  atPlace_finiteSetInsertion_of_not_mem F G _ _ (by simpa using hp)

private theorem archBlock (S : Finset P) (a : A) (w : InfinitePlace F) :
    atPlace F G (.inl w) (block S a) = 1 :=
  atPlace_finiteSetInsertion_of_not_mem F G _ _ (by simp)

private theorem ofFiniteBlock (S : Finset P) (a : A) :
    ofFinite F G (finite F G (block S a)) = block S a :=
  ofFinite_finite_of_atPlace_inl (archBlock S a)

private theorem infBlock (S : Finset P) (a : A) : infinite F G (block S a) = 1 :=
  (congrArg (infinite F G) (ofFiniteBlock S a).symm).trans (infinite_ofFinite _ _ _)

private def freeze (S : Finset P) (a x : A) : A := block S a * ((block S x)⁻¹ * x)

private theorem freeze_in {S : Finset P} {p : P} (hp : p ∈ S) (a x : A) :
    evalAt p (freeze S a x) = evalAt p a := by
  simp only [freeze, map_mul, map_inv, inBlock hp, inv_mul_cancel, mul_one]

private theorem freeze_off {S : Finset P} {p : P} (hp : p ∉ S) (a x : A) :
    evalAt p (freeze S a x) = evalAt p x := by
  simp only [freeze, map_mul, map_inv, offBlock hp, inv_one, one_mul]

private theorem replace_same (p : P) (t x : A) : evalAt p (splice (.inr p) t x) = evalAt p t := by
  simp only [splice, awayPart, map_mul, map_inv, atPlace_ofPlace_same, inv_mul_cancel, mul_one]

private theorem replace_other (p : P) {w : Place F} (hw : w ≠ .inr p) (t x : A) :
    atPlace F G w (splice (.inr p) t x) = atPlace F G w x := by
  simp only [splice, awayPart, map_mul, map_inv, atPlace_ofPlace_of_ne F G _ w hw, inv_one, one_mul]

private theorem freeze_insert {p : P} {S : Finset P} (t a x : A) :
    splice (.inr p) t (freeze S a x) = freeze (insert p S) (splice (.inr p) t a) x := by
  apply ext_atPlace F G
  rintro (w|q)
  · rw [replace_other _ (by simp)]
    simp only [freeze, map_mul, map_inv, archBlock, inv_one, one_mul]
  by_cases h : q = p
  · subst q
    rw [replace_same, freeze_in (Finset.mem_insert_self _ _), replace_same]
  have ne : (Sum.inr q : Place F) ≠ .inr p := fun e => h (Sum.inr.inj e)
  rw [replace_other p ne]
  by_cases hq : q ∈ S
  · rw [freeze_in hq, freeze_in (Finset.mem_insert_of_mem hq), replace_other p ne]
  · rw [freeze_off hq, freeze_off (by simp [h,hq] : q ∉ insert p S)]

private theorem finiteSample (ht : PlaceTestsStatement)
    (hp : StandardModel.FinitePlaceProductStatement) (hs : ∀ p : P, D.Splits σ (.inr p))
    (M : Submodule ℂ H) (S : Finset P) (f : H)
    (hm : ∀ (g : H) (u : ∀ p : P, D.localTests σ (.inr p)) (a : A),
      (∀ x, g.val x = (∏ p ∈ S, (u p).val (evalAt p x)) * f.val (freeze S a x)) → g ∈ M) :
    f ∈ M := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    refine hm f 0 1 fun x => ?_
    have hx : freeze ∅ 1 x = x := by
      apply ext_atPlace F G
      rintro (w|q)
      · simp only [freeze, map_mul, map_inv, archBlock, inv_one, one_mul]
      · exact freeze_off (by simp) _ _
    rw [Finset.prod_empty, one_mul, hx]
  | @insert p S hS ih =>
    refine sample ht hp p (hs p) f M fun g v t hg => ih g fun k u a hk => ?_
    refine hm k (Function.update u p v) (splice (.inr p) t a) fun x => ?_
    rw [hk, hg, freeze_off hS, freeze_insert, Finset.prod_insert hS, Function.update_self]
    have hu : (∏ q ∈ S, (Function.update u p v q).val (evalAt q x)) =
        ∏ q ∈ S, (u q).val (evalAt q x) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      rw [Function.update_of_ne (show q ≠ p from fun h => hS (h ▸ hq))]
    rw [hu, ← mul_assoc, mul_comm _ (v.val _)]

private theorem block_central (hs : ∀ p : P, D.Separated (.inr p)) (S : Finset P) (z : D.X) :
    block S z.val ∈ D.X := by
  induction S using Finset.induction_on with
  | empty =>
    have hb : block ∅ z.val = 1 := by
      apply ext_atPlace F G
      rintro (w|p)
      · rw [archBlock, map_one]
      · rw [offBlock (by simp : p ∉ (∅ : Finset P)), map_one]
    rw [hb]
    exact D.X.one_mem
  | @insert p S _ ih =>
    have hb : block (insert p S) z.val = splice (.inr p) z.val (block S z.val) := by
      apply ext_atPlace F G
      rintro (w|q)
      · rw [replace_other _ (by simp), archBlock, archBlock]
      by_cases h : q = p
      · subst q
        rw [inBlock (Finset.mem_insert_self _ _), replace_same]
      rw [replace_other _ (show (Sum.inr q : Place F) ≠ .inr p from fun e => h (Sum.inr.inj e))]
      by_cases hq : q ∈ S
      · rw [inBlock (Finset.mem_insert_of_mem hq), inBlock hq]
      · rw [offBlock (by simp [h,hq] : q ∉ insert p S), offBlock hq]
    rw [hb]
    exact (hs p).centre z ⟨_, ih⟩

private theorem arch_one (p : P) (a : InfiniteAdelicGroupPoints F G) :
    evalAt p (ofInfinite F G a) = 1 := by
  change atFinitePlace F G p _ = _
  rw [atFinitePlace_eq_finite, finite_ofInfinite, map_one]
  rfl

variable {L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))}
  {S : Finset (FinitePlace F)}

/-- A point supporting a frozen test admits an outside shift. The central
translate from compact support is stripped of its infinite and `S` parts. -/
private theorem support_shift (hi : ∀ z : D.X, ofInfinite F G (infinite F G z.val) ∈ D.X)
    (hs : ∀ p : P, D.Separated (.inr p)) (f : H) (a x : A)
    (hc : ∀ y, f.val y ≠ 0 → ∃ z : D.X, ∀ p ∉ S, evalAt p (y * z.val⁻¹) ∈ L p)
    (hn : f.val (freeze S a x) ≠ 0) : ∃ w, D.OutsideShift L S x w := by
  obtain ⟨z,hz⟩ := hc _ hn
  let w : D.X := ⟨z.val * (ofInfinite F G (infinite F G z.val) * block S z.val)⁻¹,
    D.X.mul_mem z.property (D.X.inv_mem (D.X.mul_mem (hi z) (block_central hs S z)))⟩
  refine ⟨w, ?_, ?_, ?_⟩
  · simp only [w, map_mul, map_inv, infBlock, infinite_ofInfinite, mul_one, mul_inv_cancel]
  · intro p hp
    simp only [w, map_mul, map_inv, inBlock hp, arch_one, one_mul, mul_inv_cancel]
  · intro p hp
    simpa only [w, map_mul, map_inv, offBlock hp, arch_one, one_mul, inv_one, mul_one,
      freeze_off hp] using hz p hp

private def base (S : Finset P) (a x : A) : A :=
  ofInfinite F G (infinite F G x) * block S a

private theorem recover_outside (hi : ∀ z : D.X, ofInfinite F G (infinite F G z.val) ∈ D.X)
    (hs : ∀ p : P, D.Separated (.inr p)) (f : H) (a x : A)
    (hc : ∀ y, f.val y ≠ 0 → ∃ z : D.X, ∀ p ∉ S, evalAt p (y * z.val⁻¹) ∈ L p)
    (hl : f.val ∈ D.atLevel L S) :
    f.val (freeze S a x) = f.val (base S a x) * D.outsideValue L S x := by
  unfold outsideValue
  split
  next h =>
    let z := h.choose
    obtain ⟨hz,hzi,hzo⟩ := h.choose_spec
    let k := (freeze S a x * z.val⁻¹) * (base S a x)⁻¹
    have hk : k ∈ outside (G := G) L S := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [k, z, base, freeze, map_mul, map_inv, infBlock, infinite_ofInfinite,
          hz, inv_one, mul_one, one_mul, mul_inv_cancel]
      · intro p hp
        simp only [k, z, base, map_mul, map_inv, freeze_in hp, arch_one, inBlock hp,
          hzi p hp, inv_one, mul_one, one_mul, mul_inv_cancel]
      · intro p hp
        simpa only [k, z, base, map_mul, map_inv, freeze_off hp, arch_one,
          offBlock hp, inv_one, mul_one] using hzo p hp
    have he := f.property.1.2.2.1 (k * base S a x) z
    rw [(hl.2 k hk _).1] at he
    simpa only [k, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using he
  next h =>
    rw [mul_zero]
    exact by_contra fun hn => h (support_shift hi hs f a x hc hn)

private theorem product_span (ht : PlaceTestsStatement)
    (hp : StandardModel.FinitePlaceProductStatement)
    (hi : ∀ z : D.X, ofInfinite F G (infinite F G z.val) ∈ D.X)
    (hs : ∀ p : P, D.Separated (.inr p)) (hsplit : ∀ p : P, D.Splits σ (.inr p))
    (f : H) (hc : ∀ y, f.val y ≠ 0 → ∃ z : D.X, ∀ p ∉ S, evalAt p (y * z.val⁻¹) ∈ L p)
    (hl : f.val ∈ D.atLevel L S) : f ∈ Submodule.span ℂ (D.products σ L S) := by
  refine finiteSample ht hp hsplit _ S f fun g v a hg => Submodule.subset_span ?_
  let u : D.infiniteTests σ :=
    ⟨fun b => f.val (pair F G b (finite F G (block S a))), Submodule.subset_span ⟨f, _, rfl⟩⟩
  refine ⟨u, v, funext fun x => ?_⟩
  have hu : u.val (infinite F G x) = f.val (base S a x) := by
    have hb : pair F G (infinite F G x) (finite F G (block S a)) = base S a x := by
      unfold base
      conv_rhs => rw [← ofFiniteBlock S a, ofFinite_eq_pair, ofInfinite_eq_pair, pair_mul,
        mul_one, one_mul]
    exact congrArg f.val hb
  rw [hg, recover_outside hi hs f a x hc hl, restricted, hu, ← mul_assoc, mul_comm _ (f.val _)]

end HeckeData

theorem restrictedHecke : RestrictedHeckeStatement := by
  intro ht hfs hp hl F _ _ G _ D σ L hL hcov hi hs f
  have hsplit := fun p => (hfs ht D σ p (hs p)).1
  obtain ⟨C,hC,hc⟩ := f.property.1.2.1
  obtain ⟨V,hV⟩ := hcov C hC
  obtain ⟨b,hb⟩ := f.property.1.2.2.2
  obtain ⟨T,hT,htop⟩ := (hl D L hL).2.1 b V
  refine ⟨T, fun S hS => HeckeData.product_span ht hp hi hs hsplit f ?_
    ((htop S hS).2 _ f.property.1 hb)⟩
  intro y hy
  obtain ⟨t,ht,z,rfl⟩ := hc y hy
  refine ⟨z, fun p h => ?_⟩
  rw [mul_inv_cancel_right]
  exact hV t ht p (fun hv => h (hS (hT hv)))

end Langlands.Stabilization.Global
