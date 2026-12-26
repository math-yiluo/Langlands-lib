import Langlands.Stabilization.Geometric.LeviLevelRows
import Langlands.Stabilization.Geometric.LeviDatumRowsProof
import Langlands.Stabilization.Geometric.LeviEllipticTermsProof
import Langlands.Stabilization.Geometric.CoefficientRecursionProof

/-! # The two proper Levi sums in the proof of Proposition 10.3

This module proves `LeviLevelRowsStatement` (J. Arthur, *A stable trace formula I. General
expansions* (2002), §10, pp. 139–141). For the first sum, `leviDatumRows` puts the rows
in the form required by `leviEndoscopicRegrouping`. For the second we change variables
along the injective product of the extended basis with the stable unramified classes.
-/

noncomputable section

open Langlands.Global Function
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

namespace CoefficientCase.Enlargement

/-- Summing a finitely supported function on `X × Y` first over `Y`. -/
private theorem project_sum {X Y : Type*} (f : X × Y → ℂ) (a : X → ℂ)
    (h : (support f).Finite) (ha : ∀ x, a x = ∑ᶠ y, f (x, y)) :
    (support a).Finite ∧ (∑ᶠ x, a x) = ∑ᶠ y, f y := by
  refine ⟨(h.image Prod.fst).subset ?_, ?_⟩
  · intro x hx
    by_contra hn
    apply hx
    rw [ha]
    apply finsum_eq_zero_of_forall_eq_zero
    intro y
    by_contra he
    exact hn ⟨(x, y), he, rfl⟩
  · rw [finsum_curry f h]
    exact finsum_congr ha

/-- Change of variables along an injection `k : X → Z` into a subset `t` of `Z`. -/
private theorem fibre_sum {X Z : Type*} (k : X → Z) (hk : Injective k)
    (t : Set Z) (b : Z → ℂ) (v : X → ℂ) (w : Z → ℂ)
    (hw : ∀ z, w z = ∑ᶠ x ∈ {x | k x = z}, v x)
    (ht : ∀ x, b (k x) * v x ≠ 0 → k x ∈ t)
    (hf : (support fun z : ↥t => b z * w z).Finite) :
    (support fun x => b (k x) * v x).Finite ∧
    (∑ᶠ z : ↥t, b z * w z) = ∑ᶠ x, b (k x) * v x := by
  let f := t.indicator fun z => b z * w z
  have hv (x : X) : w (k x) = v x := by
    have he : {y | k y = k x} = {x} := Set.ext fun y => hk.eq_iff
    rw [hw, he, finsum_mem_singleton]
  have hp (x : X) : f (k x) = b (k x) * v x := by
    unfold f
    by_cases h : k x ∈ t
    · rw [Set.indicator_of_mem h, hv]
    · rw [Set.indicator_of_notMem h, not_ne_iff.mp (mt (ht x) h)]
  have hs : (support f).Finite := by
    apply (hf.image Subtype.val).subset
    intro z hz
    by_cases h : z ∈ t
    · refine ⟨⟨z,h⟩, ?_, rfl⟩
      change f z ≠ 0 at hz
      rwa [show f z = b z * w z from Set.indicator_of_mem h _] at hz
    · exact (hz (Set.indicator_of_notMem h _)).elim
  refine ⟨(hs.preimage hk.injOn).subset fun x hx => ?_, ?_⟩
  · change f (k x) ≠ 0
    rw [hp]
    exact hx
  · rw [finsum_subtype_eq_finsum_cond (f := fun z => b z * w z) (· ∈ t), finsum_mem_def]
    change (∑ᶠ z, f z) = _
    rw [← finsum_congr hp, ← finsum_mem_range (f := f) hk, finsum_mem_def]
    refine finsum_congr fun z => ?_
    by_cases hz : z ∈ Set.range k
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      have hwz : w z = 0 := by
        have he : {x | k x = z} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hz ⟨x,hx⟩
        rw [hw, he, finsum_mem_empty]
      by_cases h : z ∈ t
      · simp [f, h, hwz]
      · exact Set.indicator_of_notMem h _

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} (Y : A.Enlargement S)
    (U : Y.C.proper.reps.Index → Prop) (rM : A.Z.unramifiedClasses A.V S → ℂ)
    (g : A.T.space)

/-- Only the identity datum contributes to the stable evaluation. -/
private theorem eval_identity (h : A.G.toMultipleGroup.IsQuasiSplit) (sM : Y.I.Stable → ℂ) :
    (Y.levelRows U rM g).evaluate (Y.levelStable U rM g sM) =
      ∑ᶠ z : ↥Y.D.Δ, Y.C.bEll h z * Y.levelStableValue g sM z := by
  unfold LeviRows.evaluate
  rw [finsum_eq_single _ (show (Y.levelRows U rM g).Datum from
    (Sum.inr (PLift.up h) : Y.C.LeviDatum U))]
  · change (1 : ℂ) * _ = _
    rw [one_mul]
    rfl
  · rintro (e | ⟨h'⟩) he
    · simp [levelStable]
    · exact (he rfl).elim

/-- The second identity of `LeviLevelRowsStatement`. -/
private theorem stable_sum (H : Y.LeviLevelInputs U rM g)
    (h : A.G.toMultipleGroup.IsQuasiSplit) (sM : Y.I.Stable → ℂ) (hs : Y.StableLarge g sM)
    (hf : ∀ d, (support fun i =>
      (Y.levelRows U rM g).coeff d i * Y.levelStable U rM g sM d i).Finite) :
    (support fun d => Y.I.leviStableCoefficient Y.C h sM d * A.D.endoscopic d g).Finite ∧
    (Y.levelRows U rM g).evaluate (Y.levelStable U rM g sM) =
      ∑ᶠ d, Y.I.leviStableCoefficient Y.C h sM d * A.D.endoscopic d g := by
  have hb : ∀ x, Y.C.bEll h x ≠ 0 → x ∈ Y.C.ΔEell :=
    ((coefficientRecursion Y.C).2.2.2.2.2.2 H.elliptic).1
  let k := fun y : A.D.ΔE × Y.I.Stable => Y.I.productE y.1 y.2
  let v := fun y : A.D.ΔE × Y.I.Stable => Y.I.stableClasses.indicator sM y.2 *
    A.D.endoscopic y.1 g
  have ht (y) (hy : Y.C.bEll h (k y) * v y ≠ 0) : k y ∈ Y.D.Δ := by
    obtain ⟨hb', hv⟩ := mul_ne_zero_iff.mp hy
    have hl : y.2 ∈ Y.I.stableClasses := by
      by_contra hl
      exact hv (by simp [v, hl])
    have hm := hb _ hb'
    have ha := hs y.1 y.2 hl hm (by simpa [v, hl] using hv)
    by_contra hn
    exact hb' (H.smaller h _ hm ha fun hx => hn hx.2)
  have Hf := fibre_sum k Y.I.productE_injective Y.D.Δ (Y.C.bEll h) v
    (Y.levelStableValue g sM) (fun _ => rfl) ht (hf (.inr ⟨h⟩))
  let a := fun d => Y.I.leviStableCoefficient Y.C h sM d * A.D.endoscopic d g
  have ha (d) : a d = ∑ᶠ l, Y.C.bEll h (k (d,l)) * v (d,l) := by
    unfold a
    rw [GlobalCentralTorus.UnramifiedProduct.Indexed.leviStableCoefficient,
      finsum_mem_def, finsum_mul]
    refine finsum_congr fun l => ?_
    by_cases hb' : Y.C.bEll h (Y.I.productE d l) = 0
    · by_cases hl : l ∈ Y.I.stableEllipticClasses Y.C <;> simp [k, v, hb', hl]
    have he : l ∈ Y.I.endoscopicStableClasses Y.C := ⟨d, hb _ hb'⟩
    by_cases hl : l ∈ Y.I.stableClasses
    · rw [Set.indicator_of_mem (show l ∈ Y.I.stableEllipticClasses Y.C from ⟨he, hl⟩)]
      simp only [k, v, Set.indicator_of_mem hl, mul_assoc]
    · rw [Set.indicator_of_notMem (show l ∉ Y.I.stableEllipticClasses Y.C from fun x => hl x.2)]
      simp [v, hl]
  have hp := project_sum (fun y => Y.C.bEll h (k y) * v y) a Hf.1 ha
  exact ⟨hp.1, (Y.eval_identity U rM g h sM).trans (Hf.2.trans hp.2.symm)⟩

end CoefficientCase.Enlargement

theorem leviLevelRows : LeviLevelRowsStatement.{u,v,w,r} := by
  intro F _ _ _ A S Y U rM g H
  obtain ⟨hs, he⟩ := leviDatumRows.1 Y.C .elliptic U Y.D.Δ (Y.I.leviEndoscopicValue rM g)
    (H.proper.subset fun _ hx => hx.2) (fun h => (H.identity h).subset fun _ hx => hx.2)
  refine ⟨hs, ?_, ?_, Y.stable_sum U rM g H⟩
  · apply (H.ordinary.image Prod.fst).subset
    intro e he
    change Y.I.leviEndoscopicCoefficient Y.C rM e * A.D.invariant e g ≠ 0 at he
    rw [GlobalCentralTorus.UnramifiedProduct.Indexed.leviEndoscopicCoefficient,
      finsum_mem_def, finsum_mul] at he
    by_contra hn
    apply he
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    by_cases hk : k ∈ Y.I.endoscopicEllipticClasses Y.C
    · rw [Set.indicator_of_mem hk]
      by_contra h
      exact hn ⟨(e,k),h,rfl⟩
    · rw [Set.indicator_of_notMem hk, zero_mul]
  · refine he.trans (Eq.trans ?_ (leviEndoscopicRegrouping Y.I Y.C U rM g H.transfer H.other
      H.elliptic H.outside H.smaller H.large H.ordinary H.proper H.identity))
    unfold GlobalCentralTorus.UnramifiedProduct.Indexed.leviDatumSum
    by_cases h : A.G.toMultipleGroup.IsQuasiSplit
    · rw [ite_eq_left h, dite_eq_left h]
      rfl
    · rw [ite_eq_right h, dite_eq_right h]
      rfl

end Langlands.Stabilization.Geometric
