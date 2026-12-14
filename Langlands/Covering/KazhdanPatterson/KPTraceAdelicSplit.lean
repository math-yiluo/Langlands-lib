import Langlands.Covering.KazhdanPatterson.KPStarSectionSelmerSupport
import Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
import Langlands.Analysis.Local.RestrictedProductModularCharacter
import Langlands.TraceFormula.NormOneFinitePlaceSplit

/-! # Two product decompositions of the adelic linear group -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Global TraceFormula KTheory AdelicBlockDeterminantCharacter
open scoped NNReal Classical
open private scalarSection scalarSection_commute determinantNorm_scalarSection normalize
  from Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
open private Langlands.RestrictedProductMeasure.continuous_mulSingle
  from Langlands.Analysis.Local.RestrictedProductModularCharacter

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "H" => AdelicGL.determinantNormOne K r
local notation "G" => AdelicGL K r
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun v : V => GeneralLinear r (placeCompletion K v)

/-- Split by the positive scalar of prescribed determinant norm. -/
def kpTraceNormSplit (hr : r ≠ 0) : ℝ≥0ˣ × H ≃ₜ* G :=
  splitProjectionMulHomeomorph (determinantNorm K r) scalarSection
    (determinantNorm_scalarSection hr) (fun a b => scalarSection_commute a b.val)

theorem kpTraceNormSplit_one (hr : r ≠ 0) (g : H) :
    kpTraceNormSplit hr (1, g) = g.val := by
  change scalarSection 1 * g.val = g.val
  rw [map_one, one_mul]

theorem kpTraceNormSplit_snd (hr : r ≠ 0) (g : G) :
    ((kpTraceNormSplit hr).symm g).2 = normalize hr g := rfl

variable {m : ℕ} (v : Fin m ↪ KTheory.NumberFieldPlace K)
set_option quotPrecheck false
local notation "P" => ∀ i, (L) (v i)

/-- Product of local evaluations at the selected places. -/
def kpTraceHead (r : ℕ) : AdelicGL K r →ₜ* (∀ i, GeneralLinear r (placeCompletion K (v i))) where
  toFun := fun g i => kpAdelicGLEval r (v i) g
  map_one' := funext fun i => map_one (kpAdelicGLEval r (v i))
  map_mul' a b := funext fun i => map_mul (kpAdelicGLEval r (v i)) a b
  continuous_toFun := by
    apply continuous_pi
    intro i
    have hc := (RestrictedProduct.continuous_eval (v i)).comp
      (kpNumberFieldAdelicLinearHomeomorph (K := K) 1 r).symm.continuous
    exact hc.congr fun g => kpNumberFieldAdelicLinearHomeomorph_symm_apply 1 r _ g

private def singletonAt (r : ℕ) (w : V) : GeneralLinear r (placeCompletion K w) →ₜ* AdelicGL K r :=
  let e := kpNumberFieldAdelicLinearHomeomorph (K := K) 1 r
  let U := adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces 1) r
  ⟨e.toMonoidHom.comp (RestrictedProduct.mulSingleMonoidHom U w),
    e.continuous.comp (Langlands.RestrictedProductMeasure.continuous_mulSingle U w)⟩

private theorem eval_singletonAt (u w : V) (x : (L) u) :
    kpAdelicGLEval r w (singletonAt r u x) = Pi.mulSingle (M := L) u x w := by
  unfold singletonAt
  apply kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph

private def assemble (g : P) : G :=
  ((Finset.univ : Finset (Fin m)).toList.map fun i => singletonAt r (v i) (g i)).prod

private lemma list_unique {X Y : Type} [Group Y] (f : X → Y) (l : List X) (hl : l.Nodup)
    (i : X) (hi : i ∈ l) (hf : ∀ j, j ≠ i → f j = 1) : (l.map f).prod = f i := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [List.prod_eq_one (l := l.map f) (by
        intro b hb
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
        exact hf j (fun h => hl.1 (h ▸ hj))), mul_one]
    · rw [hf a (fun h => hl.1 (h.symm ▸ hi)), one_mul, ih hl.2 hi]

private theorem assemble_eval (g : P) (i : Fin m) : kpAdelicGLEval r (v i) (assemble v g) = g i := by
  unfold assemble
  rw [map_list_prod, List.map_map, list_unique _ _ (Finset.nodup_toList _) i (by simp)]
  · simp only [Function.comp_apply, eval_singletonAt, Pi.mulSingle_eq_same]
  · intro j hj
    simp only [Function.comp_apply, eval_singletonAt, Pi.mulSingle_eq_of_ne (v.injective.ne hj.symm)]

private theorem assemble_outside (g : P) (w : V) (hw : w ∉ Set.range v) :
    kpAdelicGLEval r w (assemble v g) = 1 := by
  unfold assemble
  rw [map_list_prod, List.map_map]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  simp only [Function.comp_apply, eval_singletonAt, Pi.mulSingle_eq_of_ne (show w ≠ v i from
    fun h => hw ⟨i, h.symm⟩)]

private def insertHead : (P) →ₜ* G where
  toFun := assemble v
  map_one' := by
    apply kpAdelicGL_ext
    intro w
    rw [map_one]
    by_cases hw : w ∈ Set.range v
    · obtain ⟨i,rfl⟩ := hw; exact assemble_eval v 1 i
    · exact assemble_outside v 1 w hw
  map_mul' a b := by
    apply kpAdelicGL_ext
    intro w
    rw [map_mul]
    by_cases hw : w ∈ Set.range v
    · obtain ⟨i,rfl⟩ := hw
      rw [assemble_eval, assemble_eval, assemble_eval]; rfl
    · rw [assemble_outside _ _ _ hw, assemble_outside _ _ _ hw, assemble_outside _ _ _ hw, one_mul]
  continuous_toFun := continuous_list_prod (f := fun i (g : P) => singletonAt r (v i) (g i)) _
    (fun i _ => (singletonAt r (v i)).continuous.comp (continuous_apply i))

local notation "J" => (kpTraceHead v r).toMonoidHom.ker

/-- Split the full adelic group into the selected local groups and the kernel
of simultaneous evaluation. -/
def kpTraceAdelicSplit : (P) × J ≃ₜ* G :=
  splitProjectionMulHomeomorph (kpTraceHead v r) (insertHead v)
    (fun g => funext (assemble_eval v g)) (by
      intro g a
      apply kpAdelicGL_ext
      intro w
      rw [map_mul, map_mul]
      by_cases hw : w ∈ Set.range v
      · obtain ⟨i,rfl⟩ := hw
        have ha : kpAdelicGLEval r (v i) a.val = 1 := congrFun a.property i
        rw [ha, mul_one, one_mul]
      · have hg : kpAdelicGLEval r w (insertHead v g) = 1 := assemble_outside v g w hw
        rw [hg, one_mul, mul_one])

theorem kpTraceAdelicSplit_fst (g : G) (i : Fin m) :
    ((kpTraceAdelicSplit v).symm g).1 i = kpAdelicGLEval r (v i) g := rfl

theorem kpTraceAdelicSplit_rational (g : RationalGL K r) (i : Fin m) :
    ((kpTraceAdelicSplit v).symm (AdelicGL.rational K r g)).1 i =
      Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K (v i))) g :=
  kpAdelicGLEval_rational r (v i) g

theorem kpTraceAdelicSplit_snd (g : G) (w : V) (hw : w ∉ Set.range v) :
    kpAdelicGLEval r w ((kpTraceAdelicSplit v).symm g).2.val = kpAdelicGLEval r w g := by
  change kpAdelicGLEval r w ((assemble v (kpTraceHead v r g))⁻¹ * g) = _
  rw [map_mul, map_inv, assemble_outside _ _ _ hw, inv_one, one_mul]

end Langlands.KazhdanPatterson
