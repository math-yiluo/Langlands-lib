import Langlands.Covering.GlobalMetaplecticTensorProductStatements

/-!
# Descent of tensor products of genuine block functions

The ordered product determines the projection of each block factor. Tuples in the same fibre
therefore differ by central coefficients whose ordered product is one. Genuineness makes each
product of block functions constant on these fibres, and the property extends to their span.
-/

universe u v w

open Langlands.Global
open Langlands.GeneralLinear (BlockShape)
open Langlands.Automorphic (blockShapeSingleEmbedding)

namespace Langlands.Covering.GenuineAutomorphic

/-- Central factors can be collected while preserving the order of the other factors. -/
private theorem orderedProduct_central_mul {A E : Type*} [Monoid A] [Monoid E]
    (ι : A →* E) (hcentral : ∀ a x, Commute (ι a) x) {k : ℕ}
    (a : Fin k → A) (x : Fin k → E) :
    (List.ofFn fun i => ι (a i) * x i).prod = ι (List.ofFn a).prod * (List.ofFn x).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.prod_cons, map_mul]
    rw [ih (fun i => a i.succ) (fun i => x i.succ)]
    exact (hcentral _ _).symm.mul_mul_mul_comm _ _

section Fibres

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K r} {B : BlockShape r} {n : ℕ}
  {s : RationalGL K r →* E} {hs : p.comp s = AdelicGL.rational K r}

omit [TopologicalSpace E] in
/-- The `i`-th coordinate of the ordered product is the projection of its `i`-th factor. -/
private theorem coveredBlockProduct_blockProjection
    (h : ∀ i, coveredBlockRationalPowerSubgroup p B n s hs i) (i : Fin B.length) :
    coveredLeviCoordinates p B (coveredBlockProduct p B n s hs h : coveredLevi p B) i =
      coveredBlockProjection p B i (h i) := by
  let coord : coveredLevi p B →* AdelicGL K (B.size i) :=
    (Pi.evalMonoidHom (fun j => AdelicGL K (B.size j)) i).comp (coveredLeviCoordinates p B)
  have hother (j : Fin B.length) (hj : j ≠ i) :
      coord ((h j : coveredBlock p B j) : coveredLevi p B) = 1 := by
    change coveredLeviCoordinates p B ((h j : coveredBlock p B j) : coveredLevi p B) i = 1
    rw [coveredLeviCoordinates_coveredBlock]
    exact Pi.mulSingle_eq_of_ne hj.symm _
  change coord (coveredBlockProduct p B n s hs h : coveredLevi p B) =
    coord ((h i : coveredBlock p B i) : coveredLevi p B)
  rw [coe_coveredBlockProduct, map_list_prod, ← List.ofFn_comp', List.ofFn_eq_map,
    List.prod_map_eq_pow_single i _ (fun j hj _ => hother j hj), List.count_finRange, pow_one]

omit [TopologicalSpace E] in
/-- Two tuples with the same product differ componentwise by central coefficients whose product
is one. -/
private theorem coveredBlockProduct_fibre {A : Type w} [Group A]
    (ι : A →* E) (hι : ∀ a, p (ι a) = 1) (hinj : Function.Injective ι)
    (hker : ∀ x, p x = 1 → ∃ a, ι a = x) (hcentral : ∀ a x, Commute (ι a) x)
    {h h' : ∀ i, coveredBlockRationalPowerSubgroup p B n s hs i}
    (hh' : coveredBlockProduct p B n s hs h = coveredBlockProduct p B n s hs h') :
    ∃ a : Fin B.length → A,
      (∀ i, (h i : coveredBlock p B i) =
        coveredBlockCoefficient p B ι hι i (a i) * (h' i : coveredBlock p B i)) ∧
      (List.ofFn a).prod = 1 := by
  let ambient (t : ∀ i, coveredBlockRationalPowerSubgroup p B n s hs i) (i : Fin B.length) : E :=
    (((t i : coveredBlock p B i) : coveredLevi p B) : E)
  have hproj (i : Fin B.length) : p (ambient h i) = p (ambient h' i) := by
    have hcoord : coveredBlockProjection p B i (h i) = coveredBlockProjection p B i (h' i) := by
      rw [← coveredBlockProduct_blockProjection h, ← coveredBlockProduct_blockProjection h', hh']
    simpa only [blockShapeSingleEmbedding_coveredBlockProjection] using
      congrArg (blockShapeSingleEmbedding B (Adeles K) i) hcoord
  have hdiff (i : Fin B.length) : p (ambient h i * (ambient h' i)⁻¹) = 1 := by
    rw [map_mul, map_inv, hproj, mul_inv_cancel]
  choose a ha using (fun i => hker _ (hdiff i))
  have hmul (i : Fin B.length) : ambient h i = ι (a i) * ambient h' i := by
    rw [ha i, inv_mul_cancel_right]
  refine ⟨a, fun i => Subtype.val_injective (Subtype.val_injective (hmul i)), ?_⟩
  have hordered (t : ∀ i, coveredBlockRationalPowerSubgroup p B n s hs i) :
      ((coveredBlockProduct p B n s hs t : coveredLevi p B) : E) = (List.ofFn (ambient t)).prod := by
    change (coveredLevi p B).subtype (coveredBlockProduct p B n s hs t : coveredLevi p B) = _
    rw [coe_coveredBlockProduct, map_list_prod, ← List.ofFn_comp']
    rfl
  have hprod := congrArg
    (fun m : coveredLeviRationalPowerSubgroup p B n s hs => ((m : coveredLevi p B) : E)) hh'
  change ((coveredBlockProduct p B n s hs h : coveredLevi p B) : E) =
    ((coveredBlockProduct p B n s hs h' : coveredLevi p B) : E) at hprod
  rw [hordered, hordered, show ambient h = (fun i => ι (a i) * ambient h' i) from funext hmul,
    orderedProduct_central_mul ι hcentral] at hprod
  apply hinj
  rw [map_one]
  exact mul_eq_right.mp hprod

end Fibres

/-- A function in the span of products of restricted genuine block functions descends through
the ordered block product (Takeda 2016, Proposition 5.2, descent assertion). -/
theorem blockRestrictionTensorDescent : BlockRestrictionTensorDescentStatement.{u, v, w} := by
  classical
  intro K _ _ r E _ _ p B n s hs A _ ι hι ε V hinj hker hcentral hgenuine F hF
  apply (Function.factorsThrough_iff F).mp
  unfold blockRestrictionTensor at hF
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨φ, hφ, rfl⟩ := hF
    intro h h' hh'
    obtain ⟨a, ha, hprod⟩ := coveredBlockProduct_fibre ι hι hinj hker hcentral hh'
    have hvalues (i : Fin B.length) : φ i (h i) = (ε (a i) : ℂ) * φ i (h' i) := by
      obtain ⟨f, hf, heq⟩ := hφ i
      have heval (x : coveredBlockRationalPowerSubgroup p B n s hs i) :
          φ i x = f (x : coveredBlock p B i) := (congrFun heq x).symm
      rw [heval, heval, ha]
      exact hgenuine i f hf (a i) _
    let χ : A →* ℂ := (Units.coeHom ℂ).comp ε
    have hchar : (∏ i, (ε (a i) : ℂ)) = 1 := by
      change (∏ i, χ (a i)) = 1
      rw [← List.prod_ofFn, List.ofFn_comp', ← map_list_prod, hprod, map_one]
    change (∏ i, φ i (h i)) = ∏ i, φ i (h' i)
    simp only [hvalues, Finset.prod_mul_distrib, hchar, one_mul]
  | zero =>
    intro h h' hh'
    rfl
  | add F₁ F₂ _ _ ih₁ ih₂ =>
    intro h h' hh'
    simp only [Pi.add_apply, ih₁ hh', ih₂ hh']
  | smul c F _ ih =>
    intro h h' hh'
    simp only [Pi.smul_apply, ih hh']

end Langlands.Covering.GenuineAutomorphic
