import Langlands.Representation.Hecke.LevelHeckeTransport
import Langlands.Shimura.PartialLevelTower
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.TensorProduct.Basic

/-! # The external product of level Hecke algebras

The product of coefficient functions on the two coset spaces induces an algebra map
from the tensor product of the level Hecke algebras to the Hecke algebra of the product
level. The action formula uses the same coset sums as `heckeAct`.
-/

noncomputable section

open scoped TensorProduct
open Langlands.Induction

set_option autoImplicit false

namespace Langlands.Shimura.LevelHecke

variable {G H : Type*} [Group G] [Group H]
variable (K : Subgroup G) (L : Subgroup H)

/-- The left cosets of the product level are pairs of left cosets. -/
def productQuotient : ((G × H) ⧸ K.prod L) ≃ (G ⧸ K) × (H ⧸ L) := by
  let f : ((G × H) ⧸ K.prod L) → (G ⧸ K) × (H ⧸ L) :=
    Quotient.lift (fun g : G × H => ((g.1 : G ⧸ K), (g.2 : H ⧸ L)))
      (fun a b hab => by
        have h := Subgroup.mem_prod.mp (QuotientGroup.leftRel_apply.mp hab)
        exact Prod.ext (QuotientGroup.eq.mpr h.1) (QuotientGroup.eq.mpr h.2))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    induction a using QuotientGroup.induction_on with
    | H a =>
      induction b using QuotientGroup.induction_on with
      | H b =>
        apply QuotientGroup.eq.mpr
        exact Subgroup.mem_prod.mpr
          ⟨QuotientGroup.eq.mp (congrArg Prod.fst hab),
            QuotientGroup.eq.mp (congrArg Prod.snd hab)⟩
  · rintro ⟨a, b⟩
    induction a using QuotientGroup.induction_on with
    | H a =>
      induction b using QuotientGroup.induction_on with
      | H b => exact ⟨((a, b) : (G × H) ⧸ K.prod L), rfl⟩

@[simp] theorem productQuotient_mk (g : G × H) :
    productQuotient K L (g : (G × H) ⧸ K.prod L) = ((g.1 : G ⧸ K), (g.2 : H ⧸ L)) := rfl

@[simp] theorem productQuotient_symm_mk (g : G) (h : H) :
    (productQuotient K L).symm ((g : G ⧸ K), (h : H ⧸ L)) =
      ((g, h) : (G × H) ⧸ K.prod L) :=
  (Equiv.symm_apply_eq _).mpr rfl

private theorem productQuotient_smul (g : G × H) (q : (G × H) ⧸ K.prod L) :
    productQuotient K L (g • q) =
      (g.1 • (productQuotient K L q).1, g.2 • (productQuotient K L q).2) := by
  induction q using QuotientGroup.induction_on with
  | H a => simp only [MulAction.Quotient.smul_mk, smul_eq_mul, productQuotient_mk,
      Prod.fst_mul, Prod.snd_mul]

variable (R : Type*) [CommRing R]

private def cosetTensor :
    ((G ⧸ K →₀ R) ⊗[R] (H ⧸ L →₀ R)) ≃ₗ[R] ((G × H) ⧸ K.prod L →₀ R) :=
  (finsuppTensorFinsupp' R (G ⧸ K) (H ⧸ L)).trans
    (Finsupp.domLCongr (productQuotient K L).symm)

private theorem cosetTensor_tmul_apply (a : G ⧸ K →₀ R) (b : H ⧸ L →₀ R)
    (q : (G × H) ⧸ K.prod L) :
    cosetTensor K L R (a ⊗ₜ[R] b) q =
      a (productQuotient K L q).1 * b (productQuotient K L q).2 := by
  simp only [cosetTensor, LinearEquiv.trans_apply, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  exact finsuppTensorFinsupp'_apply_apply R _ _ a b _ _

private theorem permRep_cosetTensor (g : G × H) (a : G ⧸ K →₀ R) (b : H ⧸ L →₀ R) :
    permRep R (K.prod L) g (cosetTensor K L R (a ⊗ₜ[R] b)) =
      cosetTensor K L R ((permRep R K g.1 a) ⊗ₜ[R] (permRep R L g.2 b)) := by
  ext q
  simp only [permRep, permutation_apply, cosetTensor_tmul_apply, productQuotient_smul,
    Prod.fst_inv, Prod.snd_inv]

private def productTensorLinear : ((LevelHeckeAlgebra R K) ⊗[R] (LevelHeckeAlgebra R L)) →ₗ[R]
    LevelHeckeAlgebra R (K.prod L) :=
  let P := fixedVectors (permRep R (K.prod L)) (K.prod L)
  let f := (cosetTensor K L R).toLinearMap.comp
    (TensorProduct.map (fixedVectors (permRep R K) K).subtype
      (fixedVectors (permRep R L) L).subtype)
  f.codRestrict P fun t => by
    change (HeckeSpace R K K) ⊗[R] (HeckeSpace R L L) at t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      intro k
      change permRep R (K.prod L) (k : G × H) (cosetTensor K L R (a.1 ⊗ₜ[R] b.1)) = _
      have ha : permRep R K (k : G × H).1 a.1 = a.1 :=
        a.property ⟨k.1.1, k.2.1⟩
      have hb : permRep R L (k : G × H).2 b.1 = b.1 :=
        b.property ⟨k.1.2, k.2.2⟩
      rw [permRep_cosetTensor, ha, hb]
      rfl
    | add x y hx hy => rw [map_add]; exact P.add_mem hx hy

/-- The external product of two Hecke elements at the product level. -/
def productElement (a : LevelHeckeAlgebra R K) (b : LevelHeckeAlgebra R L) :
    LevelHeckeAlgebra R (K.prod L) := productTensorLinear K L R (a ⊗ₜ[R] b)

@[simp] theorem productElement_apply (a : LevelHeckeAlgebra R K) (b : LevelHeckeAlgebra R L)
    (q : (G × H) ⧸ K.prod L) :
    (productElement K L R a b).1 q =
      a.1 (productQuotient K L q).1 *
        b.1 (productQuotient K L q).2 :=
  cosetTensor_tmul_apply K L R a.1 b.1 q

private theorem productElement_one :
    productElement K L R 1 1 = 1 := by
  apply Subtype.ext
  change cosetTensor K L R (Finsupp.single _ 1 ⊗ₜ[R] Finsupp.single _ 1) = Finsupp.single _ 1
  simp only [cosetTensor, LinearEquiv.trans_apply, finsuppTensorFinsupp'_single_tmul_single,
    mul_one, Finsupp.domLCongr_single, productQuotient_symm_mk, Prod.one_eq_mk]

private theorem cosetTensor_linearCombination {W : Type*} [AddCommGroup W] [Module R W]
    (v : (G × H) ⧸ K.prod L → W) (a : G ⧸ K →₀ R) (b : H ⧸ L →₀ R) :
    Finsupp.linearCombination R v (cosetTensor K L R (a ⊗ₜ[R] b)) =
      a.sum (fun q r => b.sum (fun p s => (r * s) • v ((productQuotient K L).symm (q, p)))) := by
  classical
  conv_lhs => rw [← Finsupp.sum_single a, ← Finsupp.sum_single b]
  simp only [cosetTensor, Finsupp.sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
    LinearEquiv.trans_apply, finsuppTensorFinsupp'_single_tmul_single, Finsupp.domLCongr_single,
    Finsupp.linearCombination_single]
  exact Finset.sum_comm

variable {R}

/-- The external product acts by the iterated sum over the two factor coset spaces. -/
theorem productElement_smul {W : Type*} [AddCommGroup W] [Module R W]
    (ρ : Representation R (G × H) W) (a : LevelHeckeAlgebra R K) (b : LevelHeckeAlgebra R L)
    (v : fixedVectors ρ (K.prod L)) :
    ((productElement K L R a b • v : fixedVectors ρ (K.prod L)) : W) =
      a.1.sum fun q r => b.1.sum fun p s =>
        (r * s) • ρ (Quotient.out q, Quotient.out p) v := by
  change Finsupp.linearCombination R (cosetVector ρ v)
    (cosetTensor K L R (a.1 ⊗ₜ[R] b.1)) = _
  rw [cosetTensor_linearCombination]
  refine Finsupp.sum_congr fun q _ => Finsupp.sum_congr fun p _ => ?_
  have hp : (productQuotient K L).symm (q, p) =
      (((Quotient.out q, Quotient.out p) : G × H) : (G × H) ⧸ K.prod L) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' p,
      productQuotient_symm_mk]
  rw [hp, cosetVector_mk]

/-- On a pure tensor of fixed vectors, the external product acts by the two factor
actions. -/
theorem productElement_smul_tmul {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (ρ : Representation R G V) (σ : Representation R H W)
    (a : LevelHeckeAlgebra R K) (b : LevelHeckeAlgebra R L)
    (v : fixedVectors ρ K) (w : fixedVectors σ L)
    (z : fixedVectors
      (Representation.tprod (ρ.comp (MonoidHom.fst G H)) (σ.comp (MonoidHom.snd G H)))
      (K.prod L)) (hz : z.1 = v.1 ⊗ₜ[R] w.1) :
    (productElement K L R a b • z).1 = (a • v).1 ⊗ₜ[R] (b • w).1 := by
  have h := productElement_smul K L _ a b z
  refine h.trans ?_
  rw [hz, show (a • v).1 = _ from heckeAct_apply ρ K K a v,
    show (b • w).1 = _ from heckeAct_apply σ L L b w]
  simp only [Finsupp.sum, Representation.tprod_apply, MonoidHom.comp_apply,
    MonoidHom.coe_fst, MonoidHom.coe_snd, TensorProduct.map_tmul,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul]
  exact Finset.sum_comm

private theorem productElement_mul (a a' : LevelHeckeAlgebra R K) (b b' : LevelHeckeAlgebra R L) :
    productElement K L R (a * a') (b * b') =
      productElement K L R a b * productElement K L R a' b' := by
  apply Subtype.ext
  have h := productElement_smul K L (permRep R (K.prod L)) a b
    (show HeckeSpace R (K.prod L) (K.prod L) from productElement K L R a' b')
  refine Eq.trans ?_ h.symm
  have hK := heckeAct_apply (permRep R K) K K a a'
  have hL := heckeAct_apply (permRep R L) L L b b'
  change cosetTensor K L R ((a * a').1 ⊗ₜ[R] (b * b').1) = _
  rw [show (a * a').1 = _ from hK,
    show (b * b').1 = _ from hL]
  simp only [Finsupp.sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
    TensorProduct.smul_tmul_smul, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  exact congrArg ((a.1 q * b.1 p) • ·)
    (permRep_cosetTensor K L R (Quotient.out q, Quotient.out p) a'.1 b'.1).symm

variable (R)

/-- The tensor product of the factor Hecke algebras maps to the product-level algebra. -/
def productTensorHom : ((LevelHeckeAlgebra R K) ⊗[R] (LevelHeckeAlgebra R L)) →ₐ[R]
    LevelHeckeAlgebra R (K.prod L) :=
  AlgHom.ofLinearMap (productTensorLinear K L R)
    (productElement_one K L R) (by
      intro x y
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂]
      | tmul a b =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
        | tmul a' b' =>
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          exact productElement_mul K L a a' b b')

@[simp] theorem productTensorHom_tmul (a : LevelHeckeAlgebra R K) (b : LevelHeckeAlgebra R L) :
    productTensorHom K L R (a ⊗ₜ[R] b) = productElement K L R a b := rfl

open Classical in
/-- The product of double coset indicators is the indicator for the product double coset. -/
theorem productElement_doubleCoset [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace H] [IsTopologicalGroup H] (K₀ : CompactOpenLevel G) (L₀ : CompactOpenLevel H)
    (g : G) (h : H) :
    productElement K₀.subgroup L₀.subgroup R (doubleCoset K₀ g) (doubleCoset L₀ h) =
      doubleCoset (K₀.prod L₀) (g, h) := by
  apply Subtype.ext
  ext q
  rw [productElement_apply]
  change ((heckeElement R K₀ K₀ g).1 _) * ((heckeElement R L₀ L₀ h).1 _) =
    (heckeElement R (K₀.prod L₀) (K₀.prod L₀) (g, h)).1 q
  refine Eq.trans ?_ (heckeElement_apply R (K₀.prod L₀) (K₀.prod L₀) (g, h) q).symm
  rw [heckeElement_apply, heckeElement_apply]
  change _ = if q ∈ MulAction.orbit (K₀.subgroup.prod L₀.subgroup)
    ((g, h) : (G × H) ⧸ K₀.subgroup.prod L₀.subgroup) then 1 else 0
  have horbit : q ∈ MulAction.orbit (K₀.subgroup.prod L₀.subgroup)
      ((g, h) : (G × H) ⧸ K₀.subgroup.prod L₀.subgroup) ↔
      (productQuotient K₀.subgroup L₀.subgroup q).1 ∈
        MulAction.orbit K₀.subgroup (g : G ⧸ K₀.subgroup) ∧
      (productQuotient K₀.subgroup L₀.subgroup q).2 ∈
        MulAction.orbit L₀.subgroup (h : H ⧸ L₀.subgroup) := by
    constructor
    · rintro ⟨k, rfl⟩
      simp only [MulAction.subgroup_smul_def, productQuotient_smul, productQuotient_mk]
      exact ⟨⟨⟨k.1.1, k.2.1⟩, rfl⟩, ⟨⟨k.1.2, k.2.2⟩, rfl⟩⟩
    · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
      refine ⟨⟨(k.1, l.1), ⟨k.2, l.2⟩⟩, (productQuotient _ _).injective ?_⟩
      change productQuotient K₀.subgroup L₀.subgroup
        ((k.1, l.1) • ((g, h) : (G × H) ⧸ K₀.subgroup.prod L₀.subgroup)) = _
      rw [productQuotient_smul, productQuotient_mk]
      exact Prod.ext hk hl
  rw [horbit]
  split_ifs <;> simp_all

section Transport

variable {J : Type*} [Group J] {P : Subgroup J}
variable (e : J ≃* G × H) (hP : P.map e.toMonoidHom = K.prod L)

/-- The product-level tensor map transported along a given splitting of the group. -/
def productTensorHomOfEquiv :
    ((LevelHeckeAlgebra R K) ⊗[R] (LevelHeckeAlgebra R L)) →ₐ[R] LevelHeckeAlgebra R P :=
  (levelHeckeCongr e hP R).symm.toAlgHom.comp (productTensorHom K L R)

@[simp] theorem levelHeckeCongr_productTensorHomOfEquiv
    (t : (LevelHeckeAlgebra R K) ⊗[R] (LevelHeckeAlgebra R L)) :
    levelHeckeCongr e hP R (productTensorHomOfEquiv K L R e hP t) = productTensorHom K L R t :=
  (levelHeckeCongr e hP R).apply_symm_apply _

theorem productTensorHomOfEquiv_tmul_apply (a : LevelHeckeAlgebra R K)
    (b : LevelHeckeAlgebra R L) (g : J) :
    (productTensorHomOfEquiv K L R e hP (a ⊗ₜ[R] b)).1 (g : J ⧸ P) =
      a.1 ((e g).1 : G ⧸ K) * b.1 ((e g).2 : H ⧸ L) := by
  rw [← levelHeckeCongr_apply_mk e hP _ g, levelHeckeCongr_productTensorHomOfEquiv,
    productTensorHom_tmul]
  exact productElement_apply K L R a b (e g : (G × H) ⧸ K.prod L)

variable {R}

/-- The iterated coset sum also computes the transported action on fixed vectors. -/
theorem productTensorHomOfEquiv_tmul_smul {W : Type*} [AddCommGroup W] [Module R W]
    (ρ : Representation R (G × H) W) (a : LevelHeckeAlgebra R K) (b : LevelHeckeAlgebra R L)
    (v : fixedVectors (ρ.comp e.toMonoidHom) P) :
    (productTensorHomOfEquiv K L R e hP (a ⊗ₜ[R] b) • v).1 =
      a.1.sum fun q r => b.1.sum fun p s =>
        (r * s) • ρ (Quotient.out q, Quotient.out p) v := by
  rw [← levelHeckeCongr_smul e hP ρ _ v, levelHeckeCongr_productTensorHomOfEquiv,
    productTensorHom_tmul]
  exact productElement_smul K L ρ a b (fixedVectorsOfEquiv e hP ρ v)

end Transport

section TransportDoubleCoset

variable {J : Type*} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H]

/-- In split coordinates a tensor of double cosets is the indicator of the
double coset of the pair. -/
theorem productTensorHomOfEquiv_doubleCoset (P : CompactOpenLevel J)
    (K₀ : CompactOpenLevel G) (L₀ : CompactOpenLevel H) (e : J ≃* G × H)
    (hP : P.subgroup.map e.toMonoidHom = K₀.subgroup.prod L₀.subgroup) (g : G) (h : H) :
    productTensorHomOfEquiv K₀.subgroup L₀.subgroup R e hP
        (doubleCoset K₀ g ⊗ₜ[R] doubleCoset L₀ h) =
      doubleCoset P (e.symm (g, h)) := by
  apply (levelHeckeCongr e hP R).injective
  rw [levelHeckeCongr_productTensorHomOfEquiv, productTensorHom_tmul, productElement_doubleCoset]
  have heq := levelHeckeCongr_doubleCoset e (R := R) P (K₀.prod L₀) hP (e.symm (g, h))
  rw [MulEquiv.apply_symm_apply] at heq
  exact heq.symm

end TransportDoubleCoset

end Langlands.Shimura.LevelHecke
