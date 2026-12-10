import Langlands.Representation.RealReductive.TwistedWeylGeometry
import Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroup
import Langlands.Geometry.Manifold.LinearLieGroup.Units
import Langlands.Geometry.Manifold.LinearLieGroup.AdjointHaar
import Mathlib.Data.Matrix.Block

/-! # The matrix realization of the order-two extension -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.TwistedWeyl

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open Matrix Set _root_.Topology Filter NormedSpace Langlands.LinearLieGroup
open scoped Matrix.Norms.L2Operator Topology

/-- The extra scalar records the component, including in dimension zero. -/
abbrev ExtensionAlgebra (n : ℕ) := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ × ℝ

variable {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "A" => MatrixAlgebra n
local notation "B" => ExtensionAlgebra n
local notation "G" => ComplexGroup n

@[simp] private theorem matrixOf_mul (g h : G) : matrixOf (g * h) = matrixOf g * matrixOf h := rfl
@[simp] private theorem matrixOf_star (g : G) : matrixOf (star g) = star (matrixOf g) := rfl
@[simp] private theorem matrixOf_one : matrixOf (1 : G) = 1 := rfl

private theorem compactInverseUnits_involution : Function.Involutive ((compactInvolution n).inverseUnits : G → G) := by
  intro g
  simp only [compactInverseUnits_apply, star_inv, inv_inv, star_star]

/-- The embedding on the identity component is the graph of the involution, in diagonal blocks. -/
def evenUnit (n : ℕ) : ComplexGroup n →* (ExtensionAlgebra n)ˣ where
  toFun g :=
    { val := (fromBlocks (matrixOf g) 0 0 (matrixOf ((compactInvolution n).inverseUnits g)), 1)
      inv := (fromBlocks (matrixOf g⁻¹) 0 0 (matrixOf ((compactInvolution n).inverseUnits g⁻¹)), 1)
      val_inv := by
        apply Prod.ext
        · change fromBlocks (matrixOf g) 0 0 (matrixOf ((compactInvolution n).inverseUnits g)) *
            fromBlocks (matrixOf g⁻¹) 0 0 (matrixOf ((compactInvolution n).inverseUnits g⁻¹)) = 1
          simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
            ← matrixOf_mul, ← map_mul, mul_inv_cancel, map_one, matrixOf_one, fromBlocks_one]
        · exact mul_one _
      inv_val := by
        apply Prod.ext
        · change fromBlocks (matrixOf g⁻¹) 0 0 (matrixOf ((compactInvolution n).inverseUnits g⁻¹)) *
            fromBlocks (matrixOf g) 0 0 (matrixOf ((compactInvolution n).inverseUnits g)) = 1
          simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
            ← matrixOf_mul, ← map_mul, inv_mul_cancel, map_one, matrixOf_one, fromBlocks_one]
        · exact mul_one _ }
  map_one' := Units.ext (by
    apply Prod.ext
    · change fromBlocks (matrixOf (1 : ComplexGroup n)) 0 0
        (matrixOf ((compactInvolution n).inverseUnits 1)) = 1
      simp only [map_one, matrixOf_one, fromBlocks_one]
    · rfl)
  map_mul' g h := Units.ext (by
    apply Prod.ext
    · change fromBlocks (matrixOf (g * h)) 0 0 (matrixOf ((compactInvolution n).inverseUnits (g * h))) =
        fromBlocks (matrixOf g) 0 0 (matrixOf ((compactInvolution n).inverseUnits g)) * fromBlocks (matrixOf h) 0 0 (matrixOf ((compactInvolution n).inverseUnits h))
      simp only [map_mul, matrixOf_mul, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        zero_add, add_zero]
    · exact (mul_one (1 : ℝ)).symm)

@[simp] theorem evenUnit_val (g : G) :
    (evenUnit n g).val = (fromBlocks (matrixOf g) 0 0 (matrixOf ((compactInvolution n).inverseUnits g)), 1) := rfl

theorem evenUnit_injective : Function.Injective (evenUnit n) := by
  intro g h he
  exact matrixOf_injective (congrArg (fun x : Bˣ => x.val.1.toBlocks₁₁) he)

private def swapMatrix (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  fromBlocks 0 1 1 0

private theorem blockSwap_sq (n : ℕ) : swapMatrix n * swapMatrix n = 1 := by
  simp only [swapMatrix, fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, zero_add,
    add_zero, fromBlocks_one]

/-- The nonidentity element of the component group swaps the two matrix blocks. -/
def swapUnit (n : ℕ) : (ExtensionAlgebra n)ˣ :=
  ⟨(swapMatrix n, -1), (swapMatrix n, -1),
    Prod.ext (blockSwap_sq n) (by norm_num), Prod.ext (blockSwap_sq n) (by norm_num)⟩

@[simp] theorem swapUnit_sq (n : ℕ) : swapUnit n * swapUnit n = 1 := mul_inv_cancel (swapUnit n)

@[simp] theorem swapUnit_inv (n : ℕ) : (swapUnit n)⁻¹ = swapUnit n := rfl

theorem swapUnit_mul_evenUnit (g : G) : swapUnit n * evenUnit n g = evenUnit n ((compactInvolution n).inverseUnits g) * swapUnit n := by
  apply Units.ext
  apply Prod.ext
  · change fromBlocks 0 1 1 0 * fromBlocks (matrixOf g) 0 0 (matrixOf ((compactInvolution n).inverseUnits g)) =
      fromBlocks (matrixOf ((compactInvolution n).inverseUnits g)) 0 0 (matrixOf ((compactInvolution n).inverseUnits ((compactInvolution n).inverseUnits g))) * fromBlocks 0 1 1 0
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      Matrix.one_mul, zero_add, add_zero, compactInverseUnits_involution g]
  · change (-1 : ℝ) * 1 = 1 * -1
    simp only [one_mul, mul_one]

/-- Right translation by the swap parametrizes the odd component by the complex group. -/
def oddUnit (n : ℕ) (g : ComplexGroup n) : (ExtensionAlgebra n)ˣ := evenUnit n g * swapUnit n

@[simp] theorem oddUnit_sign (g : G) : (oddUnit n g).val.2 = -1 := by
  change (1 : ℝ) * -1 = _
  rw [one_mul]

theorem evenUnit_mul_oddUnit (g h : G) : evenUnit n g * oddUnit n h = oddUnit n (g * h) := by
  simp only [oddUnit, map_mul, mul_assoc]

theorem oddUnit_mul_evenUnit (g h : G) : oddUnit n g * evenUnit n h = oddUnit n (g * (compactInvolution n).inverseUnits h) := by
  simp only [oddUnit, mul_assoc, swapUnit_mul_evenUnit, map_mul]

theorem oddUnit_mul_oddUnit (g h : G) : oddUnit n g * oddUnit n h = evenUnit n (g * (compactInvolution n).inverseUnits h) := by
  rw [show oddUnit n h = evenUnit n h * swapUnit n from rfl, ← mul_assoc,
    oddUnit_mul_evenUnit, oddUnit, mul_assoc, swapUnit_sq, mul_one]

theorem oddUnit_injective : Function.Injective (oddUnit n) :=
  fun _ _ he => evenUnit_injective (mul_right_cancel he)

/-- The extension of a subgroup stable under the inverse adjoint, represented in matrices. -/
def liftToExtension (P : Subgroup G)
    (hP : ∀ g ∈ P, (compactInvolution n).inverseUnits g ∈ P) : Subgroup Bˣ where
  carrier := evenUnit n '' (P : Set G) ∪ oddUnit n '' (P : Set G)
  one_mem' := Or.inl ⟨1, P.one_mem, map_one _⟩
  mul_mem' := by
    rintro a b (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) (⟨h, hh, rfl⟩ | ⟨h, hh, rfl⟩)
    · exact Or.inl ⟨g * h, P.mul_mem hg hh, map_mul _ _ _⟩
    · exact Or.inr ⟨g * h, P.mul_mem hg hh, (evenUnit_mul_oddUnit _ _).symm⟩
    · exact Or.inr ⟨_, P.mul_mem hg (hP h hh), (oddUnit_mul_evenUnit _ _).symm⟩
    · exact Or.inl ⟨_, P.mul_mem hg (hP h hh), (oddUnit_mul_oddUnit _ _).symm⟩
  inv_mem' := by
    rintro a (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
    · exact Or.inl ⟨g⁻¹, P.inv_mem hg, map_inv _ _⟩
    · refine Or.inr ⟨_, hP g⁻¹ (P.inv_mem hg), ?_⟩
      simp only [oddUnit, _root_.mul_inv_rev, swapUnit_inv, ← map_inv, swapUnit_mul_evenUnit]

theorem evenUnit_mem {P : Subgroup G}
    {hP : ∀ g ∈ P, (compactInvolution n).inverseUnits g ∈ P} {g : G} (hg : g ∈ P) : evenUnit n g ∈ liftToExtension P hP := by
  change evenUnit n g ∈ evenUnit n '' (P : Set G) ∪ oddUnit n '' (P : Set G)
  exact Or.inl ⟨g, hg, rfl⟩

theorem oddUnit_mem {P : Subgroup G}
    {hP : ∀ g ∈ P, (compactInvolution n).inverseUnits g ∈ P} {g : G} (hg : g ∈ P) : oddUnit n g ∈ liftToExtension P hP := by
  change oddUnit n g ∈ evenUnit n '' (P : Set G) ∪ oddUnit n '' (P : Set G)
  exact Or.inr ⟨g, hg, rfl⟩

local notation "L" => Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ

private theorem topLeft_mul_eq (P Q : L) :
    (P * Q).toBlocks₁₁ = P.toBlocks₁₁ * Q.toBlocks₁₁ + P.toBlocks₁₂ * Q.toBlocks₂₁ := by
  conv_lhs => rw [← fromBlocks_toBlocks P, ← fromBlocks_toBlocks Q, fromBlocks_multiply]
  rfl

private theorem topLeft_one : (1 : L).toBlocks₁₁ = (1 : M) := by
  ext i j
  change (1 : L) (Sum.inl i) (Sum.inl j) = (1 : M) i j
  simp only [Matrix.one_apply, Sum.inl.injEq]

theorem range_evenUnit (n : ℕ) : Set.range (evenUnit n) =
    {x : (ExtensionAlgebra n)ˣ | x.val.2 = 1 ∧ x.val.1.toBlocks₁₂ = 0 ∧
      x.val.1.toBlocks₂₁ = 0 ∧ x.val.1.toBlocks₂₂ = star (x⁻¹ : (ExtensionAlgebra n)ˣ).val.1.toBlocks₁₁} := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨rfl, rfl, rfl, ?_⟩
    change matrixOf ((compactInvolution n).inverseUnits g) = star (matrixOf g⁻¹)
    rw [compactInverseUnits_apply, matrixOf_star]
  · rintro ⟨hs, h₁₂, h₂₁, h₂₂⟩
    let p : Matrix (Fin n) (Fin n) ℂ := x.val.1.toBlocks₁₁
    let q : Matrix (Fin n) (Fin n) ℂ := (x⁻¹ : (ExtensionAlgebra n)ˣ).val.1.toBlocks₁₁
    have hpq : p * q = 1 := by
      have he := congrArg (fun w : ExtensionAlgebra n => w.1.toBlocks₁₁) x.mul_inv
      change (x.val.1 * (x⁻¹ : (ExtensionAlgebra n)ˣ).val.1).toBlocks₁₁ =
        (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₁₁ at he
      simpa only [topLeft_mul_eq, h₁₂, Matrix.zero_mul, add_zero, topLeft_one] using he
    have hqp : q * p = 1 := by
      have he := congrArg (fun w : ExtensionAlgebra n => w.1.toBlocks₁₁) x.inv_mul
      change ((x⁻¹ : (ExtensionAlgebra n)ˣ).val.1 * x.val.1).toBlocks₁₁ =
        (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₁₁ at he
      simpa only [topLeft_mul_eq, h₂₁, Matrix.mul_zero, add_zero, topLeft_one] using he
    let g : ComplexGroup n := ⟨fun _ => p, fun _ => q, funext fun _ => hpq, funext fun _ => hqp⟩
    refine ⟨g, Units.ext (Prod.ext ?_ hs.symm)⟩
    change fromBlocks p 0 0 (matrixOf ((compactInvolution n).inverseUnits g)) = x.val.1
    rw [compactInverseUnits_apply, matrixOf_star]
    exact ext_iff_blocks.mpr ⟨rfl, h₁₂.symm, h₂₁.symm, h₂₂.symm⟩

private theorem continuous_toBlocks₁₁ : Continuous (Matrix.toBlocks₁₁ : L → M) :=
  continuous_matrix fun i j => continuous_id.matrix_elem (Sum.inl i) (Sum.inl j)

private theorem continuous_toBlocks₁₂ : Continuous (Matrix.toBlocks₁₂ : L → M) :=
  continuous_matrix fun i j => continuous_id.matrix_elem (Sum.inl i) (Sum.inr j)

private theorem continuous_toBlocks₂₁ : Continuous (Matrix.toBlocks₂₁ : L → M) :=
  continuous_matrix fun i j => continuous_id.matrix_elem (Sum.inr i) (Sum.inl j)

private theorem continuous_toBlocks₂₂ : Continuous (Matrix.toBlocks₂₂ : L → M) :=
  continuous_matrix fun i j => continuous_id.matrix_elem (Sum.inr i) (Sum.inr j)

private theorem continuous_fromBlocks_diag {X : Type*} [TopologicalSpace X] {f g : X → M}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => (fromBlocks (f x) 0 0 (g x) : L)) := by
  refine continuous_matrix fun i j => ?_
  cases i with
  | inl i =>
    cases j with
    | inl j => exact hf.matrix_elem i j
    | inr j => exact continuous_const
  | inr i =>
    cases j with
    | inl j => exact continuous_const
    | inr j => exact hg.matrix_elem i j

theorem continuous_evenUnit (n : ℕ) : Continuous (evenUnit n) := by
  have h : Continuous (fun x : ComplexGroup n => (evenUnit n x).val) :=
    (continuous_fromBlocks_diag continuous_matrixOf (continuous_matrixOf.comp
      (continuous_inverseUnits (compactInvolution n)))).prodMk continuous_const
  apply Units.continuous_iff.mpr
  refine ⟨h, ?_⟩
  simpa only [Function.comp_def, map_inv] using h.comp continuous_inv

theorem isClosed_range_evenUnit (n : ℕ) : IsClosed (Set.range (evenUnit n)) := by
  rw [range_evenUnit]
  have h : Continuous (fun x : (ExtensionAlgebra n)ˣ => x.val.1) :=
    continuous_fst.comp Units.continuous_val
  exact (isClosed_eq (continuous_snd.comp Units.continuous_val) continuous_const).inter
    ((isClosed_eq (continuous_toBlocks₁₂.comp h) continuous_const).inter
      ((isClosed_eq (continuous_toBlocks₂₁.comp h) continuous_const).inter
        (isClosed_eq (continuous_toBlocks₂₂.comp h)
          ((continuous_toBlocks₁₁.comp (h.comp continuous_inv)).star))))

theorem isClosedEmbedding_evenUnit (n : ℕ) : IsClosedEmbedding (evenUnit n) := by
  let recover : (ExtensionAlgebra n)ˣ → MatrixAlgebra n × (MatrixAlgebra n)ᵐᵒᵖ := fun u =>
    (fun _ => u.val.1.toBlocks₁₁, MulOpposite.op (fun _ => (u⁻¹ : (ExtensionAlgebra n)ˣ).val.1.toBlocks₁₁))
  have hb : Continuous (fun u : (ExtensionAlgebra n)ˣ => u.val.1.toBlocks₁₁) :=
    continuous_toBlocks₁₁.comp (continuous_fst.comp Units.continuous_val)
  have hrec : Continuous recover :=
    (continuous_pi fun _ => hb).prodMk (MulOpposite.continuous_op.comp
      (continuous_pi fun _ => hb.comp continuous_inv))
  have hre : recover ∘ evenUnit n = Units.embedProduct (MatrixAlgebra n) := by
    funext g
    apply Prod.ext
    · funext i
      cases i
      rfl
    · apply MulOpposite.unop_injective
      funext i
      cases i
      rfl
  exact ⟨⟨IsInducing.of_comp (continuous_evenUnit n) hrec
      (hre.symm ▸ Units.isInducing_embedProduct), evenUnit_injective⟩,
    isClosed_range_evenUnit n⟩

theorem isClosedEmbedding_oddUnit (n : ℕ) : IsClosedEmbedding (oddUnit n) :=
  (Homeomorph.mulRight (swapUnit n)).isClosedEmbedding.comp (isClosedEmbedding_evenUnit n)

theorem isClosed_liftToExtension {P : Subgroup (ComplexGroup n)}
    {hP : ∀ g ∈ P, (compactInvolution n).inverseUnits g ∈ P}
    (hPc : IsClosed (P : Set (ComplexGroup n))) :
    IsClosed (liftToExtension P hP : Set (ExtensionAlgebra n)ˣ) := by
  change IsClosed (evenUnit n '' (P : Set G) ∪ oddUnit n '' (P : Set G))
  exact ((isClosedEmbedding_evenUnit n).isClosedMap _ hPc).union
    ((isClosedEmbedding_oddUnit n).isClosedMap _ hPc)

variable (n) in
private def diagBlockHom : (M × M) × ℝ →+* B where
  toFun a := (fromBlocks a.1.1 0 0 a.1.2, a.2)
  map_zero' := by
    apply Prod.ext
    · exact fromBlocks_zero
    · rfl
  map_one' := by
    apply Prod.ext
    · exact fromBlocks_one
    · rfl
  map_add' a b := by
    apply Prod.ext
    · change fromBlocks (a.1.1 + b.1.1) 0 0 (a.1.2 + b.1.2) =
        fromBlocks a.1.1 0 0 a.1.2 + fromBlocks b.1.1 0 0 b.1.2
      simp only [fromBlocks_add, add_zero]
    · rfl
  map_mul' a b := by
    apply Prod.ext
    · change fromBlocks (a.1.1 * b.1.1) 0 0 (a.1.2 * b.1.2) =
        fromBlocks a.1.1 0 0 a.1.2 * fromBlocks b.1.1 0 0 b.1.2
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
    · rfl

private theorem continuous_diagBlockHom (n : ℕ) : Continuous (diagBlockHom n) :=
  (continuous_fromBlocks_diag continuous_fst.fst continuous_fst.snd).prodMk continuous_snd

variable (n) in
/-- The Lie algebra of the order-two extension is the graph of `X ↦ -X*`. -/
def graphLieMap : A →ₗ[ℝ] B where
  toFun X := (fromBlocks (X ()) 0 0 (- star (X ())), 0)
  map_add' X Y := by
    apply Prod.ext
    · change fromBlocks (X () + Y ()) 0 0 (- star (X () + Y ())) =
        fromBlocks (X ()) 0 0 (- star (X ())) + fromBlocks (Y ()) 0 0 (- star (Y ()))
      simp only [fromBlocks_add, add_zero, star_add, neg_add]
    · exact (add_zero (0 : ℝ)).symm
  map_smul' r X := by
    apply Prod.ext
    · change fromBlocks (r • X ()) 0 0 (- star (r • X ())) =
        r • fromBlocks (X ()) 0 0 (- star (X ()))
      simp only [fromBlocks_smul, smul_zero, star_smul, star_trivial, smul_neg]
    · exact (smul_zero r).symm

theorem graphLieMap_injective (n : ℕ) : Function.Injective (graphLieMap n) := by
  intro X Y h
  funext i
  cases i
  exact congrArg (fun q : ExtensionAlgebra n => q.1.toBlocks₁₁) h

private theorem map_exp_real {U V : Type*} [NormedRing U] [NormedRing V]
    [NormedAlgebra ℝ U] [Algebra ℝ V] [CompleteSpace U] (f : U →+* V)
    (hf : Continuous f) (a : U) : f (exp a) = exp (f a) :=
  NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) f hf a
    ((expSeries_radius_eq_top ℝ U).symm ▸ edist_lt_top _ _)

private theorem exp_prod_fst {U V : Type*} [NormedRing U] [NormedRing V]
    [NormedAlgebra ℝ U] [NormedAlgebra ℝ V] [CompleteSpace U] [CompleteSpace V] (a : U × V) : (exp a).1 = exp a.1 :=
  map_exp_real (RingHom.fst U V) continuous_fst a

private theorem exp_prod_snd {U V : Type*} [NormedRing U] [NormedRing V]
    [NormedAlgebra ℝ U] [NormedAlgebra ℝ V] [CompleteSpace U] [CompleteSpace V] (a : U × V) : (exp a).2 = exp a.2 :=
  map_exp_real (RingHom.snd U V) continuous_snd a

@[simp] theorem expUnit_graphLieMap (X : A) :
    expUnit B (graphLieMap n X) = evenUnit n (expUnit A X) := by
  apply Units.ext
  change exp (diagBlockHom n ((X (), - star (X ())), 0)) =
    (fromBlocks (matrixOf (expUnit A X)) 0 0
      (matrixOf ((compactInvolution n).inverseUnits (expUnit A X))), 1)
  rw [← map_exp_real (diagBlockHom n) (continuous_diagBlockHom n),
    compactInverseUnits_apply, matrixOf_star]
  have eval_exp (Y : A) : (exp Y : A) () = exp (Y ()) :=
    map_exp_real (Pi.evalRingHom (fun _ : Unit => M) ()) (continuous_apply ()) Y
  change (fromBlocks (exp (((X (), -star (X ())), (0 : ℝ)) : (M × M) × ℝ)).1.1 0 0
      (exp (((X (), -star (X ())), (0 : ℝ)) : (M × M) × ℝ)).1.2,
      (exp (((X (), -star (X ())), (0 : ℝ)) : (M × M) × ℝ)).2) =
    (fromBlocks ((exp X : A) ()) 0 0 (star ((exp (-X) : A) ())), 1)
  simp only [exp_prod_fst, exp_prod_snd, eval_exp, exp_zero, Pi.neg_apply, ← star_neg, ← star_exp]

theorem isExpLieAlgebra_liftToExtension {P : Subgroup (ComplexGroup n)}
    {hP : ∀ g ∈ P, (compactInvolution n).inverseUnits g ∈ P}
    {W : Submodule ℝ (MatrixAlgebra n)} (hW : IsExpLieAlgebra P W) :
    IsExpLieAlgebra (liftToExtension P hP) (W.map (graphLieMap n)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩
    rw [expUnit_graphLieMap]
    exact evenUnit_mem (hW.expUnit_mem _ hX)
  · let eA := expPartialHomeomorph (MatrixAlgebra n)
    let eB := expPartialHomeomorph (ExtensionAlgebra n)
    let firstBlock : ExtensionAlgebra n → MatrixAlgebra n := fun X _ => X.1.toBlocks₁₁
    let f : ExtensionAlgebra n → MatrixAlgebra n := fun X => firstBlock (exp X)
    have hf : Continuous f := continuous_pi fun _ =>
      continuous_toBlocks₁₁.comp (continuous_fst.comp (Langlands.LinearLieGroup.contDiff_exp _ (n := 0)).continuous)
    have hf0 : f 0 = 1 := by
      funext i
      change (exp (0 : ExtensionAlgebra n)).1.toBlocks₁₁ = 1
      rw [exp_zero]
      exact topLeft_one
    let Y : ExtensionAlgebra n → MatrixAlgebra n := fun X => eA.symm (f X)
    have hY : ContinuousAt Y 0 := (eA.continuousAt_symm
      (hf0.symm ▸ one_mem_expPartialHomeomorph_target _)).comp hf.continuousAt
    have hY0 : Y 0 = 0 := by rw [show Y 0 = eA.symm (f 0) from rfl, hf0]; exact expPartialHomeomorph_symm_one _
    have hS : (eB.source ∩ (f ⁻¹' eA.target ∩ (fun X => graphLieMap n (Y X)) ⁻¹' eB.source)) ∩
        Y ⁻¹' hW.nhd ∈ 𝓝 (0 : ExtensionAlgebra n) := by
      have hs := eB.open_source.mem_nhds (zero_mem_expPartialHomeomorph_source _)
      have ht := eA.open_target.mem_nhds (one_mem_expPartialHomeomorph_target (MatrixAlgebra n))
      have hc : ContinuousAt (fun X => graphLieMap n (Y X)) 0 :=
        (graphLieMap n).continuous_of_finiteDimensional.continuousAt.comp hY
      have hYmem : Y ⁻¹' hW.nhd ∈ 𝓝 (0 : ExtensionAlgebra n) :=
        hY.preimage_mem_nhds (hY0 ▸ hW.isOpen_nhd.mem_nhds hW.zero_mem_nhd)
      exact inter_mem (inter_mem hs (inter_mem (hf.continuousAt.preimage_mem_nhds (hf0.symm ▸ ht))
        (hc.preimage_mem_nhds (by simpa only [hY0, map_zero] using hs)))) hYmem
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hS
    refine ⟨Metric.ball 0 r, Metric.isOpen_ball, Metric.mem_ball_self hr, fun X hx => (hball hx).1.1, ?_⟩
    intro X hx hX
    have hXt : f X ∈ eA.target := (hball hx).1.2.1
    have hXs : graphLieMap n (Y X) ∈ eB.source := (hball hx).1.2.2
    rcases hX with ⟨g, hgP, hg⟩ | ⟨g, _, hg⟩
    · have hfg : f X = g.val := by
        funext i
        cases i
        exact (congrArg (fun a : (ExtensionAlgebra n)ˣ => a.val.1.toBlocks₁₁) hg).symm
      have hYg : expUnit (MatrixAlgebra n) (Y X) = g :=
        Units.ext ((eA.right_inv hXt).trans hfg)
      have he : expUnit (ExtensionAlgebra n) (graphLieMap n (Y X)) = expUnit (ExtensionAlgebra n) X := by
        rw [expUnit_graphLieMap, hYg, hg]
      refine ⟨Y X, hW.mem_of_mem_nhd (hball hx).2 (hYg.symm ▸ hgP), ?_⟩
      exact eB.injOn hXs (hball hx).1.1 (congrArg Units.val he)
    · have he := congrArg (fun a : (ExtensionAlgebra n)ˣ => a.val.2) hg
      rw [oddUnit_sign] at he
      change (-1 : ℝ) = (exp X).2 at he
      rw [exp_prod_snd, ← Real.exp_eq_exp_ℝ] at he
      linarith [Real.exp_pos X.2]

section Components

variable {n : ℕ} (P : Subgroup (ComplexGroup n))
  (hP : ∀ (g : ComplexGroup n), g ∈ P → (compactInvolution n).inverseUnits g ∈ P)

/-- The embedding of the original group into the even component of its extension. -/
def evenIn : ↥P →* ↥(liftToExtension P hP) where
  toFun g := ⟨evenUnit n g, evenUnit_mem g.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- The parametrization of the odd component of the extension. -/
def oddIn (g : P) : ↥(liftToExtension P hP) := ⟨oddUnit n g, oddUnit_mem g.2⟩

@[simp] theorem evenIn_val (g : P) : (evenIn P hP g).val = evenUnit n g := rfl

@[simp] theorem oddIn_val (g : P) : (oddIn P hP g).val = oddUnit n g := rfl

@[simp] theorem oddIn_one_val : (oddIn P hP 1).val = swapUnit n := by
  simp [oddUnit]

theorem oddIn_eq_mul (g : P) : oddIn P hP g = evenIn P hP g * oddIn P hP 1 := by
  apply Subtype.ext
  change oddUnit n g = (evenIn P hP g).val * (oddIn P hP 1).val
  rw [evenIn_val, oddIn_one_val, oddUnit]

theorem oddIn_injective : Function.Injective (oddIn P hP) :=
  fun _ _ he => Subtype.ext (oddUnit_injective (congrArg Subtype.val he))

theorem even_or_odd (g : ↥(liftToExtension P hP)) :
    (∃ h : P, evenIn P hP h = g) ∨ ∃ h : P, oddIn P hP h = g := by
  have hg : g.val ∈ evenUnit n '' (P : Set (ComplexGroup n)) ∪ oddUnit n '' (P : Set (ComplexGroup n)) := g.2
  rcases hg with ⟨h, hh, he⟩ | ⟨h, hh, he⟩
  · exact Or.inl ⟨⟨h, hh⟩, Subtype.ext he⟩
  · exact Or.inr ⟨⟨h, hh⟩, Subtype.ext he⟩

theorem ranges_evenIn_oddIn_disjoint : Disjoint (Set.range (evenIn P hP)) (Set.range (oddIn P hP)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, rfl⟩ ⟨y, he⟩
  have he' := congrArg (fun z : ↥(liftToExtension P hP) => z.val.val.2) he
  change (oddUnit n y).val.2 = 1 at he'
  rw [oddUnit_sign] at he'
  norm_num at he'

theorem range_evenIn : Set.range (evenIn P hP) =
    {x : ↥(liftToExtension P hP) | 0 < x.val.val.2} := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    exact (zero_lt_one : (0 : ℝ) < 1)
  · intro hx
    rcases even_or_odd P hP x with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · exact ⟨g, rfl⟩
    · change 0 < (oddUnit n g).val.2 at hx
      rw [oddUnit_sign] at hx
      norm_num at hx

theorem isOpenEmbedding_evenIn : IsOpenEmbedding (evenIn P hP) := by
  refine ⟨?_, ?_⟩
  · apply (IsEmbedding.subtypeVal.of_comp_iff).mp
    exact (isClosedEmbedding_evenUnit n).isEmbedding.comp IsEmbedding.subtypeVal
  · rw [range_evenIn]
    exact isOpen_lt continuous_const
      (continuous_snd.comp (Units.continuous_val.comp continuous_subtype_val))

theorem isOpenEmbedding_oddIn : IsOpenEmbedding (oddIn P hP) := by
  have h : oddIn P hP = (Homeomorph.mulRight (oddIn P hP 1)) ∘ evenIn P hP :=
    funext (oddIn_eq_mul P hP)
  rw [h]
  exact (Homeomorph.mulRight _).isOpenEmbedding.comp (isOpenEmbedding_evenIn P hP)

set_option maxHeartbeats 600000 in
/-- Conjugation of an odd point by an even point realizes twisted conjugation. -/
theorem evenIn_conj_oddIn (x u : ↥P) :
    (evenIn P hP x)⁻¹ * oddIn P hP u * evenIn P hP x =
      oddIn P hP ⟨(x : ComplexGroup n)⁻¹ * (u : ComplexGroup n) * (compactInvolution n).inverseUnits (x : ComplexGroup n),
        P.mul_mem (P.mul_mem (P.inv_mem x.2) u.2) (hP x x.2)⟩ := by
  apply Subtype.ext
  change (evenUnit n (x : ComplexGroup n))⁻¹ * oddUnit n (u : ComplexGroup n) * evenUnit n x =
    oddUnit n ((x : ComplexGroup n)⁻¹ * (u : ComplexGroup n) * (compactInvolution n).inverseUnits x)
  rw [← map_inv, evenUnit_mul_oddUnit, oddUnit_mul_evenUnit]

end Components

/-- The graph coordinates restrict to every subgroup Lie algebra. -/
def graphLieEquivOn (W : Submodule ℝ A) : W ≃ₗ[ℝ] W.map (graphLieMap n) :=
  Submodule.equivMapOfInjective (graphLieMap n) (graphLieMap_injective n) W

theorem graphLieEquivOn_symm_apply {W : Submodule ℝ A} (X : W.map (graphLieMap n)) (i : Unit) :
    ((graphLieEquivOn W).symm X : A) i = (X : B).1.toBlocks₁₁ := by
  cases i
  exact congrArg (fun Y : W.map (graphLieMap n) => (Y : B).1.toBlocks₁₁)
    ((graphLieEquivOn W).apply_symm_apply X)

private theorem oddUnit_blocks (g : G) :
    (oddUnit n g).val.1 = fromBlocks 0 (matrixOf g) (matrixOf ((compactInvolution n).inverseUnits g)) 0 := by
  change fromBlocks (matrixOf g) 0 0 (matrixOf ((compactInvolution n).inverseUnits g)) * swapMatrix n = _
  simp only [swapMatrix, fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one,
    zero_add, add_zero]

private theorem oddUnit_inv_blocks (g : G) :
    ((oddUnit n g)⁻¹ : Bˣ).val.1 =
      fromBlocks 0 (matrixOf ((compactInvolution n).inverseUnits g⁻¹)) (matrixOf g⁻¹) 0 := by
  rw [oddUnit, _root_.mul_inv_rev, swapUnit_inv, ← map_inv]
  change swapMatrix n * fromBlocks (matrixOf g⁻¹) 0 0 (matrixOf ((compactInvolution n).inverseUnits g⁻¹)) = _
  simp only [swapMatrix, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
    zero_add, add_zero]

section Adjoint

variable {P : Subgroup (ComplexGroup n)}
  {hP : ∀ (g : ComplexGroup n), g ∈ P → (compactInvolution n).inverseUnits g ∈ P}
  {W : Submodule ℝ (MatrixAlgebra n)}
  (h : IsExpLieAlgebra (liftToExtension P hP) (W.map (graphLieMap n)))

private theorem graphLieMap_symm {W : Submodule ℝ A} (X : W.map (graphLieMap n)) :
    graphLieMap n ((graphLieEquivOn W).symm X : A) = (X : B) :=
  congrArg Subtype.val ((graphLieEquivOn W).apply_symm_apply X)

theorem adjoint_evenIn_apply (g : P) (X : W.map (graphLieMap n)) :
    ((graphLieEquivOn W).symm (h.adjoint (evenIn P hP g) X) : A) =
      (g.val : A) * ((graphLieEquivOn W).symm X : A) * ((g.val⁻¹ : G) : A) := by
  funext i
  cases i
  rw [graphLieEquivOn_symm_apply, h.adjoint_val, ← graphLieMap_symm X]
  let U : A := (graphLieEquivOn W).symm X
  change ((fromBlocks (matrixOf g.val) 0 0 (matrixOf ((compactInvolution n).inverseUnits g.val)) *
     fromBlocks (U ()) 0 0 (- star (U ()))) *
     fromBlocks (matrixOf g.val⁻¹) 0 0 (matrixOf ((compactInvolution n).inverseUnits g.val⁻¹))).toBlocks₁₁ =
      matrixOf g.val * U () * matrixOf g.val⁻¹
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
    toBlocks_fromBlocks₁₁]

theorem adjoint_oddIn_apply (g : P) (X : W.map (graphLieMap n)) :
    ((graphLieEquivOn W).symm (h.adjoint (oddIn P hP g) X) : A) =
      - ((compactInvolution n).twistLinear g.val ((graphLieEquivOn W).symm X : A)) := by
  funext i
  cases i
  rw [graphLieEquivOn_symm_apply, h.adjoint_val, ← graphLieMap_symm X, compactTwistLinear_apply]
  let U : A := (graphLieEquivOn W).symm X
  change (((oddUnit n g.val).val.1 * fromBlocks (U ()) 0 0 (- star (U ()))) *
    ((oddUnit n g.val)⁻¹ : Bˣ).val.1).toBlocks₁₁ = -(matrixOf g.val * star (U ()) * matrixOf g.val⁻¹)
  simp only [oddUnit_blocks, oddUnit_inv_blocks, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, toBlocks_fromBlocks₁₁]

end Adjoint

end Langlands.RealReductive.TwistedWeyl
