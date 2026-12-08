import Langlands.Shimura.Unitary.HarrisUnitaryCompactLaplacian
import Langlands.Shimura.Unitary.HarrisWeylDeterminant
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # The real centralizer dimension for placewise regular Harris points -/

noncomputable section

open Complex
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.ComplexRealForm

variable {S M : Type*} [AddCommGroup S] [Module ℝ S]
  [AddCommGroup M] [Module ℝ M] [Module ℂ M] (P : ComplexRealForm S M)

private theorem decompose_kernel (D : Module.End ℝ S) (A : Module.End ℂ M)
    (h : ∀ x, A (P.incl x) = P.incl (D x)) (x : A.ker) :
    D (P.re x.val) = 0 ∧ D (P.im x.val) = 0 := by
  have hzero : P.incl (D (P.re x.val)) + I • P.incl (D (P.im x.val)) = 0 := by
    rw [← h, ← h, ← map_smul, ← map_add, P.incl_re_add_I_smul_incl_im]
    exact LinearMap.mem_ker.mp x.property
  constructor
  · have hre := congrArg P.re hzero
    simpa only [map_add, P.re_incl, P.re_I_smul_incl, add_zero, map_zero] using hre
  · have him := congrArg P.im hzero
    simpa only [map_add, P.im_incl, P.im_I_smul_incl, zero_add, map_zero] using him

variable [IsScalarTower ℝ ℂ M]

/-- The kernel of a complexified map has the real kernel as a real form. -/
def kernelRealForm (D : Module.End ℝ S) (A : Module.End ℂ M)
    (h : ∀ x, A (P.incl x) = P.incl (D x)) : ComplexRealForm D.ker A.ker where
  incl :=
    { toFun := fun x => ⟨P.incl x.val, LinearMap.mem_ker.mpr (by rw [h, LinearMap.mem_ker.mp
          x.property, map_zero])⟩
      map_add' := fun x y => Subtype.ext (P.incl.map_add x.val y.val)
      map_smul' := fun a x => Subtype.ext (P.incl.map_smul a x.val) }
  re :=
    { toFun := fun x => ⟨P.re x.val, LinearMap.mem_ker.mpr (P.decompose_kernel D A h x).1⟩
      map_add' := fun x y => Subtype.ext (P.re.map_add x.val y.val)
      map_smul' := fun a x => Subtype.ext (P.re.map_smul a x.val) }
  im :=
    { toFun := fun x => ⟨P.im x.val, LinearMap.mem_ker.mpr (P.decompose_kernel D A h x).2⟩
      map_add' := fun x y => Subtype.ext (P.im.map_add x.val y.val)
      map_smul' := fun a x => Subtype.ext (P.im.map_smul a x.val) }
  incl_re_add_I_smul_incl_im := fun x => Subtype.ext (P.incl_re_add_I_smul_incl_im x.val)
  re_incl := fun x => Subtype.ext (P.re_incl x.val)
  im_incl := fun x => Subtype.ext (P.im_incl x.val)
  re_I_smul_incl := fun x => Subtype.ext (P.re_I_smul_incl x.val)
  im_I_smul_incl := fun x => Subtype.ext (P.im_I_smul_incl x.val)

theorem finrank_ker_realForm [FiniteDimensional ℝ S] [FiniteDimensional ℂ M]
    (D : Module.End ℝ S) (A : Module.End ℂ M)
    (h : ∀ x, A (P.incl x) = P.incl (D x)) :
    Module.finrank ℝ D.ker = Module.finrank ℂ A.ker := by
  let b := Module.finBasis ℝ D.ker
  rw [Module.finrank_eq_card_basis ((P.kernelRealForm D A h).basisComplex b), Fintype.card_fin]

end Langlands.ComplexRealForm

namespace Langlands.Shimura

open Langlands.BaseChange Langlands.JacquetLanglands

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G" => HarrisUnitaryGroup n I d
local notation "S" => HarrisUnitaryLieModel n I d
local notation "L" => HarrisUnitaryLieAlgebra n I
local notation "RF" => harrisUnitaryLieRealForm n I d

/-- A placewise regular element has a real centralizer Lie algebra of
dimension `n` for each real place. -/
def HarrisCartanTangentRankStatement : Prop :=
  ∀ (t : G), (∀ j, IsRegularSemisimple (harrisUnitaryComponentUnit t j)) →
    Module.finrank ℝ (harrisUnitaryAdjointDefect t).ker = Fintype.card I * n

theorem harrisCartanTangentRank : HarrisCartanTangentRankStatement (n := n) (I := I) (d := d) := by
  intro t ht
  let : FiniteDimensional ℂ L := inferInstanceAs (FiniteDimensional ℂ M)
  let D := harrisUnitaryAdjointDefect t
  let A (j : I) := adjointDefect (harrisUnitaryComponentUnit t j)
  let Ac : Module.End ℂ L := LinearMap.pi fun j => (A j).comp (LinearMap.proj j)
  have hext (x : S) : Ac ((RF).incl x) = (RF).incl (D x) := by
    apply HarrisUnitaryLieAlgebra.ext
    funext j
    exact (harrisUnitaryAdjointDefect_component t x j).symm
  let K := fun j => (A j).ker
  let f : Ac.ker →ₗ[ℂ] ((j : I) → K j) :=
    { toFun := fun x j => ⟨x.val j, LinearMap.mem_ker.mpr
        (congrArg (fun y : L => y j) (LinearMap.mem_ker.mp x.property))⟩
      map_add' := fun x y => funext fun _ => Subtype.ext rfl
      map_smul' := fun z x => funext fun _ => Subtype.ext rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro x y heq
      apply Subtype.ext
      apply HarrisUnitaryLieAlgebra.ext
      funext j
      exact congrArg (fun z : (j : I) → K j => (z j).val) heq
    · intro y
      let x : L := fun j => (y j).val
      have hx : Ac x = 0 := by
        apply HarrisUnitaryLieAlgebra.ext
        funext j
        exact LinearMap.mem_ker.mp (y j).property
      exact ⟨⟨x, LinearMap.mem_ker.mpr hx⟩, rfl⟩
  rw [(RF).finrank_ker_realForm D Ac hext, (LinearEquiv.ofBijective f hf).finrank_eq,
    Module.finrank_pi_fintype]
  simp only [K, A, finrank_ker_adjointDefect _ (ht _), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.cast_id]

local notation "v" => harrisUnitaryMatrix (n := n) (I := I) (d := d)

private theorem adjointDefect_ker_of_commute (t : G) (X : S) (h : Commute (v t) (X : M)) :
    X ∈ (harrisUnitaryAdjointDefect t).ker := by
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change ((harrisUnitaryLieModelAd t X : M) - (X : M)) = 0
  rw [coe_harrisUnitaryLieModelAd, h.eq, mul_assoc]
  change (X : M) * (↑(t.val * t.val⁻¹) : M) - X = 0
  rw [mul_inv_cancel]
  exact sub_eq_zero.mpr (mul_one _)

private theorem harrisLieAdInv_injective (b : G) : Function.Injective (harrisLieAdInv n I d b) := by
  intro X Y h
  apply Subtype.ext
  have he := congrArg (fun Z : S => (Z : M)) h
  simp only [harrisLieAdInv_apply] at he
  have hb : (↑b.val : M) * (↑b.val⁻¹ : M) = 1 := b.val.mul_inv
  have hcancel (x : M) :
      (↑b.val : M) * ((↑b.val⁻¹ : M) * x * b.val) * (↑b.val⁻¹ : M) = x := by
    calc
      _ = ((↑b.val : M) * (↑b.val⁻¹ : M)) * x * ((↑b.val : M) * (↑b.val⁻¹ : M)) := by
        simp only [mul_assoc]
      _ = x := by rw [hb, one_mul, mul_one]
  have he' := congrArg (fun x : M => (↑b.val : M) * x * (↑b.val⁻¹ : M)) he
  simpa only [hcancel] using he'

omit [Fintype I] [DecidableEq I] in
private theorem commute_conjugate (b : Mˣ) {x z : M} (h : Commute x z) :
    Commute ((↑b⁻¹ : M) * x * b) ((↑b⁻¹ : M) * z * b) := by
  change (↑b⁻¹ * x * b) * (↑b⁻¹ * z * b) = (↑b⁻¹ * z * b) * (↑b⁻¹ * x * b)
  have hmul (a c : M) : (↑b⁻¹ * a * b) * (↑b⁻¹ * c * b) = ↑b⁻¹ * (a * c) * b := by
    calc
      _ = ↑b⁻¹ * a * ((b : M) * ↑b⁻¹) * c * b := by simp only [mul_assoc]
      _ = _ := by rw [b.mul_inv, mul_one, mul_assoc (↑b⁻¹ : M) a c]
  rw [hmul x z, hmul z x, h.eq]

/-- An injective parametrization of Cartan directions that commute with a
regular element gives a basis of the centralizer after conjugation. -/
theorem exists_harrisConjugateCartanTangentEquiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (g t : G) (U : E →ₗ[ℝ] S) (hU : Function.Injective U)
    (hdim : Module.finrank ℝ E = Fintype.card I * n) (hm : ∀ δ, Commute (v t) (U δ : M)) :
    let y := g⁻¹ * t * g
    (∀ j, IsRegularSemisimple (harrisUnitaryComponentUnit y⁻¹ j)) →
    ∃ j : E ≃ₗ[ℝ] (harrisUnitaryAdjointDefect y⁻¹).ker, ∀ δ,
      harrisLieAdInv n I d (g * y) (U δ) = (j δ : S) := by
  intro y hy
  let b := g * y
  let T := (harrisLieAdInv n I d b).comp U
  have hyb : y⁻¹ = b⁻¹ * t⁻¹ * b := by
    dsimp only [y, b]
    group
  have hT (δ : E) : T δ ∈ (harrisUnitaryAdjointDefect y⁻¹).ker := by
    apply adjointDefect_ker_of_commute
    rw [hyb]
    change Commute ((↑b.val⁻¹ : M) * v t⁻¹ * b.val) (T δ : M)
    change Commute ((↑b.val⁻¹ : M) * v t⁻¹ * b.val) (harrisLieAdInv n I d b (U δ) : M)
    rw [harrisLieAdInv_apply]
    exact commute_conjugate b.val (Commute.units_inv_left (hm δ))
  let P := T.codRestrict (harrisUnitaryAdjointDefect y⁻¹).ker hT
  have hinj : Function.Injective P := fun _ _ heq =>
    hU (harrisLieAdInv_injective b (congrArg Subtype.val heq))
  have hdim' : Module.finrank ℝ E = Module.finrank ℝ (harrisUnitaryAdjointDefect y⁻¹).ker :=
    hdim.trans (harrisCartanTangentRank y⁻¹ hy).symm
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq P hinj hdim', fun _ => rfl⟩

end Langlands.Shimura
