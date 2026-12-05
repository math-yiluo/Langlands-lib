import Langlands.Shimura.Satake.ChartValuation

/-! # Weyl group elements as points of the level

For an unramified chart `c`, an element `s` of the relative Weyl group `localWeylGroup E K p n`
(permutations `s_w` of the positions at each place with `s_{w̄}(rev k) = rev(s_w k)`) gives the
point `weylPoint c s` of the level whose coordinate at `w` is the permutation matrix of `s_w`
(`e_j ↦ e_{s_w j}`) and whose multiplier is `1`. This is a homomorphism
`localWeylGroup E K p n →* G(ℚ_p)` with values in the level, and conjugation by `weylPoint c s`
acts on the points `λ(p)` through the action `weylAct` of the Weyl group on cocharacters
(`weylPoint_conj_cocharPoint`). The file also makes `weylAct` a `DistribMulAction`.
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
open scoped NumberField TensorProduct Valued WithZero

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Langlands.Shimura.KottwitzUnramified.Satake

open Langlands.Global.AdelicFunctoriality

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

local notation "Places" => FinitePlacesAbove K p
local notation "ChartMatrices" => MatrixProduct K p n
local notation "conjPlace" => placeConj (E := E) p

section Action

variable (E K p n) in
/-- The Weyl group acts on the cocharacter lattice by permuting positions. -/
instance weylDistribMulAction :
    DistribMulAction (localWeylGroup E K p n) (localCocharacters E K p n) where
  smul := weylAct
  one_smul := weylAct_one
  mul_smul := weylAct_mul
  smul_zero _ := Subtype.ext rfl
  smul_add _ _ _ := Subtype.ext rfl

theorem weyl_smul_def (s : localWeylGroup E K p n) (m : localCocharacters E K p n) :
    s • m = weylAct s m := rfl

theorem weyl_smul_apply (s : localWeylGroup E K p n) (m : localCocharacters E K p n)
    (w : Places) (k : Fin n) : (s • m).1.1 w k = m.1.1 w ((s.1 w)⁻¹ k) := rfl

theorem weyl_smul_snd (s : localWeylGroup E K p n) (m : localCocharacters E K p n) :
    (s • m).1.2 = m.1.2 := rfl

variable (E K p n) in
instance : Finite (localWeylGroup E K p n) := inferInstance

end Action

section PermMatrix

variable (K p n) in
/-- The permutation matrices of a family of permutations: `e_j ↦ e_{s_w j}` at `w`. -/
def permMatrixProduct (s : Places → Equiv.Perm (Fin n)) : ChartMatrices :=
  fun w => Matrix.of fun i j => if i = s w j then (1 : w.1.adicCompletion K) else 0

theorem permMatrixProduct_apply (s : Places → Equiv.Perm (Fin n)) (w : Places) (i j : Fin n) :
    permMatrixProduct K p n s w i j = if i = s w j then (1 : w.1.adicCompletion K) else 0 :=
  rfl

theorem permMatrixProduct_mul (s t : Places → Equiv.Perm (Fin n)) :
    permMatrixProduct K p n (s * t) = permMatrixProduct K p n s * permMatrixProduct K p n t := by
  funext w
  apply Matrix.ext
  intro i j
  show (if i = s w (t w j) then (1 : w.1.adicCompletion K) else 0) =
    ∑ l, (if i = s w l then (1 : w.1.adicCompletion K) else 0) *
      (if l = t w j then (1 : w.1.adicCompletion K) else 0)
  rw [Finset.sum_eq_single (t w j)]
  · rw [ite_eq_left (rfl : t w j = t w j), mul_one]
  · intro b _ hb
    rw [ite_eq_right hb, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem permMatrixProduct_one : permMatrixProduct K p n 1 = 1 := by
  funext w
  apply Matrix.ext
  intro i j
  rw [permMatrixProduct_apply, Pi.one_apply, Pi.one_apply, Equiv.Perm.one_apply,
    Matrix.one_apply]

theorem permMatrixProduct_integral (s : Places → Equiv.Perm (Fin n)) :
    permMatrixProduct K p n s ∈ integralMatrices K p n := by
  intro w i j
  rw [permMatrixProduct_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

variable (K p n) in
/-- The permutation matrices as a unit. -/
def permUnit (s : Places → Equiv.Perm (Fin n)) : ChartMatricesˣ where
  val := permMatrixProduct K p n s
  inv := permMatrixProduct K p n s⁻¹
  val_inv := by rw [← permMatrixProduct_mul, mul_inv_cancel, permMatrixProduct_one]
  inv_val := by rw [← permMatrixProduct_mul, inv_mul_cancel, permMatrixProduct_one]

theorem permUnit_mul (s t : Places → Equiv.Perm (Fin n)) :
    permUnit K p n (s * t) = permUnit K p n s * permUnit K p n t :=
  Units.ext (permMatrixProduct_mul s t)

/-- Conjugating a diagonal matrix product by permutation matrices permutes the entries. -/
theorem permMatrixProduct_mul_diagonal (s : Places → Equiv.Perm (Fin n))
    (d : ∀ w : Places, Fin n → w.1.adicCompletion K) :
    permMatrixProduct K p n s * (fun w => Matrix.diagonal (d w)) =
      (fun w => Matrix.diagonal fun k => d w ((s w)⁻¹ k)) * permMatrixProduct K p n s := by
  funext w
  apply Matrix.ext
  intro i j
  simp only [Pi.mul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, permMatrixProduct_apply]
  by_cases h : i = s w j
  · subst h
    simp
  · simp [h]

end PermMatrix

variable (c : UnramifiedChart σ p n)

local notation "θ" => transportedInvolution σ c.charts

section WeylPoint

theorem transportedInvolution_permMatrixProduct (s : localWeylGroup E K p n) :
    θ (permMatrixProduct K p n s.1) = permMatrixProduct K p n s⁻¹.1 := by
  have hs : ∀ w k, s.1 (conjPlace w) (Fin.rev k) = Fin.rev (s.1 w k) := s.2
  funext w
  apply Matrix.ext
  intro k l
  rw [c.involution_eq, permMatrixProduct_apply, permMatrixProduct_apply, hs]
  simp only [Fin.rev_inj]
  rw [apply_ite (c.conj w), map_one, map_zero]
  have hinv : (s⁻¹).1 w = (s.1 w)⁻¹ := rfl
  rw [hinv]
  by_cases h : l = s.1 w k
  · have h' : k = (s.1 w)⁻¹ l := by
      rw [h]
      simp
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ k = (s.1 w)⁻¹ l := fun e => h (by rw [e]; simp)
    rw [ite_eq_right h, ite_eq_right h']

theorem permUnit_similitude (s : localWeylGroup E K p n) :
    ((permUnit K p n s.1 : ChartMatricesˣ) : ChartMatrices) *
        θ ((permUnit K p n s.1 : ChartMatricesˣ) : ChartMatrices) =
      chartEquiv c.charts (algebraMap (p.adicCompletion ℚ) (p.adicCompletion ℚ ⊗[ℚ] A)
        ((1 : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ)) := by
  change permMatrixProduct K p n s.1 * θ (permMatrixProduct K p n s.1) = _
  rw [transportedInvolution_permMatrixProduct, ← permMatrixProduct_mul]
  have h1 : s.1 * (s⁻¹).1 = 1 := by
    rw [← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one]
  rw [h1, permMatrixProduct_one, Units.val_one, map_one, map_one]

/-- The point of a Weyl group element, before bundling as a homomorphism. -/
def weylPointFun (s : localWeylGroup E K p n) : LocalPoints σ p :=
  mkPoint (σ := σ) c.charts (permUnit K p n s.1) 1 (permUnit_similitude c s)

theorem pointUnit_weylPointFun (s : localWeylGroup E K p n) :
    pointUnit c.charts (weylPointFun c s) = permUnit K p n s.1 :=
  pointUnit_mkPoint _ _ _ _

/-- **Weyl group elements as points**: permutation matrices with multiplier `1`. -/
def weylPoint : localWeylGroup E K p n →* LocalPoints σ p where
  toFun := weylPointFun c
  map_one' := by
    apply points_ext c.charts
    · rw [pointUnit_weylPointFun, map_one]
      exact permMatrixProduct_one
    · rfl
  map_mul' s t := by
    apply points_ext c.charts
    · rw [pointUnit_weylPointFun, map_mul, Units.val_mul, pointUnit_weylPointFun,
        pointUnit_weylPointFun, Subgroup.coe_mul, permUnit_mul, Units.val_mul]
    · change (1 : (p.adicCompletion ℚ)ˣ) = 1 * 1
      rw [mul_one]

theorem pointUnit_weylPoint (s : localWeylGroup E K p n) :
    (pointUnit c.charts (weylPoint c s) : ChartMatrices) = permMatrixProduct K p n s.1 := by
  change (pointUnit c.charts (weylPointFun c s) : ChartMatrices) = _
  rw [pointUnit_weylPointFun]
  rfl

theorem weylPoint_multiplier (s : localWeylGroup E K p n) : (weylPoint c s).1.2 = 1 := rfl

theorem weylPoint_mem_level (s : localWeylGroup E K p n) : weylPoint c s ∈ c.level := by
  rw [UnramifiedChart.mem_level]
  refine ⟨?_, ?_⟩
  · rw [pointUnit_weylPoint]
    exact permMatrixProduct_integral _
  · change ((pointUnit c.charts (weylPointFun c s))⁻¹ : ChartMatricesˣ).val ∈ _
    rw [pointUnit_weylPointFun]
    exact permMatrixProduct_integral _

/-- Conjugation by a Weyl point acts on `λ(p)` through the Weyl group action. -/
theorem weylPoint_conj_cocharPoint (s : localWeylGroup E K p n)
    (m : localCocharacters E K p n) :
    weylPoint c s * (c.cocharPoint m : LocalPoints σ p) * (weylPoint c s)⁻¹ =
      (c.cocharPoint (s • m) : LocalPoints σ p) := by
  apply points_ext c.charts
  · rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, c.pointUnit_cocharPoint,
      c.pointUnit_cocharPoint]
    have hP : (pointUnit c.charts (weylPoint c s) : ChartMatricesˣ) = permUnit K p n s.1 := by
      change pointUnit c.charts (weylPointFun c s) = _
      exact pointUnit_weylPointFun c s
    rw [hP]
    change permMatrixProduct K p n s.1 * (fun w => Matrix.diagonal fun k =>
        ((primeUnit p w ^ m.1.1 w k : (w.1.adicCompletion K)ˣ) : w.1.adicCompletion K)) *
        permMatrixProduct K p n s.1⁻¹ =
      fun w => Matrix.diagonal fun k =>
        ((primeUnit p w ^ (s • m).1.1 w k : (w.1.adicCompletion K)ˣ) : w.1.adicCompletion K)
    rw [permMatrixProduct_mul_diagonal, mul_assoc, ← permMatrixProduct_mul, mul_inv_cancel,
      permMatrixProduct_one, mul_one]
    rfl
  · change (1 : (p.adicCompletion ℚ)ˣ) * rationalPrimeUnit p ^ m.1.2 * 1⁻¹ =
      rationalPrimeUnit p ^ (s • m).1.2
    rw [weyl_smul_snd, inv_one, mul_one, one_mul]

end WeylPoint

end Langlands.Shimura.KottwitzUnramified.Satake
