import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficients
import Langlands.Representation.NormalizedIntertwining.Archimedean.Adjoint
import Mathlib.MeasureTheory.Integral.Pi
import Langlands.Representation.RankinSelberg.LastRowCompactOrbitProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointAnalytic

/-!
# Orbit functionals on a block Levi subgroup

Products over the blocks of the block orbit functionals of `BlockMatrixCoefficients`, tensor
data representing the forms `H₀ = ⊗ h_i` on the tensor products of `K`-finite functions, and the
coefficient pairing of right Levi translates of such functions. See the paired Markdown.
-/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

local instance unitaryBorelLO {n : ℕ} : MeasurableSpace (unitaryCompact F n) := borel _

variable (B F) in
/-- A family of orbit data, one for each block of `B`: for block `i`, a finitely supported
family of continuous functions on `K_i = unitaryCompact F (B.size i)` indexed by the points of
`GL_{N_i}(F)`. -/
abbrev LeviOrbitFamily :=
  ∀ i : Fin B.length,
    Langlands.GeneralLinear (B.size i) F →₀ C(unitaryCompact F (B.size i), ℂ)

/-- The orbit functional on functions on the block Levi attached to a family of block orbit
data: `Φ ↦ ∑_y ∫_{∏ K_i} (∏_i θ_i(y_i)(k_i)) Φ(y k) dk`, the sum over the points `y` of the
product of the supports. -/
def leviOrbitFunctional (μK : ∀ i, Measure (unitaryCompact F (B.size i)))
    (θ : LeviOrbitFamily F B) (Φ : B.Levi F → ℂ) : ℂ :=
  ∑ y ∈ Fintype.piFinset (fun i => (θ i).support),
    ∫ k, (∏ i, θ i (y i) (k i)) * Φ (fun i => y i * ((k i : unitaryCompact F (B.size i)) :
      Langlands.GeneralLinear (B.size i) F)) ∂(Measure.pi μK)

theorem orbitFunctional_eq_sum {n : ℕ} (μK : Measure (unitaryCompact F n))
    (θ : Langlands.GeneralLinear n F →₀ C(unitaryCompact F n, ℂ))
    (φ : Langlands.GeneralLinear n F → ℂ) :
    orbitFunctional μK θ φ = ∑ y ∈ θ.support, ∫ k, θ y k * φ (y * (k : Langlands.GeneralLinear n F)) ∂μK :=
  rfl

/-- **Orbit functionals of products.** The Levi orbit functional of a product of block functions
is the product of the block orbit functionals. -/
theorem leviOrbitFunctional_prod (μK : ∀ i, Measure (unitaryCompact F (B.size i)))
    [∀ i, SigmaFinite (μK i)] (θ : LeviOrbitFamily F B)
    (φ : ∀ i, Langlands.GeneralLinear (B.size i) F → ℂ) :
    leviOrbitFunctional μK θ (fun m => ∏ i, φ i (m i)) =
      ∏ i, orbitFunctional (μK i) (θ i) (φ i) := by
  simp only [orbitFunctional_eq_sum, leviOrbitFunctional]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← integral_fintype_prod_eq_prod (fun i (k : unitaryCompact F (B.size i)) =>
    θ i (y i) k * φ i (y i * (k : Langlands.GeneralLinear (B.size i) F)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp only [Finset.prod_mul_distrib]


local instance unitaryBorelSpaceLO {n : ℕ} : BorelSpace (unitaryCompact F n) := ⟨rfl⟩
local instance matrixSecondCountableLO {n : ℕ} :
    SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
local instance glSecondCountableLO {n : ℕ} :
    SecondCountableTopology (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).isInducing.secondCountableTopology
local instance unitarySecondCountableLO {n : ℕ} : SecondCountableTopology (unitaryCompact F n) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance unitaryCompactSpaceLO {n : ℕ} : CompactSpace (unitaryCompact F n) :=
  compactSpace_unitaryCompact_rclike n

/-- Right translation `φ ↦ φ(· x)` of functions on a group. -/
def rightShift {G : Type*} [Mul G] (x : G) (φ : G → ℂ) : G → ℂ := fun y => φ (y * x)

section Linear

variable (μK : ∀ i, Measure (unitaryCompact F (B.size i))) [∀ i, IsFiniteMeasure (μK i)]
  (θ : LeviOrbitFamily F B)

omit [∀ i, IsFiniteMeasure (μK i)] in
theorem continuous_leviOrbitIntegrand (y : B.Levi F) {Φ : B.Levi F → ℂ} (hΦ : Continuous Φ) :
    Continuous fun k : (∀ i, unitaryCompact F (B.size i)) =>
      (∏ i, θ i (y i) (k i)) * Φ (fun i => y i * ((k i : unitaryCompact F (B.size i)) :
        Langlands.GeneralLinear (B.size i) F)) := by
  refine (continuous_finsetProd _ fun i _ => (θ i (y i)).continuous.comp (continuous_apply i)).mul
    (hΦ.comp (continuous_pi fun i => continuous_const.mul
      (continuous_subtype_val.comp (continuous_apply i))))

theorem integrable_leviOrbitIntegrand (y : B.Levi F) {Φ : B.Levi F → ℂ} (hΦ : Continuous Φ) :
    Integrable (fun k : (∀ i, unitaryCompact F (B.size i)) =>
      (∏ i, θ i (y i) (k i)) * Φ (fun i => y i * ((k i : unitaryCompact F (B.size i)) :
        Langlands.GeneralLinear (B.size i) F))) (Measure.pi μK) :=
  (continuous_leviOrbitIntegrand θ y hΦ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem leviOrbitFunctional_add {Φ₁ Φ₂ : B.Levi F → ℂ} (h₁ : Continuous Φ₁) (h₂ : Continuous Φ₂) :
    leviOrbitFunctional μK θ (Φ₁ + Φ₂) =
      leviOrbitFunctional μK θ Φ₁ + leviOrbitFunctional μK θ Φ₂ := by
  simp only [leviOrbitFunctional, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← integral_add (integrable_leviOrbitIntegrand μK θ y h₁)
    (integrable_leviOrbitIntegrand μK θ y h₂)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp only [Pi.add_apply, mul_add]

omit [∀ i, IsFiniteMeasure (μK i)] in
theorem leviOrbitFunctional_smul (c : ℂ) (Φ : B.Levi F → ℂ) :
    leviOrbitFunctional μK θ (c • Φ) = c * leviOrbitFunctional μK θ Φ := by
  simp only [leviOrbitFunctional, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem leviOrbitFunctional_sum {ι : Type*} (s : Finset ι) (Φ : ι → B.Levi F → ℂ)
    (hΦ : ∀ a ∈ s, Continuous (Φ a)) :
    leviOrbitFunctional μK θ (∑ a ∈ s, Φ a) = ∑ a ∈ s, leviOrbitFunctional μK θ (Φ a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := leviOrbitFunctional_smul μK θ 0 0
    simp only [zero_smul, zero_mul] at h0
    simpa using h0
  | insert a s ha ih =>
    have hc : Continuous (∑ b ∈ s, Φ b) := by
      rw [show (∑ b ∈ s, Φ b) = fun x => ∑ b ∈ s, Φ b x from
        funext fun x => Finset.sum_apply x s Φ]
      exact continuous_finsetSum _ fun b hb => hΦ b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      leviOrbitFunctional_add μK θ (hΦ a (Finset.mem_insert_self a s)) hc,
      ih fun b hb => hΦ b (Finset.mem_insert_of_mem hb)]

end Linear

/-! ### Tensor data -/

section Tensor

variable (μK : ∀ i, Measure (unitaryCompact F (B.size i))) {π : Blocks F B}
  (h : ∀ i, InvariantPositiveForm (π i).gkRep)

/-- A term `c ⊗_i v_i` of a tensor decomposition, with block orbit data representing the forms
`h_i(v_i, ·)` on the `K`-finite functions of the blocks. -/
structure TensorTerm where
  /-- The coefficient. -/
  coeff : ℂ
  /-- The block vectors. -/
  vec : ∀ i, (π i).KFinite
  /-- The block orbit data. -/
  data : LeviOrbitFamily F B
  rep : ∀ i (w : (π i).KFinite), (h i).inner (vec i) w =
    orbitFunctional (μK i) (data i) (w : Langlands.GeneralLinear (B.size i) F → ℂ)

/-- A finite tensor decomposition with orbit data. -/
structure TensorDatum where
  /-- The index type of the terms. -/
  ι : Type
  [fin : Fintype ι]
  /-- The terms. -/
  term : ι → TensorTerm μK h

attribute [instance] TensorDatum.fin

variable {μK h}

/-- The function `∑_a c_a ⊗_i v_{a,i}` on the block Levi represented by a tensor datum. -/
def TensorDatum.toFun (D : TensorDatum μK h) : B.Levi F → ℂ :=
  ∑ a, (D.term a).coeff • kFiniteProduct π (D.term a).vec

/-- The functional `Φ ↦ ∑_a conj(c_a) Λ_{θ_a}(Φ)` of a tensor datum. -/
def TensorDatum.eval (D : TensorDatum μK h) (Φ : B.Levi F → ℂ) : ℂ :=
  ∑ a, starRingEnd ℂ (D.term a).coeff * leviOrbitFunctional μK (D.term a).data Φ

theorem continuous_kFinite {n : ℕ} {b : Block F n} (v : b.KFinite) :
    Continuous (v : Langlands.GeneralLinear n F → ℂ) :=
  (b.smooth v v.property.1).continuous

theorem continuous_kFiniteProduct (v : ∀ i, (π i).KFinite) : Continuous (kFiniteProduct π v) :=
  continuous_finsetProd _ fun i _ => (continuous_kFinite (v i)).comp (continuous_apply i)

theorem continuous_of_mem_kFiniteLeviProduct {φ : B.Levi F → ℂ}
    (hφ : φ ∈ kFiniteLeviProduct π) : Continuous φ := by
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact continuous_kFiniteProduct v
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.const_smul c

theorem leviOrbitFunctional_zero (θ : LeviOrbitFamily F B) : leviOrbitFunctional μK θ 0 = 0 := by
  have h0 := leviOrbitFunctional_smul μK θ 0 0
  simpa using h0

/-- **Tensor data represent the form.** If `H(⊗ v_i, ⊗ w_i) = ∏_i h_i(v_i, w_i)`, then on the
algebraic tensor product of the `K`-finite functions `H(D, ·)` is the functional of the tensor
datum `D`. -/
theorem TensorDatum.apply_eq_eval [∀ i, IsFiniteMeasure (μK i)] [∀ i, SigmaFinite (μK i)]
    (H : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ)
    (hH : ∀ v w : ∀ i, (π i).KFinite,
      H (kFiniteProduct π v) (kFiniteProduct π w) = ∏ i, (h i).inner (v i) (w i))
    (D : TensorDatum μK h) {ψ : B.Levi F → ℂ} (hψ : ψ ∈ kFiniteLeviProduct π) :
    H D.toFun ψ = D.eval ψ := by
  have key : ∀ t : TensorTerm μK h,
      H (kFiniteProduct π t.vec) ψ = leviOrbitFunctional μK t.data ψ := by
    intro t
    induction hψ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      rw [hH]
      change _ = leviOrbitFunctional μK t.data
        (fun m => ∏ i, (w i : Langlands.GeneralLinear (B.size i) F → ℂ) (m i))
      rw [leviOrbitFunctional_prod]
      exact Finset.prod_congr rfl fun i _ => t.rep i (w i)
    | zero => rw [map_zero, leviOrbitFunctional_zero]
    | add x y hx hy ihx ihy =>
      rw [map_add, leviOrbitFunctional_add μK t.data (continuous_of_mem_kFiniteLeviProduct hx)
        (continuous_of_mem_kFiniteLeviProduct hy), ihx, ihy]
    | smul c x _ ih =>
      rw [map_smul, leviOrbitFunctional_smul, ih, smul_eq_mul]
  unfold TensorDatum.toFun TensorDatum.eval
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, key, smul_eq_mul]

/-- Every function of the algebraic tensor product of the `K`-finite functions has a tensor
datum, given block orbit data representing the block forms. -/
theorem exists_tensorDatum
    (hi : ∀ i (u : (π i).KFinite), ∃ θ, ∀ w : (π i).KFinite, (h i).inner u w =
      orbitFunctional (μK i) θ (w : Langlands.GeneralLinear (B.size i) F → ℂ))
    {u : B.Levi F → ℂ} (hu : u ∈ kFiniteLeviProduct π) :
    ∃ D : TensorDatum μK h, D.toFun = u := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    let θ : LeviOrbitFamily F B := fun i => (hi i (v i)).choose
    refine ⟨⟨Unit, fun _ => ⟨1, v, θ, fun i w => (hi i (v i)).choose_spec w⟩⟩, ?_⟩
    simp [TensorDatum.toFun]
  | zero =>
    refine ⟨⟨Empty, Empty.elim⟩, ?_⟩
    simp [TensorDatum.toFun]
  | add x y _ _ hx hy =>
    obtain ⟨D₁, rfl⟩ := hx
    obtain ⟨D₂, rfl⟩ := hy
    refine ⟨⟨D₁.ι ⊕ D₂.ι, Sum.elim D₁.term D₂.term⟩, ?_⟩
    simp [TensorDatum.toFun, Fintype.sum_sum_type]
  | smul c x _ hx =>
    obtain ⟨D, rfl⟩ := hx
    refine ⟨⟨D.ι, fun a => ⟨c * (D.term a).coeff, (D.term a).vec, (D.term a).data,
      (D.term a).rep⟩⟩, ?_⟩
    simp [TensorDatum.toFun, Finset.smul_sum, smul_smul]

theorem rightShift_kFiniteProduct (v : ∀ i, (π i).KFinite) (x : B.Levi F) :
    rightShift x (kFiniteProduct π v) =
      fun m => ∏ i, rightShift (x i) (v i : Langlands.GeneralLinear (B.size i) F → ℂ) (m i) :=
  rfl

theorem continuous_rightShift_kFiniteProduct (v : ∀ i, (π i).KFinite) (x : B.Levi F) :
    Continuous (rightShift x (kFiniteProduct π v)) :=
  (continuous_kFiniteProduct v).comp (continuous_id.mul continuous_const)

/-- The functional of a tensor datum on the right translate of the function of another one, as
a double sum of products of block orbit functionals. -/
theorem TensorDatum.eval_rightShift [∀ i, IsFiniteMeasure (μK i)] [∀ i, SigmaFinite (μK i)]
    (D E : TensorDatum μK h) (x : B.Levi F) :
    D.eval (rightShift x E.toFun) = ∑ a, ∑ b, starRingEnd ℂ (D.term a).coeff * (E.term b).coeff *
      ∏ i, orbitFunctional (μK i) ((D.term a).data i)
        (rightShift (x i) ((E.term b).vec i : Langlands.GeneralLinear (B.size i) F → ℂ)) := by
  have hsum : rightShift x E.toFun =
      ∑ b, (E.term b).coeff • rightShift x (kFiniteProduct π (E.term b).vec) := by
    funext m
    simp [rightShift, TensorDatum.toFun, Finset.sum_apply]
  unfold TensorDatum.eval
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hsum, leviOrbitFunctional_sum μK _ _ _ fun b _ =>
    (continuous_rightShift_kFiniteProduct _ x).const_smul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [leviOrbitFunctional_smul, rightShift_kFiniteProduct, leviOrbitFunctional_prod]
  ring

/-- **Hermitian symmetry of the coefficients** of tensor data, from the symmetry (ii) of the
block coefficients. -/
theorem TensorDatum.eval_rightShift_symm [∀ i, IsFiniteMeasure (μK i)] [∀ i, SigmaFinite (μK i)]
    (hii : ∀ i (u v : (π i).KFinite)
      (θu θv : Langlands.GeneralLinear (B.size i) F →₀ C(unitaryCompact F (B.size i), ℂ)),
      (∀ w : (π i).KFinite, (h i).inner u w =
        orbitFunctional (μK i) θu (w : Langlands.GeneralLinear (B.size i) F → ℂ)) →
      (∀ w : (π i).KFinite, (h i).inner v w =
        orbitFunctional (μK i) θv (w : Langlands.GeneralLinear (B.size i) F → ℂ)) →
      ∀ x, orbitFunctional (μK i) θu (fun y => (v : Langlands.GeneralLinear (B.size i) F → ℂ)
          (y * x)) =
        starRingEnd ℂ (orbitFunctional (μK i) θv
          (fun y => (u : Langlands.GeneralLinear (B.size i) F → ℂ) (y * x⁻¹))))
    (D E : TensorDatum μK h) (x : B.Levi F) :
    D.eval (rightShift x E.toFun) = starRingEnd ℂ (E.eval (rightShift x⁻¹ D.toFun)) := by
  rw [TensorDatum.eval_rightShift, TensorDatum.eval_rightShift, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [map_mul, map_prod, Complex.conj_conj]
  rw [mul_comm ((E.term b).coeff) (starRingEnd ℂ (D.term a).coeff)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact hii i ((D.term a).vec i) ((E.term b).vec i) ((D.term a).data i) ((E.term b).data i)
    ((D.term a).rep i) ((E.term b).rep i) (x i)

/-- The bound `∑_a ∑_b |c_a| |d_b| ∏_i ‖v_{a,i}‖ ‖w_{b,i}‖` for the coefficients of two tensor
data, with the norms of the block forms. -/
def TensorDatum.bound (D E : TensorDatum μK h) : ℝ :=
  ∑ a, ∑ b, ‖(D.term a).coeff‖ * ‖(E.term b).coeff‖ *
    ∏ i, (Real.sqrt ((h i).inner ((D.term a).vec i) ((D.term a).vec i)).re *
      Real.sqrt ((h i).inner ((E.term b).vec i) ((E.term b).vec i)).re)

/-- **Bound of the coefficients** of tensor data, from the bound (iii) of the block
coefficients. -/
theorem TensorDatum.norm_eval_rightShift_le [∀ i, IsFiniteMeasure (μK i)]
    [∀ i, SigmaFinite (μK i)]
    (hiii : ∀ i (u v : (π i).KFinite)
      (θu : Langlands.GeneralLinear (B.size i) F →₀ C(unitaryCompact F (B.size i), ℂ)),
      (∀ w : (π i).KFinite, (h i).inner u w =
        orbitFunctional (μK i) θu (w : Langlands.GeneralLinear (B.size i) F → ℂ)) →
      ∀ x, ‖orbitFunctional (μK i) θu (fun y => (v : Langlands.GeneralLinear (B.size i) F → ℂ)
          (y * x))‖ ≤
        Real.sqrt ((h i).inner u u).re * Real.sqrt ((h i).inner v v).re)
    (D E : TensorDatum μK h) (x : B.Levi F) :
    ‖D.eval (rightShift x E.toFun)‖ ≤ D.bound E := by
  rw [TensorDatum.eval_rightShift]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_prod]
  gcongr with i
  exact hiii i ((D.term a).vec i) ((E.term b).vec i) ((D.term a).data i) ((D.term a).rep i) (x i)

theorem rightShift_rightShift {G : Type*} [Semigroup G] (a b : G) (φ : G → ℂ) :
    rightShift a (rightShift b φ) = rightShift (a * b) φ := by
  funext y
  simp [rightShift, mul_assoc]

theorem rightShift_smul {G : Type*} [Mul G] (a : G) (c : ℂ) (φ : G → ℂ) :
    rightShift a (c • φ) = c • rightShift a φ :=
  rfl

theorem rightShift_one {G : Type*} [MulOneClass G] (φ : G → ℂ) : rightShift (1 : G) φ = φ := by
  funext y
  simp [rightShift]

theorem TensorDatum.eval_smul (D : TensorDatum μK h) (c : ℂ) (Φ : B.Levi F → ℂ) :
    D.eval (c • Φ) = c * D.eval Φ := by
  simp only [TensorDatum.eval, leviOrbitFunctional_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The combination `∑_a c_a D_a` of finitely many tensor data. -/
def TensorDatum.combine {κ : Type} [Fintype κ] (c : κ → ℂ) (D : κ → TensorDatum μK h) :
    TensorDatum μK h where
  ι := Σ a, (D a).ι
  term p := ⟨c p.1 * ((D p.1).term p.2).coeff, ((D p.1).term p.2).vec,
    ((D p.1).term p.2).data, ((D p.1).term p.2).rep⟩

theorem TensorDatum.combine_toFun {κ : Type} [Fintype κ] (c : κ → ℂ) (D : κ → TensorDatum μK h) :
    (TensorDatum.combine c D).toFun = ∑ a, c a • (D a).toFun := by
  simp only [TensorDatum.toFun, TensorDatum.combine, Fintype.sum_sigma, Finset.smul_sum,
    smul_smul]

theorem TensorDatum.combine_eval {κ : Type} [Fintype κ] (c : κ → ℂ) (D : κ → TensorDatum μK h)
    (Φ : B.Levi F → ℂ) :
    (TensorDatum.combine c D).eval Φ = ∑ a, starRingEnd ℂ (c a) * (D a).eval Φ := by
  simp only [TensorDatum.eval, TensorDatum.combine, Fintype.sum_sigma, Finset.mul_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **Well-definedness of the coefficient pairing.** If `a = c R(x) u` and
`b = d₁ R(y₁) v₁ = d₂ R(y₂) v₂` for functions `u`, `v₁`, `v₂` with tensor data, then
`d₁ conj Λ_{v₁}(R(y₁⁻¹) a) = d₂ conj Λ_{v₂}(R(y₂⁻¹) a)`: both are `conj(c) Λ_u(R(x⁻¹) b)`. -/
theorem TensorDatum.pairing_eq [∀ i, IsFiniteMeasure (μK i)] [∀ i, SigmaFinite (μK i)]
    (hii : ∀ i (u v : (π i).KFinite)
      (θu θv : Langlands.GeneralLinear (B.size i) F →₀ C(unitaryCompact F (B.size i), ℂ)),
      (∀ w : (π i).KFinite, (h i).inner u w =
        orbitFunctional (μK i) θu (w : Langlands.GeneralLinear (B.size i) F → ℂ)) →
      (∀ w : (π i).KFinite, (h i).inner v w =
        orbitFunctional (μK i) θv (w : Langlands.GeneralLinear (B.size i) F → ℂ)) →
      ∀ x, orbitFunctional (μK i) θu (fun y => (v : Langlands.GeneralLinear (B.size i) F → ℂ)
          (y * x)) =
        starRingEnd ℂ (orbitFunctional (μK i) θv
          (fun y => (u : Langlands.GeneralLinear (B.size i) F → ℂ) (y * x⁻¹))))
    {a b : B.Levi F → ℂ} (Du : TensorDatum μK h) (c : ℂ) (x : B.Levi F)
    (ha : a = c • rightShift x Du.toFun)
    (Dv : TensorDatum μK h) (d : ℂ) (y : B.Levi F) (hb : b = d • rightShift y Dv.toFun) :
    d * starRingEnd ℂ (Dv.eval (rightShift y⁻¹ a)) =
      starRingEnd ℂ c * Du.eval (rightShift x⁻¹ b) := by
  rw [ha, hb, rightShift_smul, rightShift_smul, rightShift_rightShift, rightShift_rightShift,
    TensorDatum.eval_smul, TensorDatum.eval_smul, map_mul,
    TensorDatum.eval_rightShift_symm hii Du Dv (x⁻¹ * y), mul_inv_rev, inv_inv]
  ring

end Tensor

end Langlands.NormalizedIntertwining.Archimedean
