import Langlands.Covering.KazhdanPatterson.KPSphericalParameter
import Langlands.Covering.KazhdanPatterson.KPSphericalTransferCriterion
import Langlands.Group.GL.PositiveIntertwiningSpherical

/-! # A rank-one recursion criterion for spherical transfer -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverSphericalModel

open GeneralLinear GeneralLinear.PositiveSpherical GeneralLinear.IntegralReduction
  Conductor Multiplicative Filter _root_.Topology

variable {m : ℕ}
local notation "B" => Multiplicative (Fin (m + 1) → ℤ)
local notation "X" => Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ
local notation "W" => Equiv.Perm (Fin (m+1))

/-- A one-parameter family of lattice characters trivial on the scalar lattice. -/
def rootPerturb (i j : Fin (m+1)) (t : ℝ) : X where
  toFun b := Units.mk0 (Real.exp (t * ((toAdd b i : ℝ) - toAdd b j)) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  map_one' := by apply Units.ext; simp
  map_mul' a b := by
    apply Units.ext
    simp only [Units.val_mk0, Units.val_mul, toAdd_mul, Pi.add_apply, Int.cast_add]
    rw [add_sub_add_comm, mul_add, Real.exp_add, Complex.ofReal_mul]

lemma rootPerturb_scalar (i j : Fin (m+1)) (t : ℝ) : rootPerturb i j t (ofAdd 1) = 1 := by
  apply Units.ext
  simp [rootPerturb]

lemma rootPerturb_zero (i j : Fin (m+1)) : rootPerturb i j 0 = 1 := by
  ext b
  simp [rootPerturb]

lemma rootPerturb_ne {i j : Fin (m+1)} (h : i ≠ j) {t : ℝ} (ht : 0 < t) :
    rootPerturb i j t (latticeRoot i j) ≠ 1 := by
  intro he
  have hu := congrArg (fun u : ℂˣ => (u : ℂ)) he
  simp [-Complex.ofReal_exp, rootPerturb, latticeRoot, h, h.symm] at hu
  exact ht.ne' hu

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E C E' C' : Type*} [Group E] [Group C] [Group E'] [Group C']
  (M : CoverSphericalModel (ValuativeRel.valuation F) m E C)
  (N : CoverSphericalModel (ValuativeRel.valuation F) m E' C')
  (b : SphericalDominantExponents m)
  (U : Subgroup (integralSubgroup (ValuativeRel.valuation F).integer m)) [U.FiniteIndex]
local notation "v" => ValuativeRel.valuation F
local notation "q" => (LocalField.residueCardinality F : ℂ)
local notation "P" => MonoidHom.ker (reduction (Valuation.integer (ValuativeRel.valuation F)) m)

/-- Normalized permutation average as a function of the spectral parameter. -/
def permAverage (z : X) (w : W) : ℂ :=
  M.congruenceAverage b (z * M.latticeModulus) U (integralPerm v w)

lemma continuous_permAverage (z : X) (w : W) (i j : Fin (m+1)) :
    Continuous (fun t : ℝ => M.permAverage b U (z * rootPerturb i j t) w) := by
  classical
  let : Fintype (P ⧸ Subgroup.subgroupOf U P) := Fintype.ofFinite _
  simp only [permAverage, congruenceAverage, sphericalFiniteAverage, LinearMap.coe_mk,
    AddHom.coe_mk, finsum_eq_sum_of_fintype, cartanIntegrand]
  apply continuous_const.mul
  apply continuous_finsetSum
  intro x _
  apply Continuous.div_const
  unfold sphericalVector
  split
  · simp only [MonoidHom.mul_apply, Units.val_mul, rootPerturb, MonoidHom.coe_mk,
      OneHom.coe_mk, Units.val_mk0]
    fun_prop
  · exact continuous_const

lemma permAverage_eq_of_root_ne (z : X) (w : W) (hz : z (ofAdd 1) = M.χ M.tC)
    {i j : Fin (m+1)} (hij : i ≠ j)
    (h : ∀ a : X, a (ofAdd 1) = M.χ M.tC → a (latticeRoot i j) ≠ 1 →
      N.permAverage b U a w = M.permAverage b U a w) :
    N.permAverage b U z w = M.permAverage b U z w := by
  by_cases hx : z (latticeRoot i j) = 1
  · have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), N.permAverage b U (z * rootPerturb i j t) w =
        M.permAverage b U (z * rootPerturb i j t) w := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      apply h
      · rw [MonoidHom.mul_apply, rootPerturb_scalar, mul_one, hz]
      · rw [MonoidHom.mul_apply, hx, one_mul]
        exact rootPerturb_ne hij ht
    have hl := tendsto_nhds_unique_of_eventuallyEq
      ((N.continuous_permAverage b U z w i j).continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
      ((M.continuous_permAverage b U z w i j).continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto he
    have heq : z * rootPerturb i j 0 = z := by
      ext b
      simp [MonoidHom.mul_apply, rootPerturb_zero]
    rw [heq] at hl
    exact hl
  · exact h z hz hx

/-- The simple reflection recursion with the factor `1 - X` left on the longer term. -/
def HasSphericalRecursion : Prop :=
  ∀ (b : SphericalDominantExponents m) (U : Subgroup (integralSubgroup (ValuativeRel.valuation F).integer m))
    [U.FiniteIndex] [U.Normal], U ≤ M.cartanStabilizer b →
    ∀ (i j : Fin (m+1)), i.val + 1 = j.val → ∀ w : W, w⁻¹ i < w⁻¹ j →
    ∀ z : X, z (ofAdd 1) = M.χ M.tC →
      q⁻¹ * (1 - (z (latticeRoot i j) : ℂ)) * M.permAverage b U z (simpleReflection i j * w) +
        (1 - q⁻¹) * M.permAverage b U z w =
        (1 - q⁻¹ * (z (latticeRoot i j) : ℂ)) * M.permAverage b U (z.comp (latticeSwap i j)) w

variable (hM : M.HasSphericalRecursion) (hN : N.HasSphericalRecursion)
  (hC : M.χ M.tC = N.χ N.tC)

include hM hN hC in
lemma permAverage_step [U.Normal] (hu : U ≤ M.cartanStabilizer b) (hu' : U ≤ N.cartanStabilizer b)
    {i j : Fin (m+1)} (hij : i.val + 1 = j.val) (w : W) (hw : w⁻¹ i < w⁻¹ j)
    (ih : ∀ z : X, z (ofAdd 1) = M.χ M.tC → N.permAverage b U z w = M.permAverage b U z w)
    (z : X) (hz : z (ofAdd 1) = M.χ M.tC) :
    N.permAverage b U z (simpleReflection i j * w) = M.permAverage b U z (simpleReflection i j * w) := by
  apply M.permAverage_eq_of_root_ne N b U z _ hz (i := i) (j := j) (by omega)
  intro a ha hx
  have hn := hN b U hu' i j hij w hw a (ha.trans hC)
  have hs : (a.comp (latticeSwap i j)) (ofAdd 1) = M.χ M.tC := ha
  rw [ih a ha, ih _ hs, ← hM b U hu i j hij w hw a ha] at hn
  have hq : q ≠ 0 := by
    have hp : (0 : ℝ) < LocalField.residueCardinality F := IwasawaCartan.residueCardinality_pos
    exact_mod_cast (show LocalField.residueCardinality F ≠ 0 by exact_mod_cast hp.ne')
  exact mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hq) (sub_ne_zero.mpr
    (fun h => hx (Units.ext h.symm)))) (add_right_cancel hn)

include hM hN hC in
theorem permAverage_eq_of_recursion [U.Normal] (hu : U ≤ M.cartanStabilizer b)
    (hu' : U ≤ N.cartanStabilizer b) (ho : FML.ord F (M.ϖ : F) = 1)
    (ho' : FML.ord F (N.ϖ : F) = 1) (w : W) (z : X) (hz : z (ofAdd 1) = M.χ M.tC) :
    N.permAverage b U z w = M.permAverage b U z w := by
  by_cases hw : w = 1
  · have he : integralPerm v (1 : W) = 1 := Subtype.ext (map_one (permutation _ _))
    rw [hw, permAverage, permAverage, he, N.congruenceAverage_one_mul_modulus ho' b z (hz.trans hC),
      M.congruenceAverage_one_mul_modulus ho b z hz]
  obtain ⟨i, j, hij, hd⟩ := PositiveSpherical.exists_descent (inv_ne_one.mpr hw)
  let u := simpleReflection i j * w
  have huinv : u⁻¹ = w⁻¹ * simpleReflection i j := by
    unfold u
    rw [mul_inv_rev, simpleReflection, Equiv.swap_inv]
  have hlt : permutationInversionCount (m+1) u⁻¹ < permutationInversionCount (m+1) w⁻¹ := by
    rw [huinv, ← permutationInversionCount_mul_simpleReflection hij hd]
    exact Nat.lt_succ_self _
  have hdu : u⁻¹ i < u⁻¹ j := by simpa [huinv, simpleReflection] using hd
  have he : simpleReflection i j * u = w := by
    unfold u
    rw [← mul_assoc, simpleReflection_mul_self, one_mul]
  rw [← he]
  apply M.permAverage_step N b U hM hN hC hu hu' hij u hdu _ z hz
  exact fun a ha => permAverage_eq_of_recursion hu hu' ho ho' u a ha
termination_by permutationInversionCount (m+1) w⁻¹

include hM hN hC in
theorem comparison_of_recursion [TopologicalSpace E'] [IsTopologicalGroup E']
    (hn : M.n = 1) (hπ : N.ϖ = M.ϖ) (ho : FML.ord F (M.ϖ : F) = 1)
    (hc : IsCompact (N.κ.range : Set E')) (hop : IsOpen (N.κ.range : Set E')) :
    IsCartanEigenvalueComparison M N := by
  intro ω hω
  let z := ω / M.latticeModulus
  have hz : z (ofAdd 1) = M.χ M.tC := by
    simp only [z, MonoidHom.div_apply, latticeModulus_one, div_one, hω]
  have he : z * M.latticeModulus = ω := by
    apply MonoidHom.ext
    intro a
    rw [MonoidHom.mul_apply, show z a = ω a / M.latticeModulus a from rfl, div_mul_cancel]
  have hη : (z * N.latticeModulus) (ofAdd 1) = N.χ N.tC := by
    rw [MonoidHom.mul_apply, N.latticeModulus_one, mul_one, hz, hC]
  refine ⟨z * N.latticeModulus, hη, fun d => ?_⟩
  apply M.eigenvalue_eq_of_perm N d ω hω hn hπ ho hc hop _ hη
  intro V _ _ hV w
  have hs := M.permAverage_eq_of_recursion N d V hM hN hC
    (hV.trans (M.cartanStabilizer_le N d hn hπ)) hV ho (by rwa [hπ]) w z hz
  unfold permAverage at hs
  rwa [he] at hs

end Langlands.KazhdanPatterson.CoverSphericalModel
