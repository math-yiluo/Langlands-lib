import Langlands.Global.SimilitudeRealCentralLieSplitting
import Langlands.Global.SimilitudeRealSliceHaar
import Langlands.Global.SimilitudeRealSpecialUnitaryChart
import Mathlib.LinearAlgebra.Basis.Prod

/-! # Central and special unitary exponential coordinates on the real slice -/

noncomputable section

open Function Langlands.LinearLieGroup Metric NormedSpace Set
open scoped Pointwise TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B]
  (σ : AlgebraInvolution ℚ B)

local notation "BR" => ℝ ⊗[ℚ] B
local notation "Z" => σ.realCentralSkew
local notation "S" => σ.rationalSpecialUnitaryLie.baseChange ℝ

private local instance : TopologicalSpace BR := moduleTopology ℝ BR
private local instance : IsModuleTopology ℝ BR := ⟨rfl⟩
private local instance : NormedRing BR := BaseChange.finiteAlgebraNormedRing ℝ BR
private local instance : NormedAlgebra ℝ BR := BaseChange.finiteAlgebraNormedAlgebra ℝ BR
private local instance : CompleteSpace BR := FiniteDimensional.complete ℝ BR

/-- The unitary exponential of a skew vector, viewed as a point of the real
similitude slice with multiplier one. -/
def realSliceExp (x : σ.realSkew) : σ.realSlice := by
  let u := expUnit BR (x : BR)
  have hx : σ.baseChange ℝ (x : BR) = -(x : BR) := x.property
  refine ⟨⟨(u, 1), ((σ.baseChange ℝ).mem_similitudes_iff _).mpr ?_⟩, ?_⟩
  · change exp (x : BR) * σ.baseChange ℝ (exp (x : BR)) = algebraMap ℝ BR 1
    rw [Langlands.RealReductive.involution_apply_exp, hx, _root_.map_one]
    exact u.val_inv
  · change (1 : ℝˣ) ^ 2 = 1
    simp

@[simp]
theorem realSliceUnit_realSliceExp (x : σ.realSkew) :
    σ.realSliceUnit (σ.realSliceExp x) = expUnit BR (x : BR) := rfl

section Exponential

variable [Nontrivial B]

theorem continuous_realSliceExp : Continuous σ.realSliceExp := by
  have h : σ.realSliceUnitsEquiv ∘ σ.realSliceExp =
      σ.isExpLieAlgebra_realSliceUnits.expG := by
    funext x
    apply Subtype.ext
    rw [Function.comp_apply, σ.coe_realSliceUnitsEquiv, σ.realSliceUnit_realSliceExp]
    rfl
  apply σ.realSliceUnitsEquiv.toHomeomorph.isEmbedding.continuous_iff.mpr
  change Continuous (σ.realSliceUnitsEquiv ∘ σ.realSliceExp)
  rw [h]
  exact σ.isExpLieAlgebra_realSliceUnits.continuous_expG

/-- Addition of commuting skew elements becomes multiplication in the real slice. -/
theorem realSliceExp_add_of_commute (x y : σ.realSkew) (hxy : Commute (x : BR) (y : BR)) :
    σ.realSliceExp (x + y) = σ.realSliceExp x * σ.realSliceExp y := by
  apply σ.realSliceUnitsEquiv.injective
  apply Subtype.ext
  apply Units.ext
  change exp ((x : BR) + (y : BR)) = exp (x : BR) * exp (y : BR)
  exact exp_add_of_commute' hxy

end Exponential

variable [IsSimpleRing B]

/-- The exponential of the central skew summand in the real similitude slice. -/
def realCentralExp (x : Z) : σ.realSlice :=
  σ.realSliceExp (Submodule.inclusion
    (le_sup_left.trans σ.realCentralSkew_sup_specialUnitaryLie.le) x)

/-- The exponential of the special unitary Lie summand in the real similitude slice. -/
def realSpecialUnitarySliceExp (x : S) : σ.realSlice :=
  σ.realSliceExp (Submodule.inclusion
    (le_sup_right.trans σ.realCentralSkew_sup_specialUnitaryLie.le) x)

/-- Exponentiation of the sum is the product of the two exponentials. -/
theorem realSliceExp_realSkewSumEquiv (z : Z) (x : S) :
    σ.realSliceExp (σ.realSkewSumEquiv (z, x)) =
      σ.realCentralExp z * σ.realSpecialUnitarySliceExp x := by
  have he : σ.realSkewSumEquiv (z, x) =
      Submodule.inclusion (le_sup_left.trans σ.realCentralSkew_sup_specialUnitaryLie.le) z +
      Submodule.inclusion (le_sup_right.trans σ.realCentralSkew_sup_specialUnitaryLie.le) x :=
    Subtype.ext (σ.coe_realSkewSumEquiv (z, x))
  rw [he]
  exact σ.realSliceExp_add_of_commute _ _ (σ.commute_of_mem_realCentralSkew z.property x)

/-- With the concatenated basis, an exponential box is the product of the two
exponential boxes for the summands. -/
theorem realSliceExponentialBox_prod {d e : ℕ} (bZ : Module.Basis (Fin d) ℝ Z)
    (bS : Module.Basis (Fin e) ℝ S) {ε : ℝ} (hε : 0 < ε) :
    σ.realSliceExponentialBox (((bZ.prod bS).map σ.realSkewSumEquiv).reindex finSumFinEquiv) ε =
      (σ.realCentralExp '' {z | ∀ i, |bZ.repr z i| < ε}) *
      (σ.realSpecialUnitarySliceExp '' {x | ∀ i, |bS.repr x i| < ε}) := by
  let b := ((bZ.prod bS).map σ.realSkewSumEquiv).reindex finSumFinEquiv
  have hbox (z : Z) (x : S) :
      (∀ i, |b.repr (σ.realSkewSumEquiv (z, x)) i| < ε) ↔
        (∀ i, |bZ.repr z i| < ε) ∧ (∀ i, |bS.repr x i| < ε) := by
    have hrepr (i : Fin d ⊕ Fin e) :
        b.repr (σ.realSkewSumEquiv (z, x)) (finSumFinEquiv i) = (bZ.prod bS).repr (z, x) i := by
      simp [b]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro i
        simpa only [hrepr, Module.Basis.prod_repr_inl] using h (finSumFinEquiv (Sum.inl i))
      · intro i
        simpa only [hrepr, Module.Basis.prod_repr_inr] using h (finSumFinEquiv (Sum.inr i))
    · rintro ⟨hz, hx⟩ i
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      cases i with
      | inl i => simpa only [hrepr, Module.Basis.prod_repr_inl] using hz i
      | inr i => simpa only [hrepr, Module.Basis.prod_repr_inr] using hx i
  change σ.realSliceExponentialBox b ε = _
  rw [σ.realSliceExponentialBox_eq b hε]
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_mul]
  constructor
  · rintro ⟨v, hv, hg⟩
    obtain ⟨⟨z, x⟩, rfl⟩ := σ.realSkewSumEquiv.surjective v
    obtain ⟨hz, hx⟩ := (hbox z x).mp hv
    refine ⟨_, ⟨z, hz, rfl⟩, _, ⟨x, hx, rfl⟩, ?_⟩
    rw [← σ.realSliceExp_realSkewSumEquiv]
    apply σ.realSliceUnitsEquiv.injective
    exact Subtype.ext (Units.ext hg)
  · rintro ⟨_, ⟨z, hz, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨σ.realSkewSumEquiv (z, x), (hbox z x).mpr ⟨hz, hx⟩, ?_⟩
    rw [← σ.realSliceExp_realSkewSumEquiv, σ.realSliceUnit_realSliceExp, coe_expUnit]

/-- The central skew exponential has the same norm-multiplier value for a Hermitian twist. -/
theorem rationalNormMultiplierMap_realCentralExp_hermitianTwist (hσ : σ.IsSecondKind)
    (a : Bˣ) (ha : σ (a : B) = a) (z : Z) :
    σ.rationalNormMultiplierMap hσ ℝ (σ.realCentralExp z).val =
      σ.rationalTwistNormMultiplierMap hσ ℝ a ha
        ((σ.hermitianTwist a ha).realCentralExp
          ⟨z, (σ.realCentralSkew_hermitianTwist a ha).symm ▸ z.property⟩).val := by
  apply Subtype.ext
  rfl

/-- The special unitary exponential lies in the real norm-multiplier kernel. -/
theorem realSpecialUnitarySliceExp_mem_ker (hσ : σ.IsSecondKind) (x : S) :
    (σ.realSpecialUnitarySliceExp x).val ∈ (σ.rationalNormMultiplierMap hσ ℝ).ker :=
  (σ.mem_realSpecialUnitaryUnits_underlyingUnit_iff hσ _).mp
    ((σ.isExpLieAlgebra_realSpecialUnitaryUnits σ).expUnit_mem x x.property)

/-- The special unitary exponential for a twist lies in the twisted real kernel. -/
theorem realSpecialUnitarySliceExp_twist_mem_ker (hσ : σ.IsSecondKind)
    (a : Bˣ) (ha : σ (a : B) = a)
    (x : (σ.hermitianTwist a ha).rationalSpecialUnitaryLie.baseChange ℝ) :
    ((σ.hermitianTwist a ha).realSpecialUnitarySliceExp x).val ∈
      (σ.rationalTwistNormMultiplierMap hσ ℝ a ha).ker :=
  (σ.mem_realSpecialUnitaryUnits_twist_underlyingUnit_iff hσ a ha _).mp
    ((σ.isExpLieAlgebra_realSpecialUnitaryUnits (σ.hermitianTwist a ha)).expUnit_mem x x.property)

private theorem realCentralExp_add (x y : Z) :
    σ.realCentralExp (x + y) = σ.realCentralExp x * σ.realCentralExp y := by
  unfold realCentralExp
  rw [map_add]
  exact σ.realSliceExp_add_of_commute _ _ (σ.commute_of_mem_realCentralSkew x.property y)

/-- In a neighborhood of zero in the central skew summand, its exponential
has injective norm-multiplier coordinates. -/
theorem exists_isOpen_injOn_normMultiplier_realCentralExp (hσ : σ.IsSecondKind) :
    ∃ U : Set Z, IsOpen U ∧ 0 ∈ U ∧
      InjOn (fun z => σ.rationalNormMultiplierMap hσ ℝ (σ.realCentralExp z).val) U := by
  let h := σ.isExpLieAlgebra_realSpecialUnitaryUnits σ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (h.isOpen_nhd.mem_nhds h.zero_mem_nhd)
  let χ := (σ.rationalNormMultiplierMap hσ ℝ).comp σ.realSlice.subtype
  refine ⟨ball 0 (r / 2), isOpen_ball, mem_ball_self (half_pos hr), ?_⟩
  intro x hx y hy hxy
  have hx' : ‖x‖ < r / 2 := by simpa only [mem_ball, dist_zero_right] using hx
  have hy' : ‖y‖ < r / 2 := by simpa only [mem_ball, dist_zero_right] using hy
  have hd : ((x - y : Z) : BR) ∈ h.nhd := by
    apply hball
    change dist (x - y) 0 < r
    rw [dist_zero_right]
    exact (norm_sub_le x y).trans_lt (by linarith)
  have hadd : σ.realCentralExp (x - y) * σ.realCentralExp y = σ.realCentralExp x := by
    rw [← σ.realCentralExp_add, sub_add_cancel]
  have hχ : χ (σ.realCentralExp (x - y)) = 1 := by
    have hc := congrArg χ hadd
    rw [_root_.map_mul, show χ (σ.realCentralExp x) = χ (σ.realCentralExp y) from hxy] at hc
    exact mul_right_cancel (hc.trans (one_mul _).symm)
  have hk : expUnit BR ((x - y : Z) : BR) ∈ σ.realSpecialUnitaryUnits σ :=
    (σ.mem_realSpecialUnitaryUnits_underlyingUnit_iff hσ _).mpr hχ
  have hs := h.mem_of_mem_nhd hd hk
  exact sub_eq_zero.mp (Subtype.ext (Submodule.disjoint_def.mp
    σ.disjoint_realCentralSkew_specialUnitaryLie _ (x - y).property hs))

end Langlands.Shimura.AlgebraInvolution
