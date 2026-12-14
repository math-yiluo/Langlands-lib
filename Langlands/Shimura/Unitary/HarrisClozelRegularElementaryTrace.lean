import Langlands.BaseChange.SplitPlace
import Langlands.Representation.Hecke.NormalizedIndicator
import Langlands.BaseChange.RegularElementaryJacquetTraceProof
import Langlands.Representation.RealReductive.HarishChandraTraceCompression

/-! # Detecting the Jacquet quotient with regular elementary tests -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Shimura.HarrisClozel

open Langlands.BaseChange Langlands.HarmonicAnalysis

open MeasureTheory Langlands.Unramified GeneralLinear.BlockShape
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val torus)
open ClassFieldTheory.Local
open scoped BigOperators

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{u} p) {r : ℕ}

private local instance (n : ℕ) : LocallyCompactSpace (GeneralLinear n E.Carrier) :=
  E.canonicalGeneralLinearLocallyCompactSpace n

private local instance (n : ℕ) : TotallyDisconnectedSpace (GeneralLinear n E.Carrier) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace E.Carrier n

local notation "B" => singletons (r + 1)
local notation "D" => E.canonicalTopologicalData

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear (r + 1) E.Carrier) V)

set_option quotPrecheck false in
local notation "J" => Parabolic.leviCoinvariants B (ρ.comp ((B).parabolic E.Carrier).subtype)

/-- The diagonal group acts on the integral fixed space of the Borel Jacquet quotient. -/
def jacquetDiagonal : (Fin (r + 1) → E.Carrierˣ) →* Module.End ℂ (borelJacquetFixed E ρ) where
  toFun := borelJacquetDiagonalAction E ρ
  map_one' := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change J (singletonLevi E.Carrier 1) w.val = w.val
    rw [map_one, map_one, Module.End.one_apply]
  map_mul' a b := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change J (singletonLevi E.Carrier (a * b)) w.val =
      J (singletonLevi E.Carrier a) (J (singletonLevi E.Carrier b) w.val)
    rw [map_mul, map_mul, Module.End.mul_apply]

theorem exists_regularElementaryTest_ne_zero (hρ : IsAdmissible ρ)
    (hIrr : ρ.IsIrreducible) [Nontrivial (borelJacquetFixed E ρ)] (ϖ : E.Carrierˣ)
    (hϖ : (D).ord (ϖ : E.Carrier) = 1) :
    ∃ (ν : Fin (r + 1) → ℤ) (hν : StrictAnti ν),
      Character.distribution (sphericalHaar E r) ρ hρ
        (regularElementaryTest E 1 ϖ hϖ ν hν) ≠ 0 := by
  let _ := finiteDimensional_borelJacquetFixed E ρ hρ
  let a : Fin (r + 1) → E.Carrierˣ := fun i => ϖ ^ (-(i.val : ℤ))
  let T := jacquetDiagonal E ρ a
  have hn : ∃ n : ℕ, LinearMap.trace ℂ (borelJacquetFixed E ρ) (T ^ (n + 1)) ≠ 0 := by
    by_contra! h
    obtain ⟨k, hk⟩ := RealReductive.isNilpotent_of_complex_power_traces h
    exact ((Group.isUnit a).map (jacquetDiagonal E ρ) |>.pow k).ne_zero hk
  obtain ⟨n, hn⟩ := hn
  let ν : Fin (r + 1) → ℤ := fun i => -(i.val : ℤ) * ((n + 1 : ℕ) : ℤ)
  have hν : StrictAnti ν := by
    intro i j hij
    exact mul_lt_mul_of_pos_right (neg_lt_neg (by exact_mod_cast (show i.val < j.val from hij)))
      (by positivity)
  refine ⟨ν, hν, ?_⟩
  rw [regularElementaryJacquetTrace_of_identity E ρ regularElementaryJacquetTrace hρ hIrr]
  have hq : (D).residueCardinality ≠ 0 := ne_of_gt (lt_trans zero_lt_one (D).residueCardinality_gt_one)
  apply mul_ne_zero (zpow_ne_zero _ (by exact_mod_cast hq))
  have ha : (fun i => ϖ ^ ν i) = a ^ (n + 1) := by
    funext i
    simp only [ν, a, Pi.pow_apply, zpow_mul, zpow_natCast]
  change LinearMap.trace ℂ _ (jacquetDiagonal E ρ (fun i => ϖ ^ ν i)) ≠ 0
  rw [ha, map_pow]
  exact hn

open LocalFactor.NonabelianSystem.DeligneHenniart.TopLayer

theorem separable_of_regularElementaryTest_ne_zero (ϖ : E.Carrierˣ)
    (hϖ : (D).ord (ϖ : E.Carrier) = 1) (ν : Fin (r + 1) → ℤ) (hν : StrictAnti ν)
    (g : GeneralLinear (r + 1) E.Carrier)
    (hg : regularElementaryTest E 1 ϖ hϖ ν hν g ≠ 0) : g.val.charpoly.Separable := by
  rw [regularElementaryTest_apply] at hg
  obtain ⟨k, _, a, ha, rfl⟩ := Set.mem_of_indicator_ne_zero hg
  rw [entrywiseAut_one_apply, Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
    Matrix.charpoly_units_conj', diagonalUnits_val, Matrix.charpoly_diagonal,
    Polynomial.separable_prod_X_sub_C_iff]
  have hord (i : Fin (r + 1)) : (D).ord (a i : E.Carrier) = ν i := by
    obtain ⟨b, hb, hb'⟩ := ha i (Set.mem_univ _)
    rw [← hb', Units.val_mul, (D).ord_mul (Units.ne_zero _) b.ne_zero,
      Units.val_zpow_eq_zpow_val, (D).ord_zpow, hϖ, mul_one,
      (mem_unitSubgroup_iff_ord_eq_zero E D b).mp hb, add_zero]
  intro i j hij
  exact hν.injective ((hord i).symm.trans ((congrArg (D).ord hij).trans (hord j)))

/-- A split pair detecting the given representation, regular both on products of
support points and on the support of the convolution. -/
theorem exists_regular_split_pair (hρ : IsAdmissible ρ) (hIrr : ρ.IsIrreducible)
    [Nontrivial (borelJacquetFixed E ρ)] :
    ∃ ψ : Fin 2 → SchwartzBruhat (GeneralLinear (r + 1) E.Carrier),
      (∀ x y, ψ 0 x * ψ 1 y ≠ 0 → (x * y).val.charpoly.Separable) ∧
      (∀ g, convolutionProduct (sphericalHaar E r) ψ g ≠ 0 → g.val.charpoly.Separable) ∧
      Character.distribution (sphericalHaar E r) ρ hρ
        (convolutionProduct (sphericalHaar E r) ψ) ≠ 0 := by
  classical
  let ϖ := (D).uniformizerUnit
  have hϖ : (D).ord (ϖ : E.Carrier) = 1 := by
    rw [show (ϖ : E.Carrier) = _ from (D).uniformizerUnit_val, (D).ord_uniformizer]
  obtain ⟨ν, hν, hf⟩ := exists_regularElementaryTest_ne_zero E ρ hρ hIrr ϖ hϖ
  let f := regularElementaryTest E 1 ϖ hϖ ν hν
  let μ := sphericalHaar E r
  obtain ⟨K, _, hKc, hK⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance _ {f} ⊤
  let e := Hecke.HeckeAlgebra.normalizedIndicator μ K hKc
  let ψ : Fin 2 → SchwartzBruhat (GeneralLinear (r + 1) E.Carrier) :=
    Fin.cases f (fun _ => Hecke.HeckeAlgebra.toTestFunction μ e)
  have hconv : convolutionProduct μ ψ = f := by
    rw [convolutionProduct_succ, convolutionProduct_zero]
    exact Hecke.HeckeAlgebra.mul_normalizedIndicator_of_rightInvariant μ K hKc
      ((Hecke.HeckeAlgebra.toTestFunction μ).symm f) (hK f (Finset.mem_singleton_self f)).2
  have hreg : ∀ g, f g ≠ 0 → g.val.charpoly.Separable :=
    separable_of_regularElementaryTest_ne_zero E ϖ hϖ ν hν
  refine ⟨ψ, ?_, hconv.symm ▸ hreg, ?_⟩
  · intro x y hxy
    change f x * e y ≠ 0 at hxy
    have hy : y ∈ K := by
      by_contra hyn
      exact hxy (by simp [e, Hecke.HeckeAlgebra.normalizedIndicator_apply,
        Set.indicator_of_notMem hyn])
    apply hreg
    rw [(hK f (Finset.mem_singleton_self f)).2 ⟨y, hy⟩ x]
    exact left_ne_zero_of_mul hxy
  · rw [show convolutionProduct (sphericalHaar E r) ψ = f from hconv]
    exact hf

end Langlands.Shimura.HarrisClozel
