import Langlands.Endoscopy.GenericIntertwining.EvenGeneration
import Langlands.Endoscopy.GenericIntertwining.UnitaryGeneration
import Langlands.LocalField.RelativeIntegers
import Langlands.Representation.RankinSelberg.DeterminantSlices

/-! # Continuous classical frames and their valuation parameters -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization

open ClassicalTits LocalFactor.PadicAbelian
open EvenOrthogonal (Cuts StandardFlag)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
  Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

/-- The topological and arithmetic conditions for comparing integer heights
on a framed Levi, independently of the choice of weights. -/
structure PadicTorus {G : Type*} [Group G] [TopologicalSpace G] {κ : Kind} {n : ℕ}
    {k : Type*} [Field k] [TopologicalSpace k] (U : Frame κ n k G) (L : Levi κ n)
    (M : Subgroup G) (q qF : ℝ) (t : kˣ) : Prop where
  read : Continuous U.read
  order : ∃ ν : kˣ →* Multiplicative ℤ, (ν t).toAdd ≠ 0 ∧ Continuous ν
  card : 1 < qF
  power : ∃ e : ℕ, q = qF ^ e ∧ e ≠ 0
  generation : TorusGeneration U L M t

namespace PadicTorus

universe u v
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  {n : ℕ} (b : SplitBC.Family)

local notation "T" => F.canonicalTopologicalData
local notation "S" => E.canonicalTopologicalData
local notation "qF" => (F.canonicalTopologicalData.residueCardinality : ℝ)
local notation "qE" => (E.canonicalTopologicalData.residueCardinality : ℝ)
local notation "π₀" => uniformizerUnit (T)

theorem continuous_order : Continuous (T).ordUnits :=
  (continuous_of_discreteTopology (f := Multiplicative.ofAdd)).comp
    (RankinSelberg.continuous_ord_units (T))

theorem linear (B : GeneralLinear.BlockShape n) :
    PadicTorus (Linear.frame F n) (Linear.level B) (B.leviSubgroup F.Carrier) qF qF π₀ := by
  refine ⟨Units.continuous_val, ⟨(T).ordUnits, ?_, continuous_order F⟩, ?_,
    ⟨1, (pow_one _).symm, one_ne_zero⟩, TorusGeneration.linear_uniformizer F B⟩
  · rw [(T).ordUnits_apply, uniformizerUnit_ord]
    exact one_ne_zero
  · exact_mod_cast (T).residueCardinality_gt_one

theorem splitBC (c : Cuts n) : PadicTorus (BC.frame F b n) (BC.level b c)
    (SplitBC.standardParabolic (b := b) F c).M qF qF π₀ := by
  refine ⟨?_, ⟨(T).ordUnits, ?_, continuous_order F⟩, ?_,
    ⟨1, (pow_one _).symm, one_ne_zero⟩, TorusGeneration.splitBC_uniformizer F b c⟩
  · have hc (a : SplitBC.Family) :
        Continuous (fun g : SplitBC.points a n F.Carrier => g.val.val) :=
      Units.continuous_val.comp continuous_subtype_val
    cases b <;> exact hc _
  · rw [(T).ordUnits_apply, uniformizerUnit_ord]
    exact one_ne_zero
  · exact_mod_cast (T).residueCardinality_gt_one

variable [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
local notation "t₀" => Even.Geometry.unitMap E.Carrier (π₀)

theorem order_map : ((S).ordUnits (t₀)).toAdd ≠ 0 := by
  let : FiniteDimensional F.Carrier E.Carrier :=
    Module.Finite.of_restrictScalars_finite (Padic p) F.Carrier E.Carrier
  exact ((T).ord_algebraMap_pos (S) _ (uniformizerUnit_ord (T))).ne'

theorem residue_power : ∃ e : ℕ, qE = qF ^ e ∧ e ≠ 0 := by
  let := (T).relativeResidueAlgebra (S)
  let := (T).finite_residueField
  let := (S).finite_residueField
  refine ⟨Module.finrank (T).ResidueField (S).ResidueField, ?_, Module.finrank_pos.ne'⟩
  exact_mod_cast Module.natCard_eq_pow_finrank (K := (T).ResidueField) (V := (S).ResidueField)

theorem unitary [Algebra.IsQuadraticExtension F.Carrier E.Carrier] (c : Cuts n) :
    PadicTorus (Unitary.frame F E b n) (Unitary.level b c)
      (QuasiSplitUnitary.standardParabolic F E b c).M qE qF (t₀) := by
  have hc : Continuous (fun g : QuasiSplitUnitary.points F E b n => g.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  refine ⟨hc,
    ⟨(S).ordUnits, order_map F E, continuous_order E⟩, ?_, residue_power F E,
    TorusGeneration.unitary_uniformizer F E b c⟩
  exact_mod_cast (T).residueCardinality_gt_one

attribute [local instance] SplitBC.padic_charZero
variable {m : ℕ} {d : F.Carrierˣ} {r : E.Carrier} (hr : r ^ 2 = algebraMap F.Carrier E.Carrier d.val)

private theorem continuous_map : Continuous (algebraMap F.Carrier E.Carrier) :=
  IsModuleTopology.continuous_of_linearMap
    ((Algebra.linearMap F.Carrier E.Carrier).restrictScalars (Padic p))

theorem even (s : StandardFlag m d) :
    PadicTorus (Even.frame m d r hr) (Even.level s r)
      (EvenOrthogonal.MatrixModel.standardParabolic F s).M qF qF (t₀) := by
  refine ⟨?_, ⟨(S).ordUnits, order_map F E, continuous_order E⟩, ?_,
    ⟨1, (pow_one _).symm, one_ne_zero⟩, TorusGeneration.even_uniformizer F hr s⟩
  · exact (continuous_const.matrix_mul ((Units.continuous_val.comp continuous_subtype_val).matrix_map
      (continuous_map F E))).matrix_mul continuous_const
  · exact_mod_cast (T).residueCardinality_gt_one

theorem even_full (s : StandardFlag m d) :
    PadicTorus (Even.fullFrame m d r hr) (Even.fullLevel s r) (Even.fullM s) qF qF (t₀) := by
  refine ⟨?_, ⟨(S).ordUnits, order_map F E, continuous_order E⟩, ?_,
    ⟨1, (pow_one _).symm, one_ne_zero⟩, TorusGeneration.even_full_uniformizer F hr s⟩
  · exact (continuous_const.matrix_mul ((Units.continuous_val.comp continuous_subtype_val).matrix_map
      (continuous_map F E))).matrix_mul continuous_const
  · exact_mod_cast (T).residueCardinality_gt_one

end PadicTorus
end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
