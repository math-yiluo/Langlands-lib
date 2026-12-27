import Langlands.Endoscopy.Weighted.PairedRootOrders
import Langlands.Endoscopy.Weighted.PairedAuxiliaryTable
import Langlands.Endoscopy.Weighted.TransverseRationality
import Langlands.Endoscopy.Weighted.DecomposedMoment
import Langlands.Endoscopy.Weighted.SimpleEvaluation

/-! # Normalized paired tables at a simple evaluation of the Levi quotient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.PairedCut
open Nonstandard Ngo InvariantCoordinates LocalField RootInduction
open scoped ValuativeRel

universe u v w t
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 15000

variable {Γ : Type v} [Group Γ] [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {V : Type w} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters A}
  {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Δ : Type t} [Group Δ] [Finite Δ] {δ : UnramifiedQuotient K Δ} {f : Δ →* Γ}
  {p : ℕ} [Fact p.Prime] [CharP K p]
  (hd : LeviDirections ρ.first M.first) (he : InvariantFrame ρ.first e)
  (hp : ψ.LatticeCompatible p) (hw : ¬ p ∣ Nat.card A.datum.weylGroup)

local notation "ν" => algebraicExtensionAddValuation K (SeparableClosure K)
local notation "E" => trivial M.levi₁

/-- Data for applying the transverse moment formula at the indicated root. -/
structure SimpleRoot {D : BasedDatum} (Z : ToralPoint D (SeparableClosure K))
    (S : Set D.I) (i : D.I) : Prop where
  levi : ∀ j ∈ S, ν (Z (D.datum.root j)) = 0
  transverse : ToralPoint.Transverse K Z S i
  value : ∃ x : K, algebraMap K (SeparableClosure K) x = Z (D.datum.root i) ∧ FML.ord K x = 1

namespace Table

/-- A table with bottom mass one. The transverse moment is scaled by the
residue degree before measuring the projected segment. -/
def AtPair (e : V ≃ₗ[ℝ] RealCocharacters A) (d : ℕ)
    (X : ToralPoint A (SeparableClosure K)) (Y : ToralPoint B (SeparableClosure K))
    (T : Table M) : Prop :=
  (ToralPoint.UnitOutside K X M.first ∧ ToralPoint.UnitOutside K Y M.second ∧ T = base M 1) ∨
    ∃ j : B.I, SimpleRoot X M.first (index ψ j) ∧ SimpleRoot Y M.second j ∧
      T = transverse M e j 1 ((d : ℂ) * ((1 - (residueCardinality K : ℝ)⁻¹ : ℝ) : ℂ))

include he in
theorem AtPair.removable {d : ℕ} {X : ToralPoint A (SeparableClosure K)}
    {Y : ToralPoint B (SeparableClosure K)} {T : Table M} (h : T.AtPair e d X Y) :
    T.Removable hd := by
  rcases h with ⟨_, _, rfl⟩ | ⟨j, _, hy, rfl⟩
  · exact removable_base hd he 1 one_ne_zero
  · exact removable_transverse hd he hy.transverse.outside 1 _ one_ne_zero

include hp hw hd in
theorem exists_atPair (e : V ≃ₗ[ℝ] RealCocharacters A) (d : ℕ)
    {b : RegularParameter δ (ρ.first.comp f) M.first}
    {c : RegularParameter δ (ρ.second.comp f) M.second}
    {X : ToralPoint A (SeparableClosure K)} {Y : ToralPoint B (SeparableClosure K)}
    (hx : toralOrbit M.first X = b.val) (hy : toralOrbit M.second Y = c.val)
    (hb : b.Integral) (hxy : PairedPoint ψ X Y)
    (ho : ν X.rootProduct + ν (X.productOn M.first) ≤ ((2 : ℝ) : WithTop ℝ)) :
    ∃ T : Table M, T.AtPair e d X Y := by
  let U : RootInduction (ρ.first.comp f) (ρ.first.comp f) M.first M.first :=
    trivial (hd.cut.along f).levi
  have hint := (b.integral_iff hx).mp hb
  rcases (E).auxiliaryOrders_of_bound (b := b) (f := f) hx hb ho with hz | ht
  · have hu : ToralPoint.UnitOutside K X M.first := (ToralPoint.unitOutside_iff hint).mpr hz
    exact ⟨base M 1, Or.inl ⟨hu, hxy.unitOutside hp hw M hu, rfl⟩⟩
  obtain ⟨i, _, hi⟩ := U.transverse_of_orders p hw hx hb ht
  obtain ⟨j, hij⟩ := (index ψ).surjective i
  rw [← hij] at hi
  have hj := hxy.transverse hp hw M j hi
  have h₁ := ToralPoint.unit_of_productOn hint ht.levi
  have h₂ (k) (hk : k ∈ M.second) : ν (Y (B.datum.root k)) = 0 := by
    rw [hxy.local_order hp hw]
    exact h₁ _ (by rwa [second M] at hk)
  have hx' : SimpleRoot X M.first (index ψ j) :=
    ⟨h₁, hi, RegularParameter.transverse_value (b := b) hx (hd.cut.along f) hi⟩
  have hy' : SimpleRoot Y M.second j :=
    ⟨h₂, hj, RegularParameter.transverse_value (b := c) hy ((hd.paired M).cut.along f) hj⟩
  exact ⟨transverse M e j 1 ((d : ℂ) * ((1 - (residueCardinality K : ℝ)⁻¹ : ℝ) : ℂ)),
    Or.inr ⟨j, hx', hy', rfl⟩⟩

variable {k : Type*} [Field k] [Finite k] [Algebra k K] [Algebra k (SeparableClosure K)]
  [IsScalarTower k K (SeparableClosure K)] {G : ToralGenerators k (trivial M.levi₁).endoscopicDatum}
  {R : TameResultant k A.datum (trivial M.levi₁).endoscopicDatum}

/-- Paired integral representatives over the local decomposition quotient,
with the prescribed invariant values on the first side. -/
def AtEvaluation (e : V ≃ₗ[ℝ] RealCocharacters A) (d : ℕ)
    (a : (E).SimpleEvaluation δ f G R) (T : Table M) : Prop :=
  ∃ (b : RegularParameter δ (ρ.first.comp f) M.first)
    (c : RegularParameter δ (ρ.second.comp f) M.second)
    (X : ToralPoint A (SeparableClosure K)) (Y : ToralPoint B (SeparableClosure K)),
    (E).endoscopicChart.Represents (point G a.v) b ∧ b.Integral ∧ c.Integral ∧
    toralOrbit M.first X = b.val ∧ toralOrbit M.second Y = c.val ∧
    PairedPoint ψ X Y ∧ T.AtPair e d X Y

include hp hw hd in
theorem exists_atEvaluation (e : V ≃ₗ[ℝ] RealCocharacters A) (d : ℕ)
    (a : (E).SimpleEvaluation δ f G R) : ∃ T : Table M, T.AtEvaluation e d a := by
  have : CharP (SeparableClosure K) p := charP_of_injective_algebraMap
    (algebraMap K (SeparableClosure K)).injective p
  have hu : IsUnit (Nat.card A.datum.weylGroup : SeparableClosure K) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff (SeparableClosure K) p]
  obtain ⟨b, hr, hb⟩ := (a.existsUnique hu).exists
  obtain ⟨X, hx⟩ := toralOrbit_surjective M.first b.val
  obtain ⟨Y, hxy⟩ := (PairedPoint.existsUnique p hp X).exists
  obtain ⟨c, hy, hc⟩ := hxy.integral_parameter hp hw M f hx hb
  have ho : ν X.rootProduct + ν (X.productOn M.first) ≤ ((2 : ℝ) : WithTop ℝ) := by
    rw [← (E).reducedDiscriminant_order G R (hr X hx)]
    exact (add_le_add a.simple a.simple).trans (by norm_num)
  obtain ⟨T, ht⟩ := exists_atPair hd hp hw e d (b := b) (c := c) hx hy hb hxy ho
  exact ⟨T, b, c, X, Y, hr, hb, hc, hx, hy, hxy, ht⟩

omit [Finite k] [Algebra k K] [IsScalarTower k K (SeparableClosure K)] in
include he in
theorem AtEvaluation.removable {d : ℕ} {a : (E).SimpleEvaluation δ f G R} {T : Table M}
    (h : T.AtEvaluation e d a) : T.Removable hd := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ht⟩ := h
  exact ht.removable hd he

end Table
end Langlands.Endoscopy.Weighted.PairedCut
