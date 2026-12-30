import Langlands.Endoscopy.LieTrace.OrbitStages

/-! # Lattice count and uniform growth of the relative truncation weight -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open MeasureTheory QuotientIntegration SimultaneousTransfer
open scoped LieKernel.Instances CompactlySupported
universe u

/-- Height coordinates with compact kernel give both an exact formula for
unions of full fibers and a bound independent of the two conjugators. -/
def CutoffLatticeStatement : Prop :=
  ∀ {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ]
    [T2Space Γ] [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    {dg : Measure Γ} [dg.IsHaarMeasure] {A T : Subgroup Γ} [SecondCountableTopology T]
    (h : A ≤ T) (m : OrbitMeasure dg A) (n : OrbitMeasure dg T)
    (r : OrbitMeasure n.dh (A.subgroupOf T)),
    MeasurePreserving (Subgroup.subgroupOfEquivOfLe h) r.dh m.dh →
    A ≤ Subgroup.center Γ →
    ∀ (d : ℕ) (H : LeftQuotient (A.subgroupOf T) → Fin d → ℤ), Function.Surjective H →
    (∀ s t : T, H (leftQuotientMap (A.subgroupOf T) (s * t)) =
      H (leftQuotientMap (A.subgroupOf T) s) + H (leftQuotientMap (A.subgroupOf T) t)) →
    IsCompact {q | H q = 0} →
    ∀ (b : C_c(Γ, ℝ)) (U : Set (LeftQuotient A)), IsCutoffLift A m.dh U b →
    let c := r.ν.real {q | H q = 0}
    let w := fun x y : Γ => torusWeight T n.dh b (leftQuotientMap T x, leftQuotientMap T y)
    (∀ (x y : Γ) (S : Finset (Fin d → ℤ)),
      (∀ t : T, leftQuotientMap A (x⁻¹ * t.val * y) ∈ U ↔
        H (leftQuotientMap (A.subgroupOf T) t) ∈ S) → w x y = S.card * c) ∧
    ∀ (L : Γ → ℕ), (∀ g k, L (g * k) ≤ L g + L k) →
      (∀ (t : T) i, (H (leftQuotientMap (A.subgroupOf T) t) i).natAbs ≤ L t.val) →
    ∀ N : ℕ, (∀ g, leftQuotientMap A g ∈ U → L g ≤ N ∧ L g⁻¹ ≤ N) →
      ∀ x y, 0 ≤ w x y ∧ w x y ≤ (4 * (N : ℝ) + 1) ^ d * c

end Langlands.Endoscopy.LieTrace
