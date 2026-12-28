import Langlands.Endoscopy.Transfer.Spherical

/-! # The orbital integral calculation in twisted unit descent -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis SimultaneousTransfer Spherical
open scoped SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u v w

/-- The unit test along a Lie orbit in an action of the intermediate group.
The quotient is by the chosen neutral stabilizer. -/
def lieUnitOrbit {A : Type u} [Group A] (Z H : Subgroup A) (ω : A →* ℂˣ)
    (hω : Z ≤ ω.ker) {Y : Type v} [MulAction H Y] (X : Y) (L : Set Y)
    (hX : Z.subgroupOf H ≤ MulAction.stabilizer H X) :
    LeftQuotient (Z.subgroupOf H) → ℂ :=
  descend (Z.subgroupOf H)
    (fun h => (ω h.val : ℂ) * L.indicator (fun _ => (1 : ℂ)) (h⁻¹ • X))
    (fun z h => by
      have hz : ω z.val.val = 1 := hω z.property
      have hfix : z.val⁻¹ • X = X := hX ((Z.subgroupOf H).inv_mem z.property)
      rw [Subgroup.coe_mul, map_mul, hz, one_mul, mul_inv_rev, mul_smul, hfix])

/-- Waldspurger §5.8, the analytic step. The geometric inputs are support over
`H K` and the pointwise lattice criterion on `H`. -/
def OrbitalDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {α : G ≅ G} (D : Source α) (U : SourceLevel D) (p : Regular α),
    let Z := neutralPoints (D.model p).i
    let m := D.neutral p
    ∀ (H : Subgroup (rationalPoints G)) (hZH : Z ≤ H) (n : OrbitMeasure D.dg H)
      (l : OrbitMeasure n.dh (Z.subgroupOf H)),
      n.dh.real {h : H | h.val ∈ U.K} = 1 →
      Measure.map (Subgroup.subgroupOfEquivOfLe hZH) l.dh = m.dh →
      ∀ (hω : Z ≤ D.ω.ker),
      (∀ g, (rationalTwist α).conj g p.val ∈ U.K → ∃ h : H, ∃ k ∈ U.K, g = h.val * k) →
      ∀ {Y : Type v} [MulAction H Y] (X : Y) (L : Set Y)
        (hX : Z.subgroupOf H ≤ MulAction.stabilizer H X) {V : Type w} (x : V) (Lz : Set V),
        (∀ h : H, (rationalTwist α).conj h.val p.val ∈ U.K ↔ x ∈ Lz ∧ h⁻¹ • X ∈ L) →
        let f := lieUnitOrbit Z H D.ω hω X L hX
        (x ∈ Lz → Integrable f l.ν) ∧
        orbital (rationalTwist α) p.val (D.le p) m D.ω (U.test 1) =
          Lz.indicator (fun _ => (1 : ℂ)) x * ∫ q, f q ∂l.ν

end Langlands.Endoscopy.Transfer.UnitLemma
