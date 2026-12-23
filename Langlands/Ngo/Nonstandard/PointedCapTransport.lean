import Langlands.Ngo.Nonstandard.PointedCapRows
import Langlands.Ngo.Nonstandard.RowSpecialization

/-! # Freeness on pointed charts from row specialization -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

universe u v w
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj ENat DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry

attribute [local instance 30000] adicDerived
variable {ℓ : ℕ} [Fact ℓ.Prime] {X U B Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {h : HasMiddleCut ℓ X 0} {A C : Db ℓ X} {j : U ⟶ X}
    {p : B ⟶ Y} {Δ : GeometricDeltaFunction Y} {r : X ⟶ B}
    {K : Type u} [Field K]

/-- Monodromy and transport on the cap blocks for each strict pair of
supports meeting the open. The same perverse coordinates are used at
all points. -/
def PointedCapTransport (h : HasMiddleCut ℓ X 0) (C : Db ℓ X) (j : U ⟶ X)
    (x : meetingSupports h C j → X) (z : meetingSupports h C j → ℕ)
    (F : allSupports h C → ℤ → Heart ℓ X)
    (s : ∀ t n, Retract (F t n) ((perverseCohomology ℓ X h n).obj C))
    (V : meetingSupports h C j → Type (u+1))
    [∀ i, AddCommGroup (V i)] [∀ i, Module (PadicAlgCl ℓ) (V i)]
    [∀ i, Module (ExteriorAlgebra (PadicAlgCl ℓ) (V i)) (stalkTotal ℓ C (x i))] : Prop :=
  let P := fun n => (perverseCohomology ℓ X h n).obj C
  let E := fun i => ExteriorAlgebra (PadicAlgCl ℓ) (V i)
  let R := fun i t => supportRow ℓ (F t) (x i)
  ∀ a b, PerverseSum ℓ C P a b →
    ∀ (e : ∀ i, stalkTotal ℓ C (x i) ≃ₗ[PadicAlgCl ℓ] ⨁ k : ℤ, supportRow ℓ P (x i) (-k)),
      (∀ i, StalkRowCoordinates ℓ C P a b (x i) (e i)) →
      ∀ [∀ i t m, Module (E i) (R i t m)] [∀ i t m, IsScalarTower (PadicAlgCl ℓ) (E i) (R i t m)],
        (∀ i t, SupportCapBlock ℓ (s t) (x i) (e i) (V i)) →
        (∀ i t m, RowLowering ℓ (F t) (x i) m (V i)) →
        ∀ i t : meetingSupports h C j, i < t →
          HasRowSpecialization.{u,v,w} ℓ (F (ambientSupport t)) (x i) (x t)
            (-(z t : ℤ)) (V i) (V t)

/-- The cap rows provide the lowering at the larger generic point.
Monodromy and strict local transport then supply the comparison needed
for induction on supports. -/
theorem pointedFreeAction_of_transport (cap : SupportCapRowsStatement.{u,u})
    (filtration : SupportFiltrationStatement.{u}) (geom : SupportGeometryStatement.{u})
    (hK : IsFiniteOrGeometric K) (hne : ringChar K ≠ ℓ)
    (a : X ⟶ Spec (.of K)) [LocallyOfFiniteType a] [QuasiCompact a] [IrreducibleSpace X]
    {b : ℕ} (hdim : topologicalKrullDim X = (b : ℕ∞))
    (degrees : SplitPerverseDegrees ℓ h A) (c : Retract C A) (van : VanishingSteps ℓ X h C)
    (loci : HasDeltaLoci B (fun y => deltaAtPoint Y Δ (p y)))
    {x : meetingSupports h C j → X} {z δ : meetingSupports h C j → ℕ}
    (par : SupportParameters h C p Δ r j x z δ) (gen : ∀ i, IsGenericPoint (x i) i.val)
    {F : allSupports h C → ℤ → Heart ℓ X}
    {s : ∀ t n, Retract (F t n) ((perverseCohomology ℓ X h n).obj C)}
    (hs : ∀ t, IsSupportSummand h C t.val (F t) (s t))
    (d : ℕ) (V : meetingSupports h C j → Type (u+1))
    [∀ i, AddCommGroup (V i)] [∀ i, Module (PadicAlgCl ℓ) (V i)]
    [∀ i, Module.Finite (PadicAlgCl ℓ) (V i)]
    (rank : ∀ i, Module.finrank (PadicAlgCl ℓ) (V i) = 2 * (d - δ i)) :
    let P := fun n => (perverseCohomology ℓ X h n).obj C
    let E := fun i => ExteriorAlgebra (PadicAlgCl ℓ) (V i)
    let H := fun i => stalkTotal ℓ C (x i)
    ∀ [∀ i, Module (E i) (H i)] [∀ i, IsScalarTower (PadicAlgCl ℓ) (E i) (H i)]
      [∀ i, Module.Free (E i) (H i)],
      (∀ i, SupportCapLift ℓ C P F (x i) (V i)) →
      PointedCapTransport.{u,v,w} h C j x z F s V → PointedFreeAction h C d p Δ r j := by
  intro P E H _ _ _ lift transport
  let : ∀ i, Module.Finite (PadicAlgCl ℓ) (H i) := fun i => finite_stalkTotal C (x i)
  let : Fintype (allSupports h C) := (finite_meetingSupports hK hne a h C (𝟙 X)).fintype
  have part := perversePartition_of_summands hK hne a degrees c hs
  have conc (i : meetingSupports h C j) := concentratedRows_of_summands hK hne a degrees c hs
    (i := ambientSupport i) (gen i) (par i).2.1
  obtain ⟨f, g, sum, coords⟩ := cap K hK ℓ hne X a h C van
  choose e he layers using fun i => coords (x i)
  choose acts tower lower blocks rows using fun i => layers i (allSupports h C)
    (ambientSupport i) (z i) F s part (conc i) (V i) (lift i)
  let : ∀ i t m, Module (E i) (supportRow ℓ (F t) (x i) m) := acts
  let : ∀ i t m, IsScalarTower (PadicAlgCl ℓ) (E i) (supportRow ℓ (F t) (x i) m) := tower
  have spec := transport f g sum e he blocks lower
  let S := fun i : meetingSupports h C j => F (ambientSupport i)
  let : ∀ i, Nontrivial (supportRow ℓ (S i) (x i) (-(z i : ℤ))) := fun i =>
    (hs (ambientSupport i)).nontrivial_row degrees c geom hK hne a hdim i.property.1
      (gen i) (par i).2.1
  refine par.pointedFreeAction loci filtration hK hne a d S V
    (fun i => (hs (ambientSupport i)).pieces (finiteLength K hK ℓ hne X a) degrees c) rank
    (fun i => lower i (ambientSupport i) _) ?_ ?_
  · intro i
    exact reindex_supportLayers (largerSupportsEquiv i).toEquiv (rows i)
  · intro i t
    exact (spec i t.val t.property).free sum (s (ambientSupport t.val))
      (lower t.val (ambientSupport t.val) _)

end Langlands.Ngo.Nonstandard
