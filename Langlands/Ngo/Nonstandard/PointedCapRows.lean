import Langlands.Ngo.Nonstandard.SupportConcentration
import Langlands.Ngo.Support.SupportCapRows

/-! # Cap rows for the supports meeting a pointed chart -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj ENat DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry

attribute [local instance 30000] adicDerived

/-- Only the nonexceptional layers need reindexing. -/
theorem reindex_supportLayers {A H M : Type*} [Ring A] [AddCommGroup H] [Module A H]
    [AddCommGroup M] [Module A M] {k : ℤ} {I J : Type*} {R : J → ℤ → Type*}
    [∀ j m, AddCommGroup (R j m)] [∀ j m, Module A (R j m)]
    (e : I ≃ J) (layers : SupportLayers A H M k J R) :
    SupportLayers A H M k I (fun i => R (e i)) := by
  obtain ⟨L, l, u, hL, hl, hu, hlk, hku, rows, other⟩ := layers
  refine ⟨L, l, u, hL, hl, hu, hlk, hku, ?_, other⟩
  intro j hj hj' hn
  obtain ⟨f⟩ := rows j hj hj' hn
  exact ⟨f.trans (DirectSum.lequivCongrLeft A e.symm)⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {X U B Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {h : HasMiddleCut ℓ X 0} {A C : Db ℓ X} {j : U ⟶ X}
    {p : B ⟶ Y} {Δ : GeometricDeltaFunction Y} {r : X ⟶ B}
    {K : Type u} [Field K]

/-- The comparison at a strict specialization, expressed using the blocks
of the total cap action in common perverse coordinates. It can use freeness
of the distinguished row at the larger support. -/
def PointedCapComparison (h : HasMiddleCut ℓ X 0) (C : Db ℓ X) (j : U ⟶ X)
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
        ∀ i t : meetingSupports h C j, i < t →
          Module.Free (E t) (R t (ambientSupport t) (-(z t : ℤ))) →
          ∀ m, Module.Free (E i) (R i (ambientSupport t) m)

/-- Apply the cap-row and filtration statements on a pointed chart. The
ambient support partition is used for cap operators, while induction only
runs through supports meeting the open. -/
theorem pointedFreeAction_of_capRows (cap : SupportCapRowsStatement.{u,u})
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
      [∀ i, Module.Finite (PadicAlgCl ℓ) (H i)] [∀ i, Module.Free (E i) (H i)],
      (∀ i, SupportCapLift ℓ C P F (x i) (V i)) → PointedCapComparison h C j x z F s V →
      PointedFreeAction h C d p Δ r j := by
  intro P E H _ _ _ _ lift compare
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
  have cmp := compare f g sum e he blocks
  let S := fun i : meetingSupports h C j => F (ambientSupport i)
  let : ∀ i, Nontrivial (supportRow ℓ (S i) (x i) (-(z i : ℤ))) := fun i =>
    (hs (ambientSupport i)).nontrivial_row degrees c geom hK hne a hdim i.property.1
      (gen i) (par i).2.1
  refine par.pointedFreeAction loci filtration hK hne a d S V
    (fun i => (hs (ambientSupport i)).pieces (finiteLength K hK ℓ hne X a) degrees c) rank
    (fun i => lower i (ambientSupport i) _) ?_ ?_
  · intro i
    exact reindex_supportLayers (largerSupportsEquiv i).toEquiv (rows i)
  · exact fun i t => cmp i t.val t.property

end Langlands.Ngo.Nonstandard
