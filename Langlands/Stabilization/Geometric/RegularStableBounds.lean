import Langlands.Stabilization.Geometric.RegularStableSum

/-! Tests for compact and projected lifts using only stable evaluations. -/

noncomputable section
open Langlands.Global Langlands.TraceFormula.Ordinary Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Local
open Langlands.Stabilization.Local.HeightChart
open scoped Classical CategoryTheory.MonObj

universe u w
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests RegularOrbit LocalLeviTests LeviMeasuredPlaces
attribute [local instance] Component.pointTopology RationalTest.component_group
  RationalTest.component_hausdorff RationalTest.component_locallyCompact RationalTest.component_disconnected

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {K : ArchCompact W V} {D : LeviMeasuredPlaces.{u,w} ζ K}
    (P : HaarFamily W V) (h : D.CoversRegular) (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)

include hV in
theorem stable_support (i : V) :
    D.StableSupport (I := StableProjection ζ V) (P.projectionRows h) i := by
  intro r
  exact regularRows_stable hV (localChoices h) (localRatios h (P.weights D)) i r.property.choose

theorem evaluation_ne (i : V) {δ : ζ.RegularStableClass V}
    {p : (M.localGroup i.val).toMultipleGroup.points} (hp : Occurs δ i p)
    (x : (P.projectionTests h i).Q) :
    P.stableEvaluation i h hp x ≠ 0 ↔ (P.projectionTests h i).eval (componentsOf δ i) x ≠ 0 := by
  rw [stableEvaluation,LinearMap.smul_apply,smul_eq_mul]
  exact ⟨fun e he => e (by rw [he,mul_zero]),fun e => mul_ne_zero (inv_ne_zero (Units.ne_zero _)) e⟩

variable (v : FinitePlace F)
private local instance : ValuativeRel (AtPlace F (.inr v)) :=
  (CompletionPadic.topologicalData v).valuativeRel
private local instance : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
  (CompletionPadic.topologicalData v).localField

/-- Membership in the specified height sets up to a translation by the local central torus. -/
def within (W : GlobalCentralTorus M) (v : FinitePlace F) (S : ∀ j, Set (Heights M v j))
    (p : (M.localGroup (.inr v)).toMultipleGroup.points) : Prop :=
  ((M.localGroup (.inr v)).component p.1).padicChart.height p.2 ∈
    centralSaturation ((M.localGroup (.inr v)).component p.1).padicChart
      (centralImage W (.inr v) p.1) id (S p.1)

variable (hv : Sum.inr v ∈ V) (S : ∀ j, Set (Heights M v j))

theorem within_iff {p q : (M.localGroup (.inr v)).toMultipleGroup.points}
    (he : RelatedAt W (V := V) ⟨.inr v,hv⟩ p q) : within W v S p ↔ within W v S q := by
  obtain ⟨j,x⟩ := p
  obtain ⟨k,y⟩ := q
  obtain rfl : j = k := (M.finite_index_subsingleton v).elim _ _
  obtain ⟨z,hz⟩ := he
  let C := ((M.localGroup (.inr v)).component j).padicChart
  have e : C.height x = C.height ((identify W (.inr v) j z).val * y) :=
    MultipleGroup.GeometricallyConjugate.height_eq
      (C := (M.localGroup (.inr v)).toMultipleGroup) (j := j)
      (x := x) (y := (identify W (.inr v) j z).val * y) hz
  rw [HeightChart.height_mul, add_comm] at e
  change C.height x ∈ centralSaturation C (centralImage W (.inr v) j) id (S j) ↔ _
  rw [e]
  exact add_mem_centralSaturation_iff C _ id (S j) (identify W (.inr v) j z) (C.height y)

local notation "i₀" => (Subtype.mk (Sum.inr v) hv : V)

/-- Support bound tested only where the stable sum at an occurring lift is nonzero. -/
def bounded (x : (P.projectionTests h i₀).Q) : Prop :=
  ∀ (δ : ζ.RegularStableClass V) (p : (M.localGroup (.inr v)).toMultipleGroup.points)
    (hp : Occurs δ i₀ p), P.stableEvaluation i₀ h hp x ≠ 0 → within W v S p

set_option maxHeartbeats 1200000 in
include hV in
theorem bounded_iff (x : (P.projectionTests h i₀).Q) :
    P.bounded h v hv S x ↔ InsideRows (D.places.tests i₀) (P.projectionRows h i₀)
      (inHeights D.unitary v (D.places.chart v hv) (D.frame i₀) S) x := by
  constructor
  · rintro H ⟨r,δ,rfl⟩ he q hq
    change q ∈ (P.projectionRows h i₀ (componentsOf δ i₀)).support at hq
    rw [P.projectionRows_eq] at hq
    obtain ⟨a,rfl⟩ := ((localChoices h δ).mem_support hV
      (localRatios h (P.weights D) δ) i₀ q).mp hq
    let b := (localChoices h δ).index i₀ a
    let p : (M.localGroup (.inr v)).toMultipleGroup.points :=
      ⟨(D.argument i₀ b).j,(D.argument i₀ b).y⟩
    have hp : Occurs δ i₀ p := occurs_iff_mem.mpr ⟨a,(localChoices h δ).mem i₀ a⟩
    have e := H δ p hp ((P.evaluation_ne h i₀ hp x).mpr he)
    change inHeights D.unitary v (D.places.chart v hv) (D.frame i₀) S b
    change within W v S ⟨(D.argument i₀ b).j,(D.argument i₀ b).y⟩ at e
    generalize b = t at e ⊢
    obtain ⟨j,k⟩ := t
    exact e
  intro H δ p hp hn
  obtain ⟨a,ha⟩ := occurs_iff_mem.mp hp
  let b := (localChoices h δ).index i₀ a
  let q : (M.localGroup (.inr v)).toMultipleGroup.points :=
    ⟨(D.argument i₀ b).j,(D.argument i₀ b).y⟩
  have hq : Occurs δ i₀ q := occurs_iff_mem.mpr ⟨a,(localChoices h δ).mem i₀ a⟩
  rw [within_iff v hv S (related_of_occurs hp hq)]
  have hb : b ∈ (P.projectionRows h i₀ (componentsOf δ i₀)).support := by
    rw [P.projectionRows_eq]
    exact ((localChoices h δ).mem_support hV (localRatios h (P.weights D) δ) i₀ b).mpr ⟨a,rfl⟩
  have e := H (componentsOf δ i₀) ((P.evaluation_ne h i₀ hp x).mp hn) b hb
  change within W v S ⟨(D.argument i₀ b).j,(D.argument i₀ b).y⟩
  generalize b = t at e ⊢
  obtain ⟨j,k⟩ := t
  exact e

include hV in
theorem compact_iff (x : (P.projectionTests h i₀).Q) :
    D.rowCompact (I := StableProjection ζ V) (P.projectionRows h) i₀ x ↔
      ∃ A : ∀ j, Set (Heights M v j), (∀ j, (A j).Finite) ∧ P.bounded h v hv A x := by
  rw [D.rowCompact_iff v (I := StableProjection ζ V) (P.projectionRows h) hv
    (P.stable_support h hV i₀)]
  exact exists_congr fun A => and_congr_right fun _ => (P.bounded_iff h hV v hv A x).symm

include hV in
theorem projected_iff (l : GlobalLeviEmbedding M G) (x : (P.projectionTests h i₀).Q) :
    D.rowProjected (I := StableProjection ζ V) l (P.projectionRows h) i₀ x ↔
      ∃ A : ∀ j, Set (Heights G v ((l.localLevi (.inr v)).index j)), (∀ j, IsCompact (A j)) ∧
        P.bounded h v hv (fun j => ambientHeight ((l.localLevi (.inr v)).map j) ⁻¹' A j) x := by
  rw [D.rowProjected_iff v (I := StableProjection ζ V) (P.projectionRows h) hv l
    (P.stable_support h hV i₀)]
  exact exists_congr fun A => and_congr_right fun _ => (P.bounded_iff h hV v hv _ x).symm

theorem compact_arch (a : InfinitePlace F) (ha : Sum.inl a ∈ V)
    (x : (P.projectionTests h ⟨.inl a,ha⟩).Q) :
    D.rowCompact (I := StableProjection ζ V) (P.projectionRows h) ⟨.inl a,ha⟩ x := by
  obtain ⟨u,hu⟩ := readClasses_surjective (D.places.tests ⟨.inl a,ha⟩)
    (actRows (P.projectionRows h ⟨.inl a,ha⟩)) x
  exact ⟨u,trivial,hu⟩

end Langlands.Stabilization.Geometric.HaarFamily
