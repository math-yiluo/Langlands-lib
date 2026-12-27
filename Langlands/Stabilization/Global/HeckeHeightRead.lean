import Langlands.Stabilization.Global.HeckeAlignment
import Langlands.Stabilization.Global.HeckeCovers
import Langlands.TraceFormula.Ordinary.HeightExtension
import Langlands.Global.AdelicWeilPointTransport
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # Lifting a connected test to the ordinary adelic comparison -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 4000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Geometric Langlands.Stabilization.Ordinary.Spectral
open DiscreteInduction AdelicDiscrete

namespace Langlands.Stabilization.Global
open HeckeRegroup Spectral
universe r u v w y z a
variable {F : Type} [Field F] [NumberField F]

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar

namespace HeckeComponent
variable {Y : Site.{r} F} {X : HeckeStage F} (C : HeckeComponent Y X)

/-- Height coordinates and the character used to average over the split
component. The character may be trivial. -/
structure Height where
  V : Type
  [norm : NormedAddCommGroup V]
  [inner : InnerProductSpace ℝ V]
  [finite : FiniteDimensional ℝ V]
  [meas : MeasurableSpace V]
  [borel : BorelSpace V]
  e : RealCharacterDual F (Y.S.G.component C.index).G ≃L[ℝ] V
  χ : Multiplicative V →* Circle
  continuous : Continuous (fun x : V => χ (Multiplicative.ofAdd x))

namespace Height
attribute [instance] norm inner finite meas borel
variable {C} (H : C.Height)

abbrev One := normOneSubgroup F (Y.S.G.component C.index).G

def coordinates : One (C := C) × H.V ≃ₜ AdelicGroupPoints F X.G :=
  (ordinaryDatum.coordinates (Y.S.G.component C.index).reductive H.e).trans
    (adelicPointsIso F C.iso).toHomeomorph

def bump : ContDiffBump (0 : H.V) := ⟨1, 2, one_pos, one_lt_two⟩

def spread (k : C.part.A.D.normOne) (x : AdelicGroupPoints F X.G) : ℂ :=
  let q := H.coordinates.symm x
  ((H.χ (Multiplicative.ofAdd q.2))⁻¹ : Circle) * (H.bump.normed volume q.2 • k.val q.1)

def average (f : AdelicGroupPoints F X.G → ℂ) (n : One (C := C)) : ℂ :=
  ∫ x : H.V, (H.χ (Multiplicative.ofAdd x) : ℂ) * f (H.coordinates (n,x))

theorem compact (k : C.part.A.D.normOne) : HasCompactSupport (H.spread k) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((k.val.hasCompactSupport.prod (show HasCompactSupport (H.bump.normed volume) from
      H.bump.hasCompactSupport_normed)).image
      H.coordinates.continuous)
  intro g hg
  refine ⟨H.coordinates.symm g, ?_, H.coordinates.apply_symm_apply g⟩
  constructor
  · apply subset_tsupport
    intro h
    exact hg (by simp only [spread, h, smul_zero, mul_zero])
  · apply subset_tsupport
    intro h
    exact hg (by simp only [spread, h, zero_smul, mul_zero])

theorem average_spread (k : C.part.A.D.normOne) (n : One (C := C)) :
    H.average (H.spread k) n = k.val n := by
  unfold average spread
  simp only [Homeomorph.symm_apply_apply, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel,
    Circle.coe_one, one_mul]
  exact H.bump.integral_normed_smul volume _

end Height

theorem extend_of_project {f g : X.D.space} (h : C.restrict f = C.restrict g) :
    C.extend f = C.extend g := by
  rw [extend, LinearMap.comp_apply, LinearMap.comp_apply, h]

end HeckeComponent

namespace HeckeDiagram
variable {Idx : Type u} {A : Diagram.{r,u} F Idx} {D : HeckeDiagram A} {i : Idx}
  (Q : OrdinaryChart.{r,u,v,w} D i) (H : (D.C i).Height)

namespace OrdinaryChart

/-- Smoothness and compact type estimates for the specified extension,
and compatibility of the test map with central projection after averaging. -/
structure HeightRead : Prop where
  smooth : ∀ k, IsAdelicSmoothFunction F (D.X i).G (H.spread k)
  left : ∀ k, ∃ L : Subgroup (FiniteAdelicGroupPoints F (D.X i).G),
    IsOpen (L : Set (FiniteAdelicGroupPoints F (D.X i).G)) ∧
      ∀ l ∈ L, ∀ g, H.spread k (ofFinite F (D.X i).G l * g) = H.spread k g
  types : letI := Q.finiteType
    ∀ k, IsInfiniteSubgroupFiniteFunction F (D.X i).G Q.twist.K (H.spread k) ∧
    IsInfiniteSubgroupFiniteFunction F (D.X i).G Q.twist.K (fun x => H.spread k x⁻¹)
  project : ∀ (φ : Q.Test) (k : (D.C i).part.A.D.normOne),
    (∀ n, H.average φ.val n = k.val n) →
    ((D.C i).restrict (Q.read φ)).val = (D.C i).part.A.project k

variable {Q H}

def HeightRead.test (h : Q.HeightRead H) (k : (D.C i).part.A.D.normOne) : Q.Test :=
  ⟨H.spread k, ⟨h.smooth k, H.compact k, h.left k⟩, h.types k⟩

theorem HeightRead.same (h : Q.HeightRead H) (f : (D.X i).D.space)
    (k : (D.C i).part.A.D.normOne) (hk : (D.C i).part.A.project k = ((D.C i).restrict f).val) :
    (D.C i).extend (Q.read (h.test k)) = (D.C i).extend f := by
  exact (D.C i).extend_of_project (Subtype.ext
    ((h.project (h.test k) k (H.average_spread k)).trans hk))

/-- The two sums before and after stable subtraction use a single compact
test for all radii. -/
def OnProjection (Q : OrdinaryChart.{r,u,v,w} D i) (f : (D.X i).D.space) (φ : Q.Test) : Prop :=
  letI := Q.finiteType
  (D.C i).extend (Q.read φ) = (D.C i).extend f ∧ Q.twist.theta = 1 ∧ Q.twist.omega = 1 ∧
  (∀ t, 0 ≤ t →
    HasSum (fun ν : Shell Q.norms t => Q.spectrum.traceAt Q.d ν.val φ) ((D.C i).invariant t f) ∧
    (D.C i).invariant t f = piece Q.spectrum Q.norms Q.d t φ ∧
    D.residual i t f = (Q.evaluation φ).atSize t) ∧
  HasSum (fun t : {t : ℝ // 0 ≤ t} => (D.C i).invariant t.val f) (Q.spectrum.trace Q.d φ) ∧
  HasSum (fun t : {t : ℝ // 0 ≤ t} => D.residual i t.val f)
    (Q.B.stableDiscrete Q.stability (Q.spectrum.trace Q.d) φ)

theorem onProjection (f : (D.X i).D.space) (φ : Q.Test)
    (he : (D.C i).extend (Q.read φ) = (D.C i).extend f) (hs : Q.StableValues φ) :
    Q.OnProjection f φ := by
  let _ := Q.finiteType
  let _ := Q.affineHom
  have hdict := heckeDictionary heckeComponent heckeRegroup adelicUnitSum adelicLevelSum
    (D.C i) Q.spectrum Q.norms Q.d (Q.read φ) φ
  obtain ⟨d₀⟩ := Q.dictionary φ 0 le_rfl
  have hi : ∀ t, (D.C i).invariant t (Q.read φ) = (D.C i).invariant t f :=
    fun t => congrArg ((A.site i).ordinary t) he
  have hr : ∀ t, D.residual i t (Q.read φ) = D.residual i t f :=
    fun t => congrArg (A.residual i t) he
  refine ⟨he, d₀.theta, d₀.omega, ?_, ?_, ?_⟩
  · intro t ht
    rw [← hi t, ← hr t]
    have hd := hdict.1 t (Q.dictionary φ t ht).some
    exact ⟨hd.1, hd.2, hs.1 t ht⟩
  · exact (hdict.2 Q.finite (Q.dictionary φ)).congr_fun fun t => (hi t.val).symm
  · exact hs.2.2.congr_fun fun t => (hr t.val).symm

theorem OnProjection.independent {f : (D.X i).D.space} {φ ψ : Q.Test}
    (hφ : Q.OnProjection f φ) (hψ : Q.OnProjection f ψ) :
    letI := Q.finiteType
    Q.spectrum.trace Q.d φ = Q.spectrum.trace Q.d ψ ∧
    Q.B.stableDiscrete Q.stability (Q.spectrum.trace Q.d) φ =
      Q.B.stableDiscrete Q.stability (Q.spectrum.trace Q.d) ψ :=
  ⟨hφ.2.2.2.2.1.unique hψ.2.2.2.2.1, hφ.2.2.2.2.2.unique hψ.2.2.2.2.2⟩

def Lifts (Q : OrdinaryChart.{r,u,v,w} D i) (H : (D.C i).Height) (f : (D.X i).D.space)
    (φ : Q.Test) : Prop :=
  ∃ k : (D.C i).part.A.D.normOne, (D.C i).part.A.project k = ((D.C i).restrict f).val ∧
    ∀ n, H.average φ.val n = k.val n

theorem HeightRead.exists_lift (h : Q.HeightRead H) (f : (D.X i).D.space) :
    ∃ φ : Q.Test, Q.Lifts H f φ := by
  obtain ⟨k, hk⟩ := ((D.C i).restrict f).property
  exact ⟨h.test k, k, hk, H.average_spread k⟩

theorem HeightRead.values (h : Q.HeightRead H) (hs : ∀ φ, Q.StableValues φ)
    (f : (D.X i).D.space) (φ : Q.Test) (hφ : Q.Lifts H f φ) : Q.OnProjection f φ := by
  obtain ⟨k, hk, ha⟩ := hφ
  exact onProjection f φ ((D.C i).extend_of_project
    (Subtype.ext ((h.project φ k ha).trans hk))) (hs φ)

end OrdinaryChart

variable {P : Diagram.Parameters.{r,u,a} A} {R : P.Radii} (h : D.Covers.{r,u,a,y} R)
  {T : ChartFamily.{r,u,v,w} D} (hl : Linked T)

include h hl in
theorem Linked.on_lifts (i : Idx) (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (H : (D.C i).Height) (hr : (T i hq).HeightRead H) (f : (D.X i).D.space) :
    let Q := T i hq
    letI := Q.finiteType
    (∃ φ, Q.Lifts H f φ) ∧ (∀ φ, Q.Lifts H f φ → Q.OnProjection f φ) ∧
    ∀ φ ψ, Q.Lifts H f φ → Q.Lifts H f ψ →
      Q.spectrum.trace Q.d φ = Q.spectrum.trace Q.d ψ ∧
      Q.B.stableDiscrete Q.stability (Q.spectrum.trace Q.d) φ =
        Q.B.stableDiscrete Q.stability (Q.spectrum.trace Q.d) ψ := by
  have hv := hr.values (hl.stable h.inputs i hq) f
  exact ⟨hr.exists_lift f, hv, fun φ ψ a b => (hv φ a).independent (hv ψ b)⟩

end HeckeDiagram

open HeckeDiagram

/-- Connected comparison on every component test, and agreement after
summing the invariant and stable forms with any compact height lift. -/
def HeckeHeightReadStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    (D : HeckeDiagram A) {P : Diagram.Parameters.{r,u,a} A} (R : P.Radii),
    D.Covers.{r,u,a,y} R →
    ∀ i (J : D.Principal i),
    (∀ t (ht : 0 ≤ t), J.Identity t ∧ ∀ f, D.AtComponent.{r,u,a,z} R i t ht f) ∧
    ∀ (T : ChartFamily.{r,u,v,w} D), Linked T →
      ∀ (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (H : (D.C i).Height),
        let Q := T i hq
        letI := Q.finiteType
        Q.HeightRead H → ∀ f : (D.X i).D.space,
          (∃ φ, Q.Lifts H f φ) ∧ (∀ φ, Q.Lifts H f φ → Q.OnProjection f φ) ∧
          ∀ φ ψ, Q.Lifts H f φ → Q.Lifts H f ψ →
            Q.spectrum.trace Q.d φ = Q.spectrum.trace Q.d ψ ∧
            Q.B.stableDiscrete Q.stability (Q.spectrum.trace Q.d) φ =
              Q.B.stableDiscrete Q.stability (Q.spectrum.trace Q.d) ψ

end Langlands.Stabilization.Global
