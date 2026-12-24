import Langlands.Endoscopy.Weighted.LeadingPairedSquares
import Langlands.Endoscopy.Weighted.FacetSubsystem
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.SemigroupOrderedSemidirect

/-! # Leading centralizers in the orbit apartment -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie GeometricLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {t : Transport R k}

/-- A chart of the full stabilizer of the leading vector, together with a lift
of the residual vector in the same apartment. -/
structure Chart.CentralChart (C : Chart R P) (z x : RationalLie.Space C.G) (T : Set D.I) where
  E : Chart T P
  l : T ⊆ R
  j : E.G ⟶ C.G
  restricts : C.Restricts E l j
  rep : (Lie.elementCentralizer C.G z.toMul).IsRepresentedBy j
  y : RationalLie.Space E.G
  residual : Lie.targetMapLinear j F y = x

/-- Restrict the orbit chart to the represented centralizer, then lift the
residual element using the Lie image of that inclusion. -/
theorem Chart.centralChart (hsub : LeadingSubsystemStatement.{i,x,y,r,u})
    (hchart : SubsystemChartStatement.{i,x,y,r,u}) {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (ht : C.Realizes t) (l : T ⊆ R) {z x : RationalLie.Space C.G}
    {Z₀ X₀ : ToralPoint D B.tameField} (hz : C.ToralAt z Z₀) (hx : C.ToralAt x X₀)
    (hcent : ∀ i ∈ R, Z₀ (D.datum.root i) = 0 ↔ i ∈ T) :
    Nonempty (C.CentralChart z x T) := by
  obtain ⟨H, j, hrep, hj⟩ := Lie.elementCentralizer_isClosedRepresentable C.G z.toMul
  let : IsClosedImmersion j.hom.hom.left := hj
  have : IsAffineHom H.X.hom := by
    rw [← j.hom.hom.w]
    infer_instance
  let f := (coordinatesStatement ht).some
  have hW := C.weylUnit hp hr
  have h := (hsub f hW l z Z₀ (hz.coords f) hcent j hj hrep).1
  obtain ⟨E, e, he⟩ := hchart ht h
  have he' := hrep.precomp_iso e
  have hu := (hsub f hW l z Z₀ (hz.coords f) hcent _ he.closed he').2.1 x
  obtain ⟨y, hy, _⟩ := hu.mp (by rw [hx.coords f]; exact fun _ _ => rfl)
  exact ⟨⟨E, l, e.hom ≫ j, he, he', y, hy⟩⟩

open GroupScheme.Lie

/-- The homomorphism between the two centralizers is induced by functoriality
of conjugation on all affine tests. -/
theorem Chart.CentralChart.factor {M : Chart S P} (i : M.G ⟶ C.G)
    {z x : RationalLie.Space M.G}
    (H : C.CentralChart (Lie.targetMapLinear i F z) (Lie.targetMapLinear i F x) T)
    (L : M.CentralChart z x (S ∩ T)) : ∃ b : L.E.G ⟶ H.E.G, b ≫ H.j = L.j ≫ i := by
  have h : SubgroupFunctor.range (L.j ≫ i) ≤
      Lie.elementCentralizer C.G (Lie.targetMap i F z.toMul) := by
    intro U g hg
    obtain ⟨v, rfl⟩ := SubgroupFunctor.mem_range.mp hg
    have hv : v ≫ L.j.hom.hom ∈ (Lie.elementCentralizer M.G z.toMul).carrier U :=
      (L.rep.pointsEquiv U v).property
    intro K _ _ a
    have hc := hv K a
    rw [Grp.comp_hom_hom, ← Category.assoc v, ← Category.assoc a,
      commute_constant_iff, lieKernelMap_target, ← targetMap_conjugation]
    exact congrArg (Lie.targetMap i K) ((commute_constant_iff _ _ _).mp hc)
  exact ⟨_, H.rep.factorHom_comp _ h⟩

variable {v₀ : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {Y : Inherited t S W v₀ e P} {Z : ToralPoint D (AlgebraicClosure k)}

namespace Inherited

/-- Both leading centralizers, still charted in the orbit apartment. -/
structure OrbitCharts (o : Y.LeadingInput d Z) where
  H : o.orbitChart.CentralChart (Lie.targetMapLinear Y.i F o.z)
    (Lie.targetMapLinear Y.i F o.x) (remainingRoots R Z)
  L : (Y.M.rechart o.g).CentralChart o.z o.x (S ∩ remainingRoots R Z)
  i : L.E.G ⟶ H.E.G
  square : i ≫ H.j = L.j ≫ Y.i

theorem LeadingInput.orbitCharts (hsub : LeadingSubsystemStatement.{i,x,y,r,u})
    (hchart : SubsystemChartStatement.{i,x,y,r,u})
    (htrans : SubsystemTransportStatement.{i,x,y,r,u}) {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (o : Y.LeadingInput d Z) {s : Transport R k} (hs : o.orbitChart.Realizes s) :
    Nonempty (OrbitCharts o) := by
  obtain ⟨Z₀, X₀, h, hz, hx⟩ := o.toral
  have hz' : (Y.M.rechart o.g).ToralAt o.z Z₀ := hz
  have hx' : (Y.M.rechart o.g).ToralAt o.x X₀ := hx
  have hlevi := Y.levi.rechart o.g
  obtain ⟨H⟩ := Chart.centralChart hsub hchart hp hr hs
    (T := remainingRoots R Z) (fun _ ha => ha.1) (hz'.map hlevi) (hx'.map hlevi) h.central
  obtain ⟨_, _, hm⟩ := htrans hs hlevi
  obtain ⟨L⟩ := Chart.centralChart hsub hchart hp hr hm
    (T := S ∩ remainingRoots R Z) Set.inter_subset_left hz' hx' (fun i hi =>
      (h.central i (Y.sub hi)).trans ⟨fun ha => ⟨hi, ha⟩, fun ha => ha.2⟩)
  obtain ⟨b, hb⟩ := Chart.CentralChart.factor (C := o.orbitChart) (M := Y.M.rechart o.g)
    Y.i H L
  exact ⟨⟨H, L, b, hb⟩⟩

end Inherited

end Langlands.Endoscopy.Weighted.Facet
