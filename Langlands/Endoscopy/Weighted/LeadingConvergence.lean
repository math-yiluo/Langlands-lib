import Langlands.Endoscopy.Weighted.LeadingPullback
import Langlands.Endoscopy.Weighted.FacetLatticeTopologyProof
import Langlands.Endoscopy.Weighted.FacetHeightMass
import Langlands.Endoscopy.Weighted.CoverIntegrability
import Langlands.Endoscopy.Weighted.SemisimpleLieOrbit
import Langlands.GroupScheme.Adjoint.CenterQuotientLinearAlgebra
import Langlands.GroupScheme.Lie.SplitTorusSemisimple
import Langlands.GroupScheme.Lie.SemisimplePrimePowerReplacement

/-! # Convergence on a toral orbit with a finite grade test -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {M : Chart S P}
open _root_.Polynomial
open scoped GeometricLie Matrix
attribute [local instance] lieSpaceTop

local notation "Ω" => SeparableClosure F

/-- A rational vector lying on the torus specified by the chart over the
separable closure. No choice of descent of the torus is required. -/
def Chart.IsToralVector (C : Chart R P) (x : RationalLie.Space C.G) : Prop :=
  ∃ X : ToralPoint D Ω, (GeometricLie.extend Ω C.G x).val = C.expand (X, 0)

private theorem matrix_conj {K : Type u} [Field K] {n : ℕ}
    (m : GL (Fin n) K) (a : Matrix (Fin n) (Fin n) K)
    (ha : Lie.IsGeometricallySemisimpleMatrix a) :
    Lie.IsGeometricallySemisimpleMatrix
      ((m : Matrix (Fin n) (Fin n) K) * a * (↑m⁻¹ : Matrix (Fin n) (Fin n) K)) := by
  apply Lie.isGeometricallySemisimpleMatrix_of_separable_aeval_eq_zero _
    (SeparableSlice.separable_minpoly ha)
  rw [CenterQuotient.aeval_units_conj, minpoly.aeval, mul_zero, zero_mul]

theorem Chart.IsToralVector.semisimple {C : Chart R P} {x : RationalLie.Space C.G}
    (hx : C.IsToralVector x) : Lie.IsSemisimpleElement C.G x.toMul := by
  obtain ⟨X, hX⟩ := hx
  obtain ⟨ξ, _, hξ⟩ := C.toral X
  intro n ρ
  have ht := (Lie.isSemisimpleElement_of_isSplitTorus C.p.toSplitPinning.isSplitTorus ξ).map
    C.p.toSplitPinning.inclusion n (ρ.baseChange (algebraBaseMap F Ω))
  rw [MatrixRepresentation.tangentMatrix_baseChange] at ht
  have hy : Lie.IsGeometricallySemisimpleMatrix
      (ρ.tangentMatrix Ω (GeometricLie.extend Ω C.G x).val.toMul) := by
    rw [hX, hξ]
    let y := Lie.kernelBaseChangeLinearEquiv F Ω C.G Ω (Ngo.toralVector C.p.toSplitPinning ξ)
    change Lie.IsGeometricallySemisimpleMatrix
      (ρ.tangentMatrix Ω (lieKernelConjugation C.G C.g y.toMul))
    rw [ρ.tangentMatrix_conjugation]
    exact matrix_conj _ _ ht
  change Lie.IsGeometricallySemisimpleMatrix
    (ρ.tangentMatrix Ω (lieKernelMap C.G (Algebra.ofId F Ω) x.toMul)) at hy
  rw [MatrixRepresentation.tangentMatrix_naturality] at hy
  apply Lie.isGeometricallySemisimpleMatrix_of_separable_aeval_eq_zero _ _
    (minpoly.aeval F (ρ.tangentMatrix F x.toMul))
  rw [← separable_map (algebraMap F Ω), SeparableSlice.minpoly_map]
  exact SeparableSlice.separable_minpoly hy

theorem Chart.IsToralVector.add {C : Chart R P} {x y : RationalLie.Space C.G}
    (hx : C.IsToralVector x) (hy : C.IsToralVector y) : C.IsToralVector (x + y) := by
  obtain ⟨X, hX⟩ := hx
  obtain ⟨Y, hY⟩ := hy
  refine ⟨X + Y, ?_⟩
  change lieKernelMapLinear C.G (Algebra.ofId F Ω) (x + y) = _
  rw [map_add]
  change (GeometricLie.extend Ω C.G x).val + (GeometricLie.extend Ω C.G y).val = _
  rw [hX, hY, ← map_add, Prod.mk_add_mk, zero_add]

private theorem space_properties (C : Chart R P) :
    T2Space (RationalLie.Space C.G) ∧ LocallyCompactSpace (RationalLie.Space C.G) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsModuleTopology F (RationalLie.Space C.G) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup F (RationalLie.Space C.G)
  have := IsModuleTopology.toContinuousSMul F (RationalLie.Space C.G)
  let b := Lie.coordinateEquiv (Lie.finiteCoordinates C.G) F
  let e₀ : RationalLie.Space C.G ≃ₜ (Fin _ → F) :=
    { b.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap b.symm.toLinearMap }
  exact ⟨e₀.isEmbedding.t2Space, e₀.isOpenEmbedding.locallyCompactSpace⟩

theorem Chart.Coordinates.locallyConstant_inflate {C : Chart R P} (f : C.Coordinates)
    (h : (f.leading v d).range = t.grade v d) (φ : t.grade v d → ℂ) :
    IsLocallyConstant (f.inflate h φ) := by
  have := (space_properties C).1
  obtain ⟨_, hk, _, _, hf⟩ := latticeTopology f v d
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun X => ?_
  by_cases hX : X ∈ f.lattice v d
  · filter_upwards [(hf (f.leading v d ⟨X, hX⟩)).1.mem_nhds
      (show ∃ hx : X ∈ f.lattice v d, f.leading v d ⟨X, hx⟩ =
        f.leading v d ⟨X, hX⟩ from ⟨hX, rfl⟩)] with Y hY
    obtain ⟨hy, he⟩ := hY
    simp only [inflate, dite_eq_left hX, dite_eq_left hy]
    exact congrArg φ (Subtype.ext he)
  · filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hX] with Y hY
    simp only [inflate, dite_eq_right hX, dite_eq_right (show Y ∉ f.lattice v d from hY)]

namespace Inherited

open ActionOrbital

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms : MeasurableSpace (rationalPoints G) := borel _
private local instance tg [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
private local instance bs : BorelSpace (rationalPoints G) := ⟨rfl⟩
private local instance qm [LocallyOfFiniteType G.X.hom] (A : Subgroup (rationalPoints G)) :
    MeasurableSpace (LeftQuotient A) := borel _
private local instance qb [LocallyOfFiniteType G.X.hom] (A : Subgroup (rationalPoints G)) :
    BorelSpace (LeftQuotient A) := ⟨rfl⟩
private local instance rm : MeasurableSpace (t.relative e S R) := borel _
private local instance rb : BorelSpace (t.relative e S R) := ⟨rfl⟩

variable {Y : Inherited t S W v₀ e P} {Z : ToralPoint D (AlgebraicClosure k)}
  {J : Residual t v}

theorem LeadingInput.closed_orbit (o : Y.LeadingInput d Z) :
    IsClosed (orbit (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F (o.z + o.x))) := by
  obtain ⟨Z₀, X₀, _, hz, hx⟩ := o.toral
  have h₁ : (Y.M.rechart o.g).IsToralVector o.z := ⟨_, hz⟩
  have h₂ : (Y.M.rechart o.g).IsToralVector o.x := ⟨_, hx⟩
  exact RationalLie.closed_orbit_semisimple_local _ ((h₁.add h₂).semisimple.map Y.i)

variable [FiniteDimensional ℝ V]

/-- Convergence of the Arthur integrand on any closed Lie orbit whose
stabilizer lies in the Levi. -/
theorem At.integrable_of_closed (U : Y.At J) (x : RationalLie.Space Y.C.G)
    (hx : IsClosed (orbit (rationalPoints Y.C.G) x))
    (hs : stabilizer (rationalPoints Y.C.G) x ≤ (rationalPoints.map Y.i).range)
    (m : OrbitMeasure Y.base.model x) (φ : t.grade v d → ℂ) :
    let f := Y.f.inflate (U.compact.range_eq d) φ
    let V₀ := Y.parabolics.vertices (Y.M.project t e Y.height R) _ hs
    let a := arthurIntegrand MeasureTheory.volume V₀ (orbitFunction (rationalPoints Y.C.G) x f)
    Measurable a ∧ Integrable a m.ν := by
  intro f V₀ a
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have := rationalPoint_t2Space F Y.C.G
  have := rationalPoint_locallyCompactSpace F Y.C.G
  have := rationalPoint_secondCountableTopology F Y.C.G
  have := leftQuotient_locallyCompactSpace (stabilizer (rationalPoints Y.C.G) x)
  have := m.compatible.regular
  have := (space_properties Y.C).1
  have := (space_properties Y.C).2
  have := RationalLie.adjoint_continuous Y.C.G
  have he := RationalLie.closedOrbitEmbedding _ x hx
  have hw : IsLocallyConstant (fun q => (arthurWeight MeasureTheory.volume (V₀ q) : ℂ)) := by
    apply locallyConstant_of_open_right _ (K := Y.base.model.integralPoints)
      Y.base.model.isOpen_integralPoints_localField
    intro g a ha
    dsimp only [V₀]
    rw [LocalParabolics.weight_vertices, LocalParabolics.weight_vertices]
    congr 2
    funext i
    unfold LocalParabolics.vertex
    rw [LocalParabolic.height_mul_of_mem_integralPoints _ _ ha]
  have hcomp : orbitFunction (rationalPoints Y.C.G) x f =
      f ∘ orbitFunction (rationalPoints Y.C.G) x id := by
    funext q
    induction q using Quotient.inductionOn with | h g => rfl
  have hf : Continuous f := (Y.f.locallyConstant_inflate (U.compact.range_eq d) φ).continuous
  have ha : Continuous a := by
    unfold a arthurIntegrand
    rw [hcomp]
    exact hw.continuous.mul (hf.comp he.continuous)
  refine ⟨ha.measurable, ha.integrable_of_hasCompactSupport ?_⟩
  have hk := (latticeTopology Y.f v d).2.1
  refine (he.isCompact_preimage hk).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (hk.isClosed.preimage he.continuous))
  intro q hq
  by_contra h
  apply hq
  have h₀ : f (orbitFunction (rationalPoints Y.C.G) x id q) = 0 := dite_eq_right h
  unfold a arthurIntegrand
  rw [hcomp, Function.comp_apply, h₀, mul_zero]

/-- The two analytic hypotheses of `Centralized.Aligned.sum_positions`
hold for every leading input and every test on the finite grade. -/
theorem LeadingInput.converges (o : Y.LeadingInput d Z) (U : Y.At J) (φ : t.grade v d → ℂ) :
    Centralized.Converges o U φ :=
  U.integrable_of_closed _ o.closed_orbit o.stabilizes o.measure φ

end Inherited

end Langlands.Endoscopy.Weighted.Facet
