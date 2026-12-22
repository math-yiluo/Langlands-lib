import Langlands.Endoscopy.Weighted.LeadingConvergence
import Langlands.Endoscopy.Weighted.LeadingFaceWeight
import Langlands.Endoscopy.Weighted.FacetCellExpansion

/-! # Convergence of the individual face integrals -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {M : Chart S P}
open scoped GeometricLie
attribute [local instance] lieSpaceTop

local notation "Ω" => SeparableClosure F

private theorem orbit_space_properties (C : Chart R P) :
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

variable {Y : Inherited t S W v₀ e P} {Z : ToralPoint D (AlgebraicClosure k)}
  {o : Y.LeadingInput d Z} {u : Transport T k} {w₀ w : ToralPoint D ℚ}
  {H : Centralized o u w₀} {J : Residual t v} {JH : Residual u w}

/-- The residual element still lies on the indicated geometric torus. -/
theorem Centralized.toral_y (H : Centralized o u w₀) : (H.H.M.rechart H.h).IsToralVector H.y := by
  obtain ⟨_, X₀, _, _, hx⟩ := o.toral
  refine ⟨B.geometricPoint X₀, ?_⟩
  have : Mono H.i.hom.hom := H.levi_closed.mono_overHom
  apply Lie.targetMapLinear_injective H.i Ω
  rw [H.torus, ← hx, ← H.residual]
  exact lieKernelHomLinear_map H.i (Algebra.ofId F Ω) H.y

theorem Centralized.closed_orbit (H : Centralized o u w₀) :
    IsClosed (orbit (rationalPoints H.H.C.G) (Lie.targetMapLinear H.H.i F H.y)) :=
  RationalLie.closed_orbit_semisimple_local _ (H.toral_y.semisimple.map H.H.i)

variable [FiniteDimensional ℝ V]

namespace Parabolic

variable (W₁ : Y.Parabolic T q) (z : RationalLie.Space Y.M.G)
    (hz : stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) ≤
      (rationalPoints.map Y.i).range)
    (hL : W₁.centralizer z ≤ (rationalPoints.map W₁.j).range)

theorem orbitWeight_mk (g : rationalPoints Y.C.G) :
    W₁.orbitWeight z hz hL (Quotient.mk _ g) = W₁.faceWeight g := by
  unfold orbitWeight
  rw [descend_mk, weight_mk, map_one, one_mul]

theorem locallyConstant_orbitWeight : IsLocallyConstant (W₁.orbitWeight z hz hL) := by
  apply locallyConstant_of_open_right _ (K := Y.base.model.integralPoints)
    Y.base.model.isOpen_integralPoints_localField
  intro g a ha
  rw [orbitWeight_mk, orbitWeight_mk]
  unfold faceWeight
  simp only [LocalParabolics.vertex, LocalParabolic.height_mul_of_mem_integralPoints _ _ ha]

variable (U : Y.At J) (φ : t.grade v d → ℂ) (Φ : rationalPoints Y.C.G → ℂ)
    (hΦ : ∀ l b g, Φ (rationalPoints.map W₁.l l * W₁.unipotent b * g) = Φ g)

/-- The integrand of one cell expansion before multiplication by the discriminant. -/
def faceIntegrand (p : LeftQuotient (stabilizer (rationalPoints Y.C.G)
    (Lie.targetMapLinear Y.i F z))) : ℂ :=
  orbitFunction (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z)
    (Y.f.inflate (U.compact.range_eq d) φ) p * (W₁.orbitWeight z hz hL p : ℂ) *
      W₁.orbitDescend z hz Φ hΦ p

/-- A lattice test restricts the integral to a compact subset of a closed orbit. -/
theorem integrable_faceIntegrand (m : OrbitMeasure Y.base.model (Lie.targetMapLinear Y.i F z))
    (hclosed : IsClosed (orbit (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z)))
    (hconst : IsLocallyConstant (W₁.orbitDescend z hz Φ hΦ)) :
    Integrable (W₁.faceIntegrand z hz hL U φ Φ hΦ) m.ν := by
  let x := Lie.targetMapLinear Y.i F z
  let f := Y.f.inflate (U.compact.range_eq d) φ
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have := rationalPoint_t2Space F Y.C.G
  have := rationalPoint_locallyCompactSpace F Y.C.G
  have := rationalPoint_secondCountableTopology F Y.C.G
  have := leftQuotient_locallyCompactSpace (stabilizer (rationalPoints Y.C.G) x)
  have := m.compatible.regular
  have := (orbit_space_properties Y.C).1
  have := (orbit_space_properties Y.C).2
  have := RationalLie.adjoint_continuous Y.C.G
  have he := RationalLie.closedOrbitEmbedding _ x hclosed
  have hcomp : orbitFunction (rationalPoints Y.C.G) x f =
      f ∘ orbitFunction (rationalPoints Y.C.G) x id := by
    funext p
    induction p using Quotient.inductionOn with | h g => rfl
  have hf : Continuous f := (Y.f.locallyConstant_inflate (U.compact.range_eq d) φ).continuous
  have ha : Continuous (W₁.faceIntegrand z hz hL U φ Φ hΦ) := by
    unfold faceIntegrand
    rw [hcomp]
    exact ((hf.comp he.continuous).mul
      (Complex.continuous_ofReal.comp (W₁.locallyConstant_orbitWeight z hz hL).continuous)).mul hconst.continuous
  apply ha.integrable_of_hasCompactSupport
  have hk := (latticeTopology Y.f v d).2.1
  refine (he.isCompact_preimage hk).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (hk.isClosed.preimage he.continuous))
  intro p hp
  by_contra h
  apply hp
  have h₀ : f (orbitFunction (rationalPoints Y.C.G) x id p) = 0 := dite_eq_right h
  unfold faceIntegrand
  rw [hcomp, Function.comp_apply, h₀, zero_mul, zero_mul]

end Parabolic
end Inherited

namespace LeadingFan.Pair
open ActionOrbital

variable {Y : Inherited t S W v₀ e P} {Z : ToralPoint D (AlgebraicClosure k)}
  {o : Y.LeadingInput d Z} {u : Transport T k} {w₀ w : ToralPoint D ℚ}
  {H : Inherited.Centralized o u w₀} {J : Residual t v} {JH : Residual u w}
  [FiniteDimensional ℝ V] {f : LeadingFan t S u e}
  {C : CentralizerChambers Y.base.model H.H.base.model H.j Y.i H.H.i f.r f.R₀ f.b f.a}
  {Q : Finset (t.flat e ∅)} (Dq : f.Pair H C Q) (U : Y.At J)
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance tg [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
private local instance qm [LocallyOfFiniteType G.X.hom] (A : Subgroup (rationalPoints G)) :
    MeasurableSpace (LeftQuotient A) := borel _

include Dq in
/-- On a common right neighborhood the centralizer height stays fixed and
all variation of the position representative lies in the original compact. -/
theorem integrable_offset (hInv : HeightDifferenceInvariantStatement.{u})
    (l₀ : rationalPoints Y.M.G) (s : rationalPoints Y.C.G)
    (D₀ : H.H.At JH) (ψ : u.grade w d → ℂ) {T₁ p₁ : Set D.I} (W₁ : H.H.Parabolic T₁ p₁)
    (hL : W₁.centralizer H.y ≤ (rationalPoints.map W₁.j).range)
    (hΦ : ∀ l b g, C.offsetFactor Q U.compact.K l₀ s
      (rationalPoints.map W₁.l l * W₁.unipotent b * g) = C.offsetFactor Q U.compact.K l₀ s g) :
    Integrable (W₁.faceIntegrand H.y H.stabilizes hL D₀ ψ
      (C.offsetFactor Q U.compact.K l₀ s) hΦ) H.measure.ν := by
  refine W₁.integrable_faceIntegrand H.y H.stabilizes hL D₀ ψ _ hΦ H.measure H.closed_orbit ?_
  let j := (MulAut.conj s⁻¹).toMonoidHom.comp (rationalPoints.map H.j)
  have hj : ∀ a, j a = s⁻¹ * rationalPoints.map H.j a * s := by
    intro a
    simp [j]
  have hjc : Continuous j := by
    simp_rw [show ⇑j = fun a => s⁻¹ * rationalPoints.map H.j a * s from funext hj]
    exact (continuous_const.mul (continuous_rationalPointMap F H.j.hom.hom)).mul continuous_const
  let K := H.H.base.model.integralPoints ⊓ U.compact.K.comap j
  have ho : IsOpen (K : Set (rationalPoints H.H.C.G)) :=
    H.H.base.model.isOpen_integralPoints_localField.inter (U.compact.isOpen.preimage hjc)
  apply locallyConstant_of_open_right _ ho
  intro g a ha
  unfold Inherited.Parabolic.orbitDescend
  rw [descend_mk, descend_mk]
  have he : rationalPoints.map H.j (g * a) * s = rationalPoints.map H.j g * s * j a := by
    rw [map_mul, hj]
    group
  have he' : rationalPoints.map H.j g * s = rationalPoints.map H.j g * s * 1 := (mul_one _).symm
  rw [Dq.offsetFactor_eq U hInv l₀ s (g * a) _ _ ha.2 he,
    Dq.offsetFactor_eq U hInv l₀ s g _ _ (U.compact.K.one_mem) he']
  unfold Inherited.Parabolic.heightVector
  rw [LocalParabolic.height_mul_of_mem_integralPoints _ _ ha.1]

end LeadingFan.Pair
end Langlands.Endoscopy.Weighted.Facet
