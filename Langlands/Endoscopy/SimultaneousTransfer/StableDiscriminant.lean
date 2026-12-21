import Langlands.Endoscopy.SimultaneousTransfer.StableTransport
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.Endoscopy.Weighted.OrbitalSlicesProof
import Langlands.GroupScheme.Lie.AdjointTangentBracket
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.GroupScheme.Rational.CompactMatrixIntegrality
import Langlands.GroupScheme.JordanComponents.ClosedLift

/-! # Local constancy of the projected discriminant along the slice -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology Matrix
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances
namespace RegularSlice
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

variable {F : Type u} [Field F] {J H : GroupScheme (Spec (CommRingCat.of F))}
  {φ : J ≅ J} {θ : H ≅ H} {p q : Regular φ}

private theorem Same.ker_le [IsAffineHom J.X.hom] (h : Same p q) :
    LinearMap.ker (LinearMap.id - adjointDifferential φ p.val) ≤
      LinearMap.ker (LinearMap.id - adjointDifferential φ q.val) := by
  obtain ⟨m⟩ := p.property
  have : IsCommMonObj m.Z.X := m.commutative
  have hfix : m.i ≫ (adjointAt φ p.val).hom = m.i :=
    (range_le_endomorphismFixedSubgroup_iff _ m.i).mp m.represents.2.le
  obtain ⟨u, hu⟩ := (show q.val * p.val⁻¹ ∈ (rationalPoints.map m.i).range by
    rw [(schemeCentralizer J φ p.val m.Z m.i m.represents).1]; exact h)
  have hmul : q.val = (u ≫ m.i.hom.hom) * p.val := by
    change q.val = rationalPoints.map m.i u * p.val
    rw [hu, inv_mul_cancel_right]
  have hi : (m.Z.innerIso u).hom = 𝟙 m.Z := by
    apply hom_ext_points
    intro T x
    rw [comp_innerIso_hom, mul_comm (constantPoint m.Z u T) x, mul_assoc, mul_inv_cancel, mul_one]
    rfl
  have hq : m.i ≫ (adjointAt φ q.val).hom = m.i := by
    rw [hmul, adjointAt, Iso.trans_hom, innerIso_mul_hom, ← Category.assoc φ.hom]
    change m.i ≫ (adjointAt φ p.val).hom ≫ _ = m.i
    rw [← Category.assoc, hfix, ← innerIso_hom_comp, hi, Category.id_comp]
  rw [fixedTangent J φ p.val m.Z m.i m.represents]
  rintro _ ⟨X, rfl⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, adjointDifferential,
    ← targetMapLinear_comp_apply, Category.assoc, hq, sub_self]

variable [IsAffineHom H.X.hom]

private theorem Same.project_ker_le [CharZero F] (h : Same p q) (E : Auxiliary θ φ) :
    LinearMap.ker (LinearMap.id - adjointDifferential θ (E.project p.val)) ≤
      LinearMap.ker (LinearMap.id - adjointDifferential θ (E.project q.val)) := by
  have hJ := E.upstairs.isConnectedReductive
  have : IsAffineHom J.X.hom := hJ.isAffineHom
  have : Smooth J.X.hom := hJ.smooth
  have : Smooth H.X.hom := E.downstairs.isConnectedReductive.smooth
  have : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : IsClosedImmersion E.i.hom.hom.left := E.closed
  have : Mono E.i.hom.hom := Over.mono_of_mono_left _
  have hπs : Smooth E.π.hom.hom.left :=
    E.quotient.smooth_of_smooth_kernel ⟨inferInstance, rfl⟩ E.induced.isTorus.smooth
  let D := LinearMap.id - adjointDifferential φ p.val
  have hcomm (y : rationalPoints J) (V : Additive (lieKernel J F)) :
      Lie.targetMapLinear E.π F (adjointDifferential φ y V) =
        adjointDifferential θ (E.project y) (Lie.targetMapLinear E.π F V) := by
    rw [adjointDifferential, adjointDifferential, ← targetMapLinear_comp_apply,
      E.adjointAt_hom_comp_π, targetMapLinear_comp_apply]
  intro Y hY
  obtain ⟨X, rfl⟩ := Lie.targetMapLinear_surjective_of_smooth E.π F hπs Y
  have hDX : D X ∈ LinearMap.ker (Lie.targetMapLinear E.π F) := by
    dsimp only [D]
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub,
      LinearMap.id_apply, hcomm]
    exact LinearMap.mem_ker.mp hY
  rw [← lie_range_kernelι_eq_ker_targetMapLinear, E.quotient.2.2.2,
    SubgroupFunctor.lie_eq_range _ _ E.i ⟨inferInstance, rfl⟩] at hDX
  obtain ⟨c, hc⟩ := hDX
  have hDD : D (D X) = 0 := by
    rw [← hc]
    dsimp only [D]
    rw [LinearMap.sub_apply, LinearMap.id_apply, adjointDifferential,
      ← targetMapLinear_comp_apply, E.i_comp_adjointAt_hom, sub_self]
  obtain ⟨m⟩ := p.property
  have hX := m.semisimple.ker_displacement hJ E.innerUp.finiteGeometricOuterOrder X hDD
  have ht := LinearMap.mem_ker.mp (h.ker_le (LinearMap.mem_ker.mpr hX))
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, ← hcomm, ← map_sub]
  exact (congrArg (Lie.targetMapLinear E.π F) ht).trans (map_zero _)

private theorem det_from_lifts {V : Type u} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (a : Module.End F V) (K : Submodule F V) (hk : K = LinearMap.ker (LinearMap.id - a))
    {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n F (V ⧸ K))
    (x : n → V) (hx : ∀ j, K.mkQ (x j) = b j) :
    (Matrix.of fun i j => b.repr (K.mkQ (x j - a (x j))) i).det = movingDet a := by
  subst K
  let K := LinearMap.ker (LinearMap.id - a)
  have h : K ≤ K.comap (LinearMap.id - a) := by
    intro v hv
    change (LinearMap.id - a : Module.End F V) v ∈ K
    rw [LinearMap.mem_ker.mp hv]
    exact K.zero_mem
  let A := K.mapQ K (LinearMap.id - a) h
  change _ = LinearMap.det A
  rw [← LinearMap.det_toMatrix b]
  congr 1
  ext i j
  rw [Matrix.of_apply, LinearMap.toMatrix_apply, ← hx j]
  rfl

private theorem continuous_det {V : Type u} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [TopologicalSpace F] [IsTopologicalRing F] {B : Type*} [TopologicalSpace B]
    (a : B → Module.End F V) (ha : ∀ x : V, ∀ l : V →ₗ[F] F, Continuous fun y => l (a y x))
    (p : B) : ∃ d : B → F, Continuous d ∧ ∀ y, LinearMap.ker (LinearMap.id - a p) =
      LinearMap.ker (LinearMap.id - a y) → d y = movingDet (a y) := by
  let K := LinearMap.ker (LinearMap.id - a p)
  let b := Module.finBasis F (V ⧸ K)
  choose x hx using fun j => K.mkQ_surjective (b j)
  refine ⟨fun y => (Matrix.of fun i j => b.repr (K.mkQ (x j - a y (x j))) i).det, ?_,
    fun y h => det_from_lifts (a y) K h b x hx⟩
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  let l := (b.coord i).comp K.mkQ
  change Continuous (fun y => l (x j - a y (x j)))
  simp only [map_sub]
  exact continuous_const.sub (ha (x j) l)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]

private theorem continuous_adjoint (θ : H ≅ H) (x : Additive (lieKernel H F))
    (l : Additive (lieKernel H F) →ₗ[F] F) :
    Continuous (fun y => l (adjointDifferential θ y x)) := by
  let c := Lie.finiteCoordinates H
  let e := Lie.coordinateEquiv c F
  let ρ := Lie.adjointRepresentation c
  let z := Lie.targetMapLinear θ.hom F x
  have h (y : rationalPoints H) : e (adjointDifferential θ y x) =
      (ρ.rationalMatrix y).val *ᵥ e z := by
    have he : H.constantPoint y (ringTest F F) = rationalPointEquiv F H.X y := by
      apply RingPoint.ext
      change (ringTest F F).hom ≫ y.left = (rationalPointEquiv F H.X y).left
      rw [rationalPointEquiv_left]
      change Spec.algebraMap F F ≫ y.left = y.left
      simp [Spec.algebraMap]
    rw [adjointDifferential, adjointAt, Iso.trans_hom, targetMapLinear_comp_apply,
      Lie.targetMapLinear_innerIso, JordanComponents.rationalMatrix_eq_affineMatrix, ← he]
    exact (Lie.adjointRepresentation_affineAction c (CommAlgCat.of F F)
      (H.constantPoint y (ringTest F F)) z).symm
  have hm : Continuous (fun y : rationalPoints H => (ρ.rationalMatrix y).val) :=
    continuous_matrix fun i j => ρ.continuous_rationalMatrix_entry i j
  have hl : Continuous (l.comp e.symm.toLinearMap) := IsModuleTopology.continuous_of_linearMap _
  convert hl.comp (hm.matrix_mulVec (continuous_const (y := e z))) using 1
  funext y
  simp only [Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, ← h,
    LinearEquiv.symm_apply_apply]

/-- The projected discriminant is constant for sufficiently close points on the slice. -/
theorem discriminant_near [CharZero F] [IsAffine J.X.left] (E : Auxiliary θ φ) (p : Regular φ)
    (P : E.Projection p) : ∀ᶠ y in 𝓝 p.val, ∀ q : Regular φ, q.val = y → Same p q →
      sqrtDiscriminant θ (E.project q.val) = sqrtDiscriminant θ (E.project p.val) := by
  have : IsAffineHom J.X.hom := E.upstairs.isConnectedReductive.isAffineHom
  obtain ⟨d, hd, he⟩ := continuous_det (adjointDifferential θ) (continuous_adjoint θ)
    (E.project p.val)
  have h0 : d (E.project p.val) ≠ 0 := by
    rw [he _ rfl]
    exact P.semisimple.movingDet_ne_zero E.downstairs.isConnectedReductive
      E.innerDown.finiteGeometricOuterOrder
  have hπ : Continuous E.project := continuous_rationalPointMap F E.π.hom.hom
  filter_upwards [((hd.comp hπ).tendsto p.val).eventually
    (Weighted.Unramified.eventually_residueNormalizedAbsoluteValue_eq h0)] with y hy
  rintro q rfl h
  have hk := le_antisymm (h.project_ker_le E) (h.symm.project_ker_le E)
  unfold sqrtDiscriminant sqrtMovingDet
  rw [← he _ hk, ← he _ rfl]
  exact congrArg (fun z : ℝ => (Real.sqrt z : ℂ)) hy

end RegularSlice
end Langlands.Endoscopy.SimultaneousTransfer
