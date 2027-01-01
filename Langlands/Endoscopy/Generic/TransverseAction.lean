import Langlands.Endoscopy.Generic.TransverseExponential
import Langlands.Endoscopy.Generic.TransversePairing
import Langlands.Endoscopy.Weighted.ToralOrbitClosed

/-! # Transport of the adjoint action and invariant parameters -/

noncomputable section
open _root_.CategoryTheory _root_.AlgebraicGeometry Filter LieAlgebra
open scoped _root_.CategoryTheory.MonObj _root_.Topology
namespace Langlands.Endoscopy.Generic.Transverse
open GroupScheme Weighted Weighted.RationalLie LieKernel
open scoped GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

section Norms
variable (F V : Type) [NontriviallyNormedField F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- The coordinate maximum norm. -/
@[instance_reducible] def coordNorm : NormedAddCommGroup V :=
  let i := (Module.finBasis F V).equivFun
  NormedAddCommGroup.induced V _ i i.injective

@[instance_reducible] def coordSpace : letI := coordNorm F V; NormedSpace F V := by
  let i := (Module.finBasis F V).equivFun
  let := coordNorm F V
  refine { (inferInstance : Module F V) with norm_smul_le := fun a x => ?_ }
  change ‖i (a • x)‖ ≤ ‖a‖ * ‖i x‖
  rw [map_smul,norm_smul]

theorem coordUltra [IsUltrametricDist F] : letI := coordNorm F V; IsUltrametricDist V := by
  let i := (Module.finBasis F V).equivFun
  let := coordNorm F V
  refine ⟨fun x y z => ?_⟩
  exact dist_triangle_max (i x) (i y) (i z)

end Norms

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {V : Type} [AddCommGroup V] [Module F V]

/-- Pull back the adjoint action in linear coordinates. -/
@[instance_reducible] def action (i : V ≃ₗ[F] Space G) : DistribMulAction (rationalPoints G) V where
  smul k z := i.symm (conjugation G k (i z))
  one_smul z := by
    change i.symm ((1 : rationalPoints G) • i z) = z
    rw [one_smul,i.symm_apply_apply]
  mul_smul k l z := by
    change i.symm ((k * l) • i z) = i.symm (k • i (i.symm (l • i z)))
    rw [mul_smul,i.apply_symm_apply]
  smul_zero k := by
    change i.symm (conjugation G k (i 0)) = 0
    exact (i.symm.toLinearMap.comp ((conjugation G k).toLinearMap.comp i.toLinearMap)).map_zero
  smul_add k v w := by
    change i.symm (conjugation G k (i (v+w))) = i.symm _ + i.symm _
    exact (i.symm.toLinearMap.comp ((conjugation G k).toLinearMap.comp i.toLinearMap)).map_add v w

theorem action_map (i : V ≃ₗ[F] Space G) (k : rationalPoints G) (v : V) :
    letI := action i; i (k • v) = conjugation G k (i v) := i.apply_symm_apply _

theorem action_comm (i : V ≃ₗ[F] Space G) :
    letI := action i; SMulCommClass (rationalPoints G) F V := by
  let := action i
  constructor
  intro k a v
  apply i.injective
  rw [action_map,i.map_smul,i.map_smul,action_map]
  exact (conjugation G k).map_smul a (i v)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace V] [IsModuleTopology F V]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem action_cont (i : V ≃ₗ[F] Space G) :
    letI := action i; ContinuousConstSMul (rationalPoints G) V := by
  let := action i
  constructor
  intro k
  have := IsModuleTopology.isTopologicalAddGroup F V
  have := IsModuleTopology.toContinuousSMul F V
  exact IsModuleTopology.continuous_of_linearMap
    (i.symm.toLinearMap.comp ((conjugation G k).toLinearMap.comp i.toLinearMap))

/-- Use the full family of continuous invariant scalar functions. -/
theorem parameters (i : V ≃ₗ[F] Space G) :
    let := action i
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (χ : V → Z),
      Continuous χ ∧ (∀ (k : rationalPoints G) v, χ (k • v) = χ v) ∧
      ∀ v, χ v = χ 0 → LieTrace.NullDirection G (i v) := by
  let := action i
  let I := {p : Space G → F // Continuous p ∧ ∀ (k : rationalPoints G) x, p (k • x) = p x}
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have hi := IsModuleTopology.continuous_of_linearMap i.toLinearMap
  refine ⟨I → F,inferInstance,inferInstance,fun v p => p.val (i v),
    continuous_pi fun p => p.2.1.comp hi,?_,?_⟩
  · intro k v
    funext p
    change p.val (i (k • v)) = p.val (i v)
    rw [action_map]
    exact p.2.2 k (i v)
  · intro v hv p hp h
    exact (congrFun hv (⟨p,hp,h⟩ : I)).trans (congrArg p i.map_zero)

/-- The operator norm of the change from identity tends to zero. -/
theorem small [IsAffine G.X.left] :
    letI := LocalGalois.localNormedField F
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
      [IsUltrametricDist E] (i : E ≃ₗ[F] Space G),
      ∀ᶠ k in 𝓝 (1 : rationalPoints G), ∀ z, ‖i.symm (conjugation G k (i z))‖ ≤ ‖z‖ := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  intro E _ _ _ _ i
  let f (k : rationalPoints G) :=
    (i.symm.toLinearMap.comp ((conjugation G k).toLinearMap.comp i.toLinearMap)).toContinuousLinearMap
  have : IsModuleTopology F E := isModuleTopologyOfFiniteDimensional
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : ContinuousSMul (rationalPoints G) (Space G) := adjoint_continuous G
  have hc : Continuous f := continuous_clm_apply.mpr fun z =>
    (IsModuleTopology.continuous_of_linearMap i.symm.toLinearMap).comp
      (continuous_id.smul (continuous_const (y := i z)))
  have h1 (z : E) : f 1 z = z := by
    change i.symm ((1 : rationalPoints G) • i z) = z
    rw [one_smul,i.symm_apply_apply]
  filter_upwards [hc.continuousAt (Metric.ball_mem_nhds (f 1) zero_lt_one)] with k hk
  rw [Set.mem_preimage,Metric.mem_ball,dist_eq_norm] at hk
  intro z
  have h := (f k - f 1).le_of_opNorm_le hk.le z
  rw [sub_apply,h1,one_mul] at h
  change ‖f k z‖ ≤ ‖z‖
  calc
    _ = ‖f k z - z + z‖ := by rw [sub_add_cancel]
    _ ≤ _ := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h le_rfl)

/-- Restrict the adjoint series to a Lie subalgebra on which the group
point acts by the indicated Lie equivalence. -/
theorem subseries [IsAffine G.X.left] (Y : LieSubalgebra F (Space G))
    [TopologicalSpace Y] [IsModuleTopology F Y] (x : Y) (u : rationalPoints G)
    (he : IsLieExponential G x u) (g : Y ≃ₗ⁅F⁆ Y)
    (hg : ∀ y : Y, (g y : Space G) = conjugation G u y) (y : Y) :
    HasSum (fun n : ℕ => (n.factorial : F)⁻¹ • ((ad F Y x ^ n) y)) (g y) := by
  obtain ⟨p,hp⟩ := Y.toSubmodule.subtype.exists_leftInverse_of_injective Y.toSubmodule.ker_subtype
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup F Y
  let P : Space G →L[F] Y := ⟨p,IsModuleTopology.continuous_of_linearMap p⟩
  have hP (z : Y) : P z = z := DFunLike.congr_fun hp z
  have hm (n : ℕ) : (ad F (Space G) (x : Space G) ^ n) (y : Space G) =
      (((ad F Y x ^ n) y : Y) : Space G) := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih]
      rfl
  have h := (adjointSeries G he y).mapL P
  rw [← hg,hP] at h
  simpa only [map_smul,hm,hP] using h

open private Langlands.Endoscopy.LieTrace.NullDirection.center_fixed from
  Langlands.Endoscopy.LieTrace.NullTripleProof

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem centerPointwise [CharZero F] (hG : IsConnectedReductive G) (k : rationalPoints G)
    (x : Space G) (hx : x ∈ (LieAlgebra.center F (Space G) : Submodule F (Space G))) :
    conjugation G k x = x := Langlands.Endoscopy.LieTrace.NullDirection.center_fixed hG k x hx

end Langlands.Endoscopy.Generic.Transverse
