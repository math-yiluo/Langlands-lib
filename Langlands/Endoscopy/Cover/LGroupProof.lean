import Langlands.Endoscopy.Cover.LGroup
import Langlands.Endoscopy.Data.CorootRestriction

/-! # Exactness of the torus L-group and conjugacy of parameter lifts -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open NormalizedTwoCocycle.Extension LocalDuality

universe u v

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {ρ : Representation ℤ Γ M} (t : TwoCocycle ρ)
  {W : Type v} [Group W] [TopologicalSpace W] (q : W →ₜ* Γ)

/-- Continuous action on the analytic dual of a locally constant integral action. -/
theorem continuousSMul_analyticDual [IsTopologicalGroup Γ] (h : IsLocallyConstant ρ) :
    ContinuousSMul Γ (AnalyticDual ρ) where
  continuous_smul := by
    apply (continuous_induced_rng (f := AnalyticDual.coordinates ρ)).mpr
    refine continuous_pi fun m => continuous_iff_continuousAt.mpr fun x => ?_
    have hloc : IsLocallyConstant (fun y : Γ × AnalyticDual ρ => ρ y.1⁻¹) :=
      h.comp_continuous continuous_fst.inv
    have hc : Continuous (fun y : Γ × AnalyticDual ρ =>
        AnalyticDual.coordinates ρ y.2 (ρ x.1⁻¹ m)) :=
      (continuous_apply _).comp ((show Continuous (AnalyticDual.coordinates ρ) from
        continuous_induced_dom).comp continuous_snd)
    apply hc.continuousAt.congr
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hloc x] with y hy
    change AnalyticDual.coordinates ρ y.2 (ρ x.1⁻¹ m) =
      AnalyticDual.coordinates ρ y.2 (ρ y.1⁻¹ m)
    rw [hy]

/-- The inclusion is closed and the quotient map is open. -/
theorem lGroup_isSES [T1Space Γ] :
    TopologicalGroup.IsSES (inl (lCocycle t)) (projection (lCocycle t)) where
  isClosedEmbedding := by
    refine ⟨Topology.IsEmbedding.of_leftInverse (fun _ => rfl)
      (continuous_left (lCocycle t)) (continuous_inl (lCocycle t)), ?_⟩
    change IsClosed (↑(inl (lCocycle t)).range : Set (TorusLGroup t))
    rw [range_inl_eq_ker_projection]
    exact isClosed_singleton.preimage (continuous_projection (lCocycle t))
  isOpenQuotientMap :=
    isOpenQuotientMap_snd.comp (homeomorphProd (lCocycle t)).isOpenQuotientMap
  mulExact := MonoidHom.mulExact_iff.mpr (range_inl_eq_ker_projection _).symm

/-- Lift a cochain to the twisted product by adjoining the specified projection. -/
def liftCochain (c : ParameterCochain t q) : ParameterLift t q :=
  ⟨⟨MonoidHom.mk' (fun w => (⟨c.val w, q w⟩ : TorusLGroup t))
      (fun w v => NormalizedTwoCocycle.Extension.ext (c.property w v) (map_mul q w v)),
    (homeomorphProd (lCocycle t)).symm.continuous.comp
      (c.val.continuous.prodMk q.continuous)⟩, fun _ => rfl⟩

/-- Take the first coordinate of an L-homomorphism. -/
def liftCoordinate (φ : ParameterLift t q) : ParameterCochain t q :=
  ⟨⟨fun w => (φ.val w).left, (continuous_left _).comp φ.val.continuous⟩, by
    intro w v
    change (φ.val (w * v)).left = _
    rw [map_mul, mul_left]
    have e : ∀ w, (φ.val w).right = q w := φ.property
    rw [e, e]
    rfl⟩

/-- Coordinates give inverse bijections on representatives. -/
def parameterEquiv : ParameterCochain t q ≃ ParameterLift t q where
  toFun := liftCochain t q
  invFun := liftCoordinate t q
  left_inv _ := Subtype.ext (ContinuousMap.ext fun _ => rfl)
  right_inv φ := Subtype.ext (ContinuousMonoidHom.ext fun w =>
    NormalizedTwoCocycle.Extension.ext rfl (φ.property w).symm)

private theorem conjugation (a : AnalyticDual ρ) (x : TorusLGroup t) :
    inl (lCocycle t) a * x * (inl (lCocycle t) a)⁻¹ =
      (⟨a * x.left * (x.right • a⁻¹), x.right⟩ : TorusLGroup t) := by
  rw [← map_inv]
  apply NormalizedTwoCocycle.Extension.ext <;> simp

theorem boundary_iff_conjugate (c d : ParameterCochain t q) :
    DiffersByBoundary t q c d ↔
      DualConjugate t q (parameterEquiv t q c) (parameterEquiv t q d) := by
  unfold DiffersByBoundary DualConjugate
  refine exists_congr fun a => forall_congr' fun w => ?_
  rw [conjugation]
  exact ⟨fun h => NormalizedTwoCocycle.Extension.ext h rfl,
    fun h => congrArg NormalizedTwoCocycle.Extension.left h⟩

/-- These conclusions require only local constancy of the action and cocycle. -/
theorem lGroupAt [T1Space Γ] [IsTopologicalGroup Γ] (h : IsLocallyConstant ρ) :
    LGroupAt t q := by
  let := continuousSMul_analyticDual h
  refine ⟨topologicalGroup _ ?_, lGroup_isSES t, parameterEquiv t q, fun _ _ => rfl,
    boundary_iff_conjugate t q, Quot.congr _ (boundary_iff_conjugate t q), fun _ => rfl⟩
  exact (((TwoCocycle.rep ρ t).property.1).comp (AnalyticDual.character ρ).symm).continuous

/-- Kaletha (2.2.2) and the parameter side of Corollary 2.2.4. -/
theorem torusLGroup : TorusLGroupStatement.{u,v} := by
  intro F K _ _ _ _ T hT z V _ _ _ p
  exact lGroupAt z p (isLocallyConstant_torusAction F K T hT)

end Langlands.Endoscopy.Cover
