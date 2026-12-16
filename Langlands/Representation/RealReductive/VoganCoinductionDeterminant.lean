import Langlands.Representation.RealReductive.VoganStandardExistence
import Langlands.Representation.RealReductive.Vogan.PairModuleFiniteTensor

/-! # Moving a determinant twist across a coinduction adjunction -/

noncomputable section
namespace Langlands.Archimedean.HarishChandraPair.ModuleRep
universe u v u' v' w z
variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  (D : ModuleRep.{u,v,z} P) [FiniteDimensional ℂ D.Space]
  (h0 : ∀ γ X, P.IsTangent γ X → γ 0 = 1)
  (hi : ∀ γ X, P.IsTangent γ X → P.IsTangent (fun t => (γ t)⁻¹) (-X))

/-- The inverse determinant twist, implemented by the determinant of the dual. -/
def detUntwist (T : ModuleRep.{u,v,w} P) : ModuleRep.{u,v,w} P :=
  T.detTwist (D.finiteDual hi) h0

theorem detDifferential_finiteDual (X : L) :
    (D.finiteDual hi).detDifferential X = - D.detDifferential X := by
  let b := Module.finBasis ℂ D.Space
  change LinearMap.trace ℂ (Module.Dual ℂ D.Space) (-(D.lieAction X).dualMap) =
    -LinearMap.trace ℂ D.Space (D.lieAction X)
  rw [map_neg,LinearMap.trace_eq_matrix_trace ℂ b,LinearMap.trace_eq_matrix_trace ℂ b.dualBasis]
  simp [LinearMap.dualMap_def,LinearMap.toMatrix_transpose]

theorem detUntwist_group (T : ModuleRep.{u,v,w} P) (k : K) (x : T.Space) :
    (detUntwist D h0 hi T).groupAction k x =
      LinearMap.det (D.groupAction k⁻¹) • T.groupAction k x := by
  change LinearMap.det (D.groupAction k⁻¹).dualMap • T.groupAction k x = _
  rw [LinearMap.det_dualMap]

theorem detUntwist_lie (T : ModuleRep.{u,v,w} P) (X : L) (x : T.Space) :
    (detUntwist D h0 hi T).lieAction X x = T.lieAction X x - D.detDifferential X • x := by
  change T.lieAction X x + (D.finiteDual hi).detDifferential X • x = _
  rw [D.detDifferential_finiteDual hi,neg_smul,sub_eq_add_neg]

private theorem group_iff (T : ModuleRep.{u,v,w} P) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (k : K) (a : Module.End ℂ E) (g : T.Space →ₗ[ℂ] E) (x : T.Space) :
    g ((detUntwist D h0 hi T).groupAction k x) = a (g x) ↔
      g (T.groupAction k x) = LinearMap.det (D.groupAction k) • a (g x) := by
  rw [D.detUntwist_group,map_smul]
  constructor
  · intro h
    rw [← h,smul_smul,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,one_smul]
  · intro h
    rw [h,smul_smul,← map_mul,← map_mul,inv_mul_cancel,map_one,map_one,one_smul]

private theorem lie_iff (T : ModuleRep.{u,v,w} P) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (X : L) (a : Module.End ℂ E) (g : T.Space →ₗ[ℂ] E) (x : T.Space) :
    g ((detUntwist D h0 hi T).lieAction X x) = a (g x) ↔
      g (T.lieAction X x) = a (g x) + D.detDifferential X • g x := by
  rw [D.detUntwist_lie,map_sub,map_smul,sub_eq_iff_eq_add]

variable {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
  {i : Q.RelativePairHom P} {W : ModuleRep.{u',v',w} Q}
  {V : ModuleRep.{u,v,w} P} {c : V.Space →ₗ[ℂ] W.Space}

include hi in
/-- Twisting both sides by the determinant, restricted to the source pair
on the coefficient side, preserves the same right adjoint counit. -/
theorem IsRightAdjointValue.detTwist (h : IsRightAdjointValue i W V c)
    (hq : ∀ γ X, Q.IsTangent γ X → γ 0 = 1) :
    IsRightAdjointValue i (W.detTwist (D.restrictAlong i h.1) hq) (V.detTwist D h0) c := by
  refine ⟨h.1,?_,?_,?_⟩
  · intro k x
    change V.Space at x
    change c (LinearMap.det (D.groupAction (i.groupHom k)) • V.groupAction (i.groupHom k) x) =
      LinearMap.det (D.groupAction (i.groupHom k)) • W.groupAction k (c x)
    rw [map_smul,h.2.1]
  · intro X x
    change V.Space at x
    change c (V.lieAction (i.lieHom X) x + D.detDifferential (i.lieHom X) • x) =
      W.lieAction X (c x) + D.detDifferential (i.lieHom X) • c x
    rw [map_add,map_smul,h.2.2.1]
  · intro T f hk hl
    obtain ⟨g,⟨hg,he⟩,hu⟩ := h.2.2.2 (detUntwist D h0 hi T) f
      (fun k x => (D.group_iff h0 hi T (i.groupHom k) (W.groupAction k) f x).mpr (hk k x))
      (fun X x => (D.lie_iff h0 hi T (i.lieHom X) (W.lieAction X) f x).mpr (hl X x))
    refine ⟨g,⟨⟨?_,?_⟩,he⟩,?_⟩
    · exact fun k x => (D.group_iff h0 hi T k (V.groupAction k) g x).mp (hg.1 k x)
    · exact fun X x => (D.lie_iff h0 hi T X (V.lieAction X) g x).mp (hg.2 X x)
    · rintro g' ⟨⟨hg'K,hg'L⟩,he'⟩
      exact hu g' ⟨⟨fun k x => (D.group_iff h0 hi T k (V.groupAction k) g' x).mpr (hg'K k x),
        fun X x => (D.lie_iff h0 hi T X (V.lieAction X) g' x).mpr (hg'L X x)⟩,he'⟩

end Langlands.Archimedean.HarishChandraPair.ModuleRep
