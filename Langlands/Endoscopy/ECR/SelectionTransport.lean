import Langlands.Endoscopy.ECR.MiddleCharacter

/-! # Simultaneous transport of twisted traces and selected traces -/

noncomputable section
namespace Langlands.Endoscopy.ECR.TwistedExtension
open ProductFactorization MeasureTheory BaseChange HarmonicAnalysis
universe a b u v w

variable {V : Type u} [AddCommGroup V] [Module ℂ V]
    {W : Type v} [AddCommGroup W] [Module ℂ W]

section Transport
variable {G : Type a} [Group G] {θ : MulAut G}
    {ρ : Representation ℂ G V} {π : Representation ℂ G W}
    (T : TwistedExtension θ ρ) (D : TwistedExtension θ π) (e : ρ.Equiv π)

/-- Conjugate an extension by an equivalence of ordinary representations. -/
def transport : TwistedExtension θ π where
  op := (e.symm.toLinearEquiv.trans T.op).trans e.toLinearEquiv
  intertwine g x := by
    have he : e.symm (π g x) = ρ g (e.symm x) := e.symm.toIntertwiningMap.isIntertwining _ _ g x
    change e (T.op (e.symm (π g x))) = π (θ g) (e (T.op (e.symm x)))
    rw [he, T.intertwine]
    exact e.toIntertwiningMap.isIntertwining _ _ _ _
  involutive x := by
    change e (T.op (e.symm (e (T.op (e.symm x))))) = x
    rw [e.symm_apply_apply, T.involutive, e.apply_symm_apply]

variable [TopologicalSpace G]

theorem op_scale (hp : IsAdmissible π) (hi : π.IsIrreducible) :
    ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ ∀ v, e (T.op v) = z • D.op (e v) := by
  obtain ⟨z,hz,h⟩ := exists_rootOfUnity_smul_twistingEquiv θ hp hi D.equiv
    (T.transport e).equiv D.square (T.transport e).square
  refine ⟨z,sq_eq_one_iff.mp hz,fun v => ?_⟩
  have hv : e (T.op (e.symm (e v))) = z • D.op (e v) := LinearMap.congr_fun h (e v)
  rwa [e.symm_apply_apply] at hv

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

theorem trace_scale (ha : IsAdmissible ρ) (hb : IsAdmissible π)
    {z : ℂ} (h : ∀ v, e (T.op v) = z • D.op (e v)) :
    twistedDistribution μ ρ ha T.op.toLinearMap =
      z • twistedDistribution μ π hb D.op.toLinearMap := by
  rw [← twistedDistribution_smul]
  exact twistedDistribution_eq_of_equivariant μ ρ ha π hb _ _ e.toLinearEquiv
    (fun g v => e.toIntertwiningMap.isIntertwining _ _ g v) h

end Transport

section Middle
variable {H : Type a} {K : Type b} [Group H] [Group K]
    {α : MulAut H} {β : MulAut K} {ρ : Representation ℂ (H × K) V}
    {π : Representation ℂ (H × K) W} {S : Type w} [AddCommGroup S] [Module ℂ S]
    (τ : Representation ℂ H S) (e : ρ.Equiv π)

/-- Postcompose each intertwiner into the restricted representation. -/
def post : (multiplicityRepresentation ρ τ).IntertwiningMap (multiplicityRepresentation π τ) where
  toLinearMap := {
    toFun f := {
      toLinearMap := e.toLinearMap ∘ₗ f.toLinearMap
      isIntertwining' g := by
        ext x
        change e (f (τ g x)) = π (g,1) (e (f x))
        rw [f.isIntertwining]
        exact e.toIntertwiningMap.isIntertwining _ _ (g,1) (f x) }
    map_add' f g := by
      ext x
      exact map_add e (f x) (g x)
    map_smul' c f := by
      ext x
      exact map_smul e c (f x) }
  isIntertwining' k := by
    ext f x
    exact e.toIntertwiningMap.isIntertwining _ _ (1,k) (f x)

def middleCongr : (multiplicityRepresentation ρ τ).Equiv (multiplicityRepresentation π τ) :=
  (post τ e).ofBijective (by
    have h : Function.LeftInverse (post τ e.symm) (post τ e) := by
      intro f
      ext x
      exact e.symm_apply_apply (f x)
    refine ⟨h.injective,fun f => ⟨post τ e.symm f, ?_⟩⟩
    ext x
    exact e.apply_symm_apply (f x))

variable {τ} (A : TwistedExtension α τ)
    (T : TwistedExtension (MulEquiv.prodCongr α β) ρ)
    (D : TwistedExtension (MulEquiv.prodCongr α β) π)

theorem middle_scale {z : ℂ} (h : ∀ v, e (T.op v) = z • D.op (e v))
    (f : τ.IntertwiningMap (ρ.comp (MonoidHom.inl H K))) :
    middleCongr τ e ((T.middle A).op f) = z • (D.middle A).op (middleCongr τ e f) := by
  ext x
  exact h (f (A.op x))

end Middle
end Langlands.Endoscopy.ECR.TwistedExtension

namespace Langlands.Endoscopy.ECR.TensorPiece
open MeasureTheory BaseChange HarmonicAnalysis
universe i j p q r s t x y
variable {H : Type i} {K : Type j} [Group H] [Group K]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [TotallyDisconnectedSpace H] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [LocallyCompactSpace K] [TotallyDisconnectedSpace K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace (H × K)] [BorelSpace (H × K)]
    {α : MulAut H} {β : MulAut K} (B : TensorPiece.{i,j,p,q,r} α β)
    (D : TensorPiece.{i,j,s,t,x} α β)
    (ν : Measure (H × K)) [IsFiniteMeasureOnCompacts ν] [ν.IsMulLeftInvariant]
    (μ : Measure K) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

def total (hb : IsAdmissible B.ρ) : Distribution (H × K) :=
  twistedDistribution ν B.ρ hb B.T.op.toLinearMap

/-- The scalar on the total trace acts on the selected trace as well. -/
theorem simultaneous {S : Type y} [AddCommGroup S] [Module ℂ S] {τ : Representation ℂ H S}
    (A : TwistedExtension α τ) (ha : IsAdmissible τ) (hi : τ.IsIrreducible)
    (hb : IsAdmissible B.ρ) (hd : IsAdmissible D.ρ) (hir : D.ρ.IsIrreducible)
    (e : B.ρ.Equiv D.ρ) :
    ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ B.total ν hb = z • D.total ν hd ∧
      B.character μ A ha hi = z • D.character μ A ha hi := by
  obtain ⟨z,hz,h⟩ := B.T.op_scale D.T e hd hir
  refine ⟨z,hz,B.T.trace_scale D.T e ν hb hd h,?_⟩
  exact (B.T.middle A).trace_scale (D.T.middle A) (TwistedExtension.middleCongr τ e)
    μ (B.admissible ha hi) (D.admissible ha hi) (TwistedExtension.middle_scale e A B.T D.T h)

end Langlands.Endoscopy.ECR.TensorPiece
