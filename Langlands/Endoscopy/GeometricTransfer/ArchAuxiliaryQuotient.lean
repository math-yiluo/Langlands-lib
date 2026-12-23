import Langlands.Endoscopy.GeometricTransfer.ArchAuxiliary
import Langlands.Endoscopy.GeometricTransfer.ArchStableCovariance

/-! # Gluing stable quotients by comparison of measured orbits -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Set
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
open Langlands.Analysis Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer Transfer.Archimedean QuotientIntegration
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {H J K L : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left] [IsAffine L.X.left]
  [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType L.X.hom]
  {θ : H ≅ H} {φ : J ≅ J} {κ : K ≅ K} {ψ : L ≅ L} {E : Auxiliary θ φ} {B : Auxiliary κ ψ}
  {S : StableData E} {D : StableData B}
  {W V : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (rationalPoints J)]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints L)]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType K.X.hom]
  [IsAffineHom H.X.hom] [IsAffineHom K.X.hom]

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace Glue
variable (A : Glue S D W V)

/-- Comparison of one pair of rational orbits. The fibre product multiplier is
constant on corresponding conjugates, with the value specified by `a`. -/
structure OrbitLink (p : Regular φ) (q : Regular ψ) (a : ℂˣ) : Prop where
  disc : movingDet (adjointDifferential κ (B.project q.val)) =
    movingDet (adjointDifferential θ (E.project p.val))
  transport : ∃ u : LeftQuotient ((rationalTwist φ).centralizer p.val) ≃ᵐ
      LeftQuotient ((rationalTwist ψ).centralizer q.val),
    MeasurePreserving u (S.orbit p).ν (D.orbit q).ν ∧
    ∀ x : rationalPoints J, ∃ y : rationalPoints L,
      u (Quotient.mk _ x) = Quotient.mk _ y ∧
      A.base (E.project ((rationalTwist φ).conj x p.val)) =
        B.project ((rationalTwist ψ).conj y q.val) ∧
      A.weight ((rationalTwist φ).conj x p.val) ((rationalTwist ψ).conj y q.val) = a

variable (k : StableConverges S W) (l : StableConverges D V)

theorem individual_eq {p : Regular φ} {q : Regular ψ} {a : ℂˣ}
    (h : A.OrbitLink p q a) (f : (aux S W).tests) :
    individual D V l q (A.tests f) = (a : ℂ) * individual S W k p f := by
  obtain ⟨u, hu, he⟩ := h.transport
  let g := weightedOrbit (rationalTwist φ) p.val le_rfl 1 f.val
  let g' := weightedOrbit (rationalTwist ψ) q.val le_rfl 1 (A.tests f).val
  have hg (z : LeftQuotient ((rationalTwist φ).centralizer p.val)) :
      g' (u z) = (a : ℂ) * g z := by
    have hp : (rationalTwist φ).centralizer p.val ≤ (1 : rationalPoints J →* ℂˣ).ker :=
      fun _ _ => rfl
    have hq : (rationalTwist ψ).centralizer q.val ≤ (1 : rationalPoints L →* ℂˣ).ker :=
      fun _ _ => rfl
    induction z using Quotient.inductionOn with
    | h x =>
      obtain ⟨y, hy, hb, hw⟩ := he x
      rw [hy]
      simp only [g', g, weightedOrbit, dite_eq_left hp, dite_eq_left hq, descend_mk,
        MonoidHom.one_apply, Units.val_one, one_mul, A.tests_apply f hb, hw]
  have hi : (∫ z, g' z ∂(D.orbit q).ν) = (a : ℂ) * ∫ z, g z ∂(S.orbit p).ν := by
    refine (MeasurePreserving.integral_comp' hu g').symm.trans ?_
    simp_rw [hg]
    exact integral_const_mul _ _
  change (Real.sqrt (absF (movingDet (adjointDifferential κ (B.project q.val)))) : ℂ) *
    (∫ z, g' z ∂(D.orbit q).ν) = _
  rw [h.disc, hi, mul_left_comm]
  rfl

/-- Realizations of a stable class with compatible rational orbit representatives. -/
def Paired (p : Regular φ) (q : Regular ψ) : Prop :=
  A.base (E.project p.val) = B.project q.val ∧
  ∃ (R : StableRepresentatives φ p) (R' : StableRepresentatives ψ q)
    (e : ↥R.reps ≃ ↥R'.reps), ∀ i, A.OrbitLink i.val (e i).val (A.weight p.val q.val)

private theorem stable_at (hs : S.Coherent) (T : ∀ p : Regular φ, StableRepresentatives φ p)
    (p : Regular φ) (R : StableRepresentatives φ p) (f : (aux S W).tests) :
    stable S W k T p f = ∑ i ∈ R.reps, individual S W k i f := by
  classical
  let T' := Function.update T p R
  rw [stable_independent S W k hs T' T, stable, LinearMap.sum_apply]
  simp only [T', Function.update_self]

variable (T : ∀ p : Regular φ, StableRepresentatives φ p)
  (U : ∀ q : Regular ψ, StableRepresentatives ψ q)

theorem stable_eq (hs : S.Coherent) (hd : D.Coherent) {p : Regular φ} {q : Regular ψ}
    (h : A.Paired p q) (f : (aux S W).tests) :
    stable D V l U q (A.tests f) = (A.weight p.val q.val : ℂ) * stable S W k T p f := by
  obtain ⟨_, R, R', e, he⟩ := h
  rw [stable_at l hd U q R', stable_at k hs T p R, Finset.mul_sum,
    ← Finset.sum_coe_sort, ← Finset.sum_coe_sort (s := R.reps)]
  exact (Fintype.sum_equiv e (fun i => (A.weight p.val q.val : ℂ) * individual S W k i.val f)
    (fun j => individual D V l j.val (A.tests f)) (fun i =>
      (A.individual_eq k l (he i) f).symm)).symm

/-- Each regular index on either side admits a comparison on the other side. -/
structure Covers : Prop where
  source : S.Coherent
  target : D.Coherent
  left : ∀ p, ∃ q, A.Paired p q
  right : ∀ q, ∃ p, A.Paired p q

variable [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints L)]

private theorem vanish (f : (stableSpace S W k T).tests.Test) :
    f ∈ (stableSpace S W k T).tests.kernel ↔ ∀ p, stable S W k T p f = 0 :=
  Submodule.mem_iInf _

theorem kernel_iff (h : A.Covers) (f : (aux S W).tests) :
    A.tests f ∈ (stableSpace D V l U).tests.kernel ↔ f ∈ (stableSpace S W k T).tests.kernel := by
  constructor
  · intro hf
    apply (vanish k T f).mpr
    intro p
    obtain ⟨q, he⟩ := h.left p
    have hz := (vanish l U (A.tests f)).mp hf q
    change stable D V l U q (A.tests f) = 0 at hz
    rw [A.stable_eq k l T U h.source h.target he] at hz
    exact (mul_eq_zero.mp hz).resolve_left (A.weight p.val q.val).ne_zero
  · intro hf
    apply (vanish l U (A.tests f)).mpr
    intro q
    obtain ⟨p, he⟩ := h.right q
    have hz : stable S W k T p f = 0 := (vanish k T f).mp hf p
    exact (A.stable_eq k l T U h.source h.target he f).trans (by rw [hz, mul_zero])

private def descend (h : A.Covers) : SI S W k T →ₗ[ℂ] SI D V l U :=
  (stableSpace S W k T).tests.kernel.liftQ
    ((stableSpace D V l U).proj.toLinearMap.comp A.tests.toLinearMap)
    (fun f hf => (Submodule.Quotient.mk_eq_zero _).mpr ((A.kernel_iff k l T U h f).mpr hf))

/-- The linear identification induced by the fibre product on stable quotients. -/
def quotient (h : A.Covers) : SI S W k T ≃ₗ[ℂ] SI D V l U :=
  LinearEquiv.ofBijective (A.descend k l T U h) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨f, rfl⟩ := (stableSpace S W k T).proj_surjective x
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((A.kernel_iff k l T U h f).mp
        ((Submodule.Quotient.mk_eq_zero _).mp hx))
    · intro y
      obtain ⟨g, rfl⟩ := (stableSpace D V l U).proj_surjective y
      obtain ⟨f, rfl⟩ := A.tests.surjective g
      exact ⟨(stableSpace S W k T).proj f, rfl⟩)

variable (h : A.Covers)

theorem quotient_proj (f : (aux S W).tests) :
    A.quotient k l T U h ((stableSpace S W k T).proj f) =
      (stableSpace D V l U).proj (A.tests f) := rfl

theorem quotient_eval {p : Regular φ} {q : Regular ψ} (he : A.Paired p q) (x : SI S W k T) :
    (stableSpace D V l U).tests.eval q (A.quotient k l T U h x) =
      (A.weight p.val q.val : ℂ) * (stableSpace S W k T).tests.eval p x := by
  obtain ⟨f, rfl⟩ := (stableSpace S W k T).proj_surjective x
  exact A.stable_eq k l T U h.source h.target he f

/-- Compatibility with a common source, including a finite disjoint union of components.
Only the rows used to determine the new transfer need matching rows on the old side. -/
theorem transfer {X : Tests.{u,u}}
    (m : Matching X (stableSpace S W k T).tests) (n : Matching X (stableSpace D V l U).tests)
    (hr : ∀ q : n.regular, ∃ p : m.regular, A.Paired p.val q.val ∧
      ∀ f, n.row q f = (A.weight p.val.val q.val.val : ℂ) * m.row p f)
    (d : n.Determines) (P : X.Q →ₗ[ℂ] SI S W k T) (Q : X.Q →ₗ[ℂ] SI D V l U)
    (hp : m.IsTransfer P) (hq : n.IsTransfer Q) (x : X.Q) :
    A.quotient k l T U h (P x) = Q x := by
  obtain ⟨f, rfl⟩ := X.kernel.mkQ_surjective x
  apply d.eq_of_eval_eq
  intro q
  obtain ⟨p, he, hw⟩ := hr q
  exact (A.quotient_eval k l T U h he (P (X.classOf f))).trans
    ((congrArg ((A.weight p.val.val q.val.val : ℂ) * ·) (hp f p)).trans
      ((hw f).symm.trans (hq f q).symm))

end Glue
end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
