import Langlands.Endoscopy.GeometricTransfer.KLeviRows
import Langlands.Endoscopy.GeometricTransfer.KSampledPaths

/-! # Testing the localized kernel by elliptic directions in Levi spaces -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Asymptotics
open scoped Topology ContDiff CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Endoscopy.GeometricTransfer

/-- Agreement arbitrarily close to the endpoint with a flat function suffices
for the vanishing of all jets of a smooth function. -/
theorem RayJet.flat_of_frequently {f g : ℝ → ℂ} (hf : ContDiffAt ℝ ∞ f 0)
    (hg : ∀ n : ℕ, g =o[𝓝[>] (0 : ℝ)] fun t => t ^ n)
    (he : ∃ᶠ t in 𝓝[>] (0 : ℝ), f t = g t) : ∀ n, coeff f n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := (hg n).sub (leading hf n ih)
    by_contra hn
    have hp := norm_pos_iff.mpr hn
    obtain ⟨t, he', ht, hpos⟩ := (he.and_eventually ((h.bound (half_pos hp)).and
      (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin))).exists
    change ‖g t - (f t - t ^ n • coeff f n)‖ ≤ _ at ht
    rw [he', sub_sub_cancel, norm_smul, mul_comm] at ht
    exact (not_lt_of_ge ht) (mul_lt_mul_of_pos_right (half_lt_self hp)
      (norm_pos_iff.mpr (pow_ne_zero n hpos.ne')))

namespace KDiagram
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open QuotientIntegration
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
variable {K : MW.KSpace} (C : KOrbital.Data K)

/-- The twisting character is trivial on the full rational stabilizer. -/
def allowed (p : Column K) : Prop :=
  letI := (C p.1).affine
  letI := (C p.1).affineHom
  letI := (C p.1).finiteType
  (rationalTwist (K.θ p.1)).centralizer p.2.val ≤ (C p.1).D.ω.ker

theorem eval_zero {p : Column K} (h : ¬allowed C p) (x : KOrbital.I C) :
    (KOrbital.invariant C).tests.eval p x = 0 := by
  obtain ⟨i, p⟩ := p
  let _ := (C i).affine
  let _ := (C i).affineHom
  let _ := (C i).finiteType
  let _ := (C i).norm
  let _ := (C i).normedSpace
  let _ := (C i).charts
  obtain ⟨f, rfl⟩ := (KOrbital.invariant C).tests.kernel.mkQ_surjective x
  change (KOrbital.invariant C).tests.eval ⟨i, p⟩ ((KOrbital.invariant C).proj f) = 0
  rw [KOrbital.eval_proj]
  have hw : weightedOrbit (rationalTwist (K.θ i)) p.val le_rfl (C i).D.ω (f i).val = 0 := by
    unfold weightedOrbit
    exact dite_eq_right h
  have hz : sourceOrbital (V := (C i).V) (C i).D p (f i) = 0 := by
    change orbital (rationalTwist (K.θ i)) p.val le_rfl ((C i).D.orbit p) (C i).D.ω (f i).val = 0
    rw [orbital, hw]
    exact integral_zero _ _
  rw [hz, mul_zero]

namespace Fibers.Matching
variable {C} {Z : KDiagram C} {s : K.points} {F : Z.Fibers s}
  {L : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI} (H : F.Matching L)
  (G : Layers Z.diagram) (v : (KOrbital.invariant C).Ray)

/-- Invert on the original space or on a proper Levi where the orbital
integrals are read on constant terms, up to a bounded normalizing factor. -/
inductive Reduction : Prop where
  | direct (P : H.Paths v)
  | levi (p : Z.Proper) (q : (KOrbital.invariant (Z.components p)).Ray)
      (R : ∀ e i, (Z.components p i).Rows ((Z.leviDiagram G p).upper e).E)
      (ht : ∀ e, ((Z.leviDiagram G p).rows R e).IsTransfer (Z.leviTransfer G p e))
      (D : (Z.leviDiagram G p).MatrixRay R (F.leviLocus G p) q)
      (u : ℝ → ℂ) (hu : u =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ))
      (read : ∀ x, ∃ᶠ t in 𝓝[>] (0 : ℝ), (KOrbital.invariant C).tests.eval (v.point t) x =
        u t * (KOrbital.invariant (Z.components p)).tests.eval (q.point t) (Z.constant p x))

variable {H G v} (h : F.Compatible) {U : Z.diagram.source.Q →ₗ[ℂ] Z.diagram.Extended}
  (comp : G.Comparison (Z.tests L).toLinearMap U) (covered : Z.diagram.Covered)

include h comp covered in
theorem flat (reduce : (∀ᶠ t in 𝓝[>] (0 : ℝ), allowed C (v.point t)) → H.Reduction G v)
    (x : KOrbital.I C) (hx : F.localTests L H (F.source.model.loc x) = 0) :
    ∀ n, RayJet.coeff (v.extend x) n = 0 := by
  by_cases ha : ∀ᶠ t in 𝓝[>] (0 : ℝ), allowed C (v.point t)
  · cases reduce ha with
    | direct P =>
      apply P.ray.flat (fun e => (L e).toLinearMap) H.isTransfer
      exact fun e => congrFun hx e
    | levi p q R ht D u hu read =>
      have hz := F.constant_flat H h comp covered R ht D x hx
      refine RayJet.flat_of_frequently (g := fun t => u t * q.extend (Z.constant p x) t)
        (v.smooth x) (fun n => ?_) ?_
      · simpa only [one_mul] using hu.mul_isLittleO
          ((RayJet.vanishing_iff (q.smooth (Z.constant p x))).mp hz n)
      · refine ((read x).and_eventually ((v.evaluates x).and
          (q.evaluates (Z.constant p x)))).mono ?_
        rintro t ⟨he, hv, hq⟩
        rw [hv, hq, he]
  · have hn : ∃ᶠ t in 𝓝[>] (0 : ℝ), ¬allowed C (v.point t) := not_eventually.mp ha
    refine RayJet.flat_of_frequently (g := 0) (v.smooth x) (fun _ => isLittleO_zero _ _) ?_
    exact (hn.and_eventually (v.evaluates x)).mono fun _ ht => ht.2.trans (eval_zero C ht.1 x)

open ArchOrbital.Chamber RealCusp
open scoped ArchOrbital.Chamber
attribute [local instance] KDiagram.finiteAut
variable {D : Type} [Finite D] {charts : D → (KOrbital.invariant C).Chamber}
  [∀ d, FiniteDimensional ℝ (charts d).E]
  {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  {P : E →L[ℂ] KOrbital.I C} {f : Filter (Column K)}
  (stage : Stage charts P f)
  (cut : (KOrbital.invariant C).Cutoffs (KOrbital.locus (KOrbital.stableClass K s)) f)
  (hS : ∀ d (u : (charts d).Ω), ((charts d).ray u).Over (KOrbital.locus (KOrbital.stableClass K s)))
  (reduce : ∀ i : SampleIndex charts,
    (∀ᶠ t in 𝓝[>] (0 : ℝ), allowed C (((charts i.2.1).ray i.2.2.val).point t)) →
    H.Reduction G ((charts i.2.1).ray i.2.2.val))

include h comp covered stage cut hS reduce in
theorem local_injective : Function.Injective (F.localTests L H) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨x, rfl⟩ := F.source.model.onto z
  apply stage.sampled_injective cut hS
  rw [map_zero]
  funext i
  exact flat h comp covered (reduce i) x hz i.1

include h comp covered stage cut hS reduce in
theorem local_closedEmbedding : Topology.IsClosedEmbedding (F.localTests L H) :=
  F.source.model.closedEmbedding (Z.diagram.ellipticJets F.extended) (F.localTests L H)
    (local_injective h comp covered stage cut hS reduce)

include h comp covered stage cut hS reduce in
theorem surjective [Fintype Z.E] : Function.Surjective (F.transferGeom L H) :=
  F.transferGeom_surjective L H (local_injective h comp covered stage cut hS reduce)

universe t
variable {A : Coordinates.{0,0,0,t} Z.diagram (Z.rows H.rows)} {B : A.Tori} {patches : Set A.Patch}

include comp covered stage cut hS reduce in
/-- The measured image and geometric decomposition using direction-dependent Levis. -/
theorem decomposition_of_reduction [Fintype Z.E]
    (ha : A.Descent B patches)
    (hrep : ∀ a j, Z.Presents H.rows (A.row a j) (fun i => A.orbit (A.rep ⟨a, i⟩)) (A.matrix a) j)
    (hs : G.SourceGrading) (hl : G.TargetLeading)
    (hp : G.ProperDetection) (hq : G.ProperLifting)
    (fil : Z.diagram.JetFiltration F.extended F.irrelevant) :
    Z.MeasuredImage L ∧ F.Decomposition L H h := by
  obtain ⟨_, im, measured⟩ := KDiagram.image_of_descent ha (Z.rows_of_presents H.rows A hrep)
    H.isTransfer comp covered hs hl hp hq
  have onto := surjective h comp covered stage cut hS reduce
  refine ⟨measured, onto,
    (F.transferGeom_kernel L H h fil covered im.2.1).trans (F.inducedRelations_eq h).symm,
    ?_, F.transferGeom_pairing L H⟩
  intro d
  obtain ⟨a, ha⟩ := onto d
  exact ⟨a, ha.symm.trans (F.transferGeom_sum L H a)⟩

end Fibers.Matching
end KDiagram
end Langlands.Endoscopy.GeometricTransfer
