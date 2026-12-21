import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentContinuation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlatTopology

/-! The smooth topology in both components of an induced representation. -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis.Meromorphic
open TopologicalSpace
open scoped Manifold _root_.Topology

universe u v b d i
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {R : RealReductiveGroup 𝔸 H} {G : Type*} [Group G] [TopologicalSpace G]
  {c : Component H G} {P Q S : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν x : P.ComplexDual}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup} {μ y : Q.ComplexDual}
  {D : Option (σ.Space →L[ℂ] σ.Space)} {D' : Option (τ.Space →L[ℂ] τ.Space)}
  {A : σ.Space →L[ℂ] σ.Space} {B : τ.Space →L[ℂ] τ.Space}

local notation "γ" => R.coverOneParameter (MonoidHom.id H)

/-- Initial topology for the two smooth restrictions. -/
@[instance_reducible] def topology (c : Component H G) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) (D : Option (σ.Space →L[ℂ] σ.Space)) :
    TopologicalSpace (c.induced P σ ν D) :=
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
  TopologicalSpace.induced (fun F b => c.res _ D b F) inferInstance

theorem continuous_iff_res {X : Type*} [TopologicalSpace X] {f : X → c.induced P σ ν D} :
    Continuous[inferInstance, c.topology σ ν D] f ↔ ∀ b,
      Continuous[inferInstance, P.smoothInductionTopology σ ν] (fun x => c.res _ D b (f x)) := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
  unfold topology
  exact continuous_induced_rng.trans continuous_pi_iff

theorem continuous_res (c : Component H G) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) (D : Option (σ.Space →L[ℂ] σ.Space)) (b : Bool) :
    Continuous[c.topology σ ν D, P.smoothInductionTopology σ ν]
      (c.res (P.normalizedInductionSmooth σ ν) D b) := by
  let : TopologicalSpace ↥(c.induced P σ ν D) := c.topology σ ν D
  exact (continuous_iff_res (c := c) (σ := σ) (ν := ν) (D := D) (f := id)).mp continuous_id b

/-- The two-section isomorphism when the inducing subgroup misses the reflection. -/
def independentHomeomorph (c : Component H G) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) :
    let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
    let : TopologicalSpace ↥(c.induced P σ ν none) := c.topology σ ν none
    ↥(c.induced P σ ν none) ≃ₜ (Bool → P.normalizedInductionSmooth σ ν) := by
  intro _ _
  refine ⟨(c.independent _).toEquiv, continuous_pi fun b => c.continuous_res σ ν none b, ?_⟩
  apply continuous_iff_res.mpr
  intro b
  exact (continuous_apply b).congr fun f =>
    (congrFun ((c.independent _).apply_symm_apply f) b).symm

theorem continuous_twist_section (hσ : σ.IsUnitary) (hx : c.FlatAt σ (some A) x) :
    Continuous[P.smoothInductionTopology σ x, P.smoothInductionTopology σ x] hx.reflection.twist := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ x) := P.smoothInductionTopology σ x
  apply ParabolicPair.continuous_smoothInduction_of_compact σ x σ x hσ hσ
  intro k
  let l : R.maximalCompact := ⟨c.τ k, (hx A rfl).1 k k.property⟩
  exact A.continuous.comp ((P.continuous_normalizedInductionCompactRestriction σ x).eval
    (continuous_const (y := l)))

/-- The one-section isomorphism when the parabolic contains the reflection. -/
def stableHomeomorph (hσ : σ.IsUnitary) (hx : c.FlatAt σ (some A) x) :
    let : TopologicalSpace ↥(P.normalizedInductionSmooth σ x) := P.smoothInductionTopology σ x
    let : TopologicalSpace ↥(c.induced P σ x (some A)) := c.topology σ x (some A)
    ↥(c.induced P σ x (some A)) ≃ₜ ↥(P.normalizedInductionSmooth σ x) := by
  intro _ _
  refine ⟨(c.stable hx.reflection).toEquiv, c.continuous_res σ x (some A) false, ?_⟩
  apply continuous_iff_res.mpr
  have eq (f : P.normalizedInductionSmooth σ x) :
      c.res _ (some A) false ((c.stable hx.reflection).symm f) = f :=
    (c.stable hx.reflection).apply_symm_apply f
  rintro (_ | _)
  · exact continuous_id.congr fun f => (eq f).symm
  · refine (continuous_twist_section hσ hx).congr fun f => ?_
    exact (hx.reflection.res_twist _ false |>.trans (congrArg hx.reflection.twist (eq f))).symm

theorem continuous_flat (hσ : σ.IsUnitary) (hx : c.FlatAt σ D x) (hν : c.FlatAt σ D ν) :
    Continuous[c.topology σ x D, c.topology σ ν D] (flat hx hν) := by
  let : TopologicalSpace ↥(c.induced P σ x D) := c.topology σ x D
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ x) := P.smoothInductionTopology σ x
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
  apply continuous_iff_res.mpr
  intro b
  simp only [res_flat]
  exact (continuous_flatTransport σ x ν hσ).comp (c.continuous_res σ x D b)

theorem continuous_lift (T : (Ind P σ ν).IntertwiningMap (Ind Q τ μ))
    (h : c.Compatible D D' T.toLinearMap)
    (hT : Continuous[P.smoothInductionTopology σ ν, Q.smoothInductionTopology τ μ] T) :
    Continuous[c.topology σ ν D, c.topology τ μ D'] (lift T h) := by
  let : TopologicalSpace ↥(c.induced P σ ν D) := c.topology σ ν D
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
  let : TopologicalSpace ↥(Q.normalizedInductionSmooth τ μ) := Q.smoothInductionTopology τ μ
  apply continuous_iff_res.mpr
  intro b
  simp only [res_lift]
  exact hT.comp (c.continuous_res σ ν D b)

variable {E : Type i} [NormedAddCommGroup E] [NormedSpace ℂ E] {U W : Set E}
  {p : E → P.ComplexDual} {q : E → Q.ComplexDual}
  {T : ∀ t, (Ind P σ (p t)).IntertwiningMap (Ind Q τ (q t))}

/-- Descent at a point of continuity in the fixed smooth picture. -/
theorem continue_smooth (hσ : σ.IsUnitary) (hτ : τ.IsUnitary)
    (hx : c.FlatAt σ (some A) x) (hy : c.FlatAt τ (some B) y)
    (hp : ∀ t, c.FlatAt σ (some A) (p t)) (hq : ∀ t, c.FlatAt τ (some B) (q t))
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (ht : Tested x y T (fun f => IsMeromorphicOn 𝓘(ℂ, E) f U))
    (ho : IsOpen W) (hne : W.Nonempty)
    (he : ∀ t ∈ W ∩ U, c.Compatible (some A) (some B) (T t).toLinearMap)
    (t : E) (hu : t ∈ U)
    (hc : Continuous[P.smoothInductionTopology σ x, Q.smoothInductionTopology τ y]
      (inPicture x y (T t))) : c.Compatible (some A) (some B) (T t).toLinearMap := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ x) := P.smoothInductionTopology σ x
  let : TopologicalSpace ↥(Q.normalizedInductionSmooth τ y) := Q.smoothInductionTopology τ y
  let : T2Space ↥(Q.normalizedInductionSmooth τ y) := Q.t2Space_smoothInduction τ y
  exact continue_compatible hx hy (P.dense_smoothInduction_kFinite σ x hσ)
    (continuous_twist_section hσ hx) (continuous_twist_section hτ hy) hp hq ha ht ho hne he t hu hc

variable [IsTopologicalGroup G]

/-- Test smooth continuity intrinsically on the full group. -/
theorem continuous_iff_joint (hσ : σ.IsUnitary) {X : Type*} [TopologicalSpace X]
    {f : X → c.induced P σ ν D} : Continuous[inferInstance, c.topology σ ν D] f ↔
      SmoothFamily (c.curves γ) (fun t => (f t).val) := by
  rw [continuous_iff_res, c.family_iff]
  exact forall_congr' fun b => P.continuous_smoothInduction_iff_joint σ ν hσ
    (f := fun t => c.res _ D b (f t))

theorem continuous_induction (c : Component H G) (ν : P.ComplexDual)
    (D : Option (σ.Space →L[ℂ] σ.Space)) (hσ : σ.IsUnitary) :
    let : TopologicalSpace ↥(c.induced P σ ν D) := c.topology σ ν D
    Continuous (fun z : G × c.induced P σ ν D => c.induction P σ ν D z.1 z.2) := by
  intro _
  apply (continuous_iff_joint hσ).mpr
  intro w
  have eq (g : G) (F : c.induced P σ ν D) (x : G) :
      iteratedRightDerivative (c.curves γ) w (c.induction P σ ν D g F).val x =
      iteratedRightDerivative (c.curves γ) w F.val (g⁻¹ * x) := by
    induction w generalizing x with
    | nil => rfl
    | cons X w ih => simp only [iteratedRightDerivative, RealReductive.rightDerivative, ih, mul_assoc]
  simp only [eq]
  have hi := (continuous_iff_joint (c := c) (ν := ν) (D := D) hσ (f := id)).mp continuous_id w
  exact hi.comp ((continuous_snd.comp continuous_fst).prodMk
    ((continuous_fst.comp continuous_fst).inv.mul continuous_snd))

theorem Outer.continuous_translateByτ (e : c.Outer P S) (hσ : σ.IsUnitary) (ν : P.ComplexDual) :
    Continuous[P.smoothInductionTopology σ ν, S.smoothInductionTopology (e.act σ) (e.parameter ν)]
      (e.translateByτ σ ν) := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
  have hu : (e.act σ).IsUnitary := fun g => hσ (e.levi g)
  apply (S.continuous_smoothInduction_iff_joint _ _ hu).mpr
  exact e.family_pull (ContinuousLinearMap.id ℂ σ.Space)
    (f := fun f : P.normalizedInductionSmooth σ ν => f.val) (fun f => f.property.1)
    ((P.continuous_smoothInduction_iff_joint σ ν hσ (f := id)).mp continuous_id)

theorem continuous_liftOuter (e : c.Outer P S) (hσ : σ.IsUnitary)
    (T : (Ind S (e.act σ) (e.parameter ν)).IntertwiningMap (Ind Q τ μ))
    (h : c.Compatible D D' T.toLinearMap)
    (hT : Continuous[S.smoothInductionTopology (e.act σ) (e.parameter ν),
      Q.smoothInductionTopology τ μ] T) :
    Continuous[c.topology σ ν D, c.topology τ μ D'] (liftOuter e T h) := by
  let : TopologicalSpace ↥(c.induced P σ ν D) := c.topology σ ν D
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
  let : TopologicalSpace ↥(S.normalizedInductionSmooth (e.act σ) (e.parameter ν)) :=
    S.smoothInductionTopology (e.act σ) (e.parameter ν)
  let : TopologicalSpace ↥(Q.normalizedInductionSmooth τ μ) := Q.smoothInductionTopology τ μ
  apply continuous_iff_res.mpr
  intro b
  simp only [res_liftOuter]
  exact hT.comp ((e.continuous_translateByτ hσ ν).comp (c.continuous_res σ ν D (!b)))

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
