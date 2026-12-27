import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootIntegrals
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallFamily
import Langlands.Analysis.SeveralComplex.Hartogs.Basic

/-! # Smooth weak holomorphy through a gallery -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Analysis.Meromorphic MeasureTheory Set
open scoped Manifold _root_.Topology

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
  {x : P.ComplexDual}

namespace WeylLift

variable {w : WeylLift P Q}

namespace MeromorphicFamily

/-- Holomorphy throughout the indicated regular domain for every smooth
input and every continuous linear functional in the fixed smooth picture. -/
def SmoothHolomorphic (A : w.MeromorphicFamily σ x) : Prop :=
  ∀ (F : P.normalizedInductionSmooth σ x)
    (L : Q.normalizedInductionSmooth (w.act σ) (w.parameter x) →ₗ[ℂ] ℂ),
    Continuous[Q.smoothInductionTopology (w.act σ) (w.parameter x), inferInstance] L →
    DifferentiableOn ℂ (smoothPictureCoefficient x (w.parameter x) A.op F L) A.regular

theorem SmoothHolomorphic.changeSource {σ' : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
    {x' : P.ComplexDual} {A : w.MeromorphicFamily σ x} (h : A.SmoothHolomorphic)
    (he : σ = σ') (hx : x = x') : (A.changeSource he hx).SmoothHolomorphic := by
  subst σ' x'
  exact h

/-- Comparison with the direct integral supplies local denominators for all
smooth coefficients, even at parameters outside the gallery domain. -/
theorem SmoothHolomorphic.meromorphic [MeasurableSpace w.domain] {μ : Measure w.domain}
    {a : w.Continuation σ μ} {A : w.MeromorphicFamily σ x} (h : A.SmoothHolomorphic)
    {c : P.ComplexDual → ℂ} {U : Set P.ComplexDual}
    {hc : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) c U} (hσ : σ.IsUnitary)
    (hn : A.NormalizedBy (a.family x) hc)
    (F : P.normalizedInductionSmooth σ x)
    (L : Q.normalizedInductionSmooth (w.act σ) (w.parameter x) →ₗ[ℂ] ℂ)
    (hL : Continuous[Q.smoothInductionTopology (w.act σ) (w.parameter x), inferInstance] L) :
    IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) (smoothPictureCoefficient x (w.parameter x) A.op F L)
      A.regular := by
  have hm := hc.mul (a.meromorphic_smooth hσ F hL)
  have ho := A.isOpen.inter hm.1
  have hd := A.dense.inter_of_isOpen_right hm.2.1 hm.1
  refine (hm.restrict_domain ho hd inter_subset_right).enlarge_scalar inter_subset_left A.isOpen
    (h F L hL) ?_
  rintro t ⟨ht, hu⟩
  have he := hn.agrees.specialize hσ (hn.regular.at_mem ht)
    (regularAt_of_mem hu ((a.continuous_value t).smul (c t)))
  change A.op t = c t • a.value t at he
  simp only [smoothPictureCoefficient, he, inPicture_smul, map_smul, smul_eq_mul, Pi.mul_apply]

end MeromorphicFamily

theorem smoothHolomorphic_left (w : WeylLift P Q) (σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup)
    (x : P.ComplexDual) (hw : w.Carries) (hk : w.rep ∈ R.maximalCompact) :
    (w.leftFamily σ x hw hk).SmoothHolomorphic := by
  intro F L _
  change DifferentiableOn ℂ (fun t => L (inPicture x (w.parameter x) (w.left σ t hw) F)) univ
  simp only [w.inPicture_left σ _ x hw hk]
  exact differentiableOn_const _

theorem Continuation.smoothHolomorphic_wall [MeasurableSpace w.domain] {μ : Measure w.domain}
    (a : w.Continuation σ μ) {H : P.splitPart} {c : ℂ → ℂ} (hH : H ≠ 0)
    (hc : ∀ z, MeromorphicAt c z) (hσ : σ.IsUnitary) (hw : w.HeightAlong H)
    {U : ∀ t, w.Operator σ t}
    (hu : Wall.Regularizes (P.wallEval H) (fun t => c (t H) • a.saturatedValue hσ hw t) U)
    (x : P.ComplexDual) : (a.normalizedFamily hH hc hσ hw hu x).SmoothHolomorphic :=
  fun F L hL => isHolomorphicOn_iff_differentiableOn_scalar.mp
    (a.meromorphic_smooth_normalized hH hc hσ hw hu F L hL).2.2.1

end WeylLift

namespace Product

variable {a : WeylLift P Q} {b : WeylLift Q S} {w : WeylLift P S} (p : Product a b w)
  {A : a.MeromorphicFamily σ x} {B : b.MeromorphicFamily (a.act σ) (a.parameter x)}
  (had : Langlands.Archimedean.IsAdmissible (a.act σ).action Q.zeroLevi.maximalCompact)
  (hbd : Langlands.Archimedean.IsAdmissible (b.act (a.act σ)).action S.zeroLevi.maximalCompact)

/-- Separate the parameters of the two factors, then restrict to the diagonal
by Hartogs. The representative correction in the fixed picture is constant. -/
theorem smoothHolomorphic_join (hσ : σ.IsUnitary) (hB : B.RegularOnImaginary)
    (ha : A.SmoothHolomorphic) (hb : B.SmoothHolomorphic) :
    (p.joinFamily A B had hbd).SmoothHolomorphic := by
  intro F L hL
  let y := a.parameter x
  let z := b.parameter y
  let : TopologicalSpace ↥(S.normalizedInductionSmooth (w.act σ) (w.parameter x)) :=
    S.smoothInductionTopology (w.act σ) (w.parameter x)
  let : TopologicalSpace ↥(S.normalizedInductionSmooth (b.act (a.act σ)) z) :=
    S.smoothInductionTopology (b.act (a.act σ)) z
  let : TopologicalSpace ↥(Q.normalizedInductionSmooth (a.act σ) y) :=
    Q.smoothInductionTopology (a.act σ) y
  let M := L.comp (p.align σ x).toLinearMap
  have hM : Continuous[S.smoothInductionTopology (b.act (a.act σ)) z, inferInstance] M :=
    hL.comp (p.continuous_align hσ x)
  let f (s t : P.ComplexDual) := M (inPicture y z (B.op (a.parameter t)) (inPicture x y (A.op s) F))
  let V := (p.joinFamily A B had hbd).regular
  have he : smoothPictureCoefficient x (w.parameter x) (p.joinFamily A B had hbd).op F L =
      fun t => f t t := by
    funext t
    exact congrArg L (p.inPicture_join x y (A.op t) (B.op (a.parameter t)) F)
  rw [he]
  let : FiniteDimensional ℂ P.ComplexDual :=
    (ParabolicPair.ComplexDual.coordinates P).symm.finiteDimensional
  refine Langlands.Analysis.SeveralComplex.differentiableOn_diag_of_separately
    (G := f) (p.joinFamily A B had hbd).isOpen ?_ ?_
  · intro t ht
    let : TopologicalSpace ↥(Q.normalizedInductionSmooth (a.act σ) (a.parameter t)) :=
      Q.smoothInductionTopology (a.act σ) (a.parameter t)
    let : TopologicalSpace ↥(S.normalizedInductionSmooth (b.act (a.act σ))
        (b.parameter (a.parameter t))) :=
      S.smoothInductionTopology (b.act (a.act σ)) (b.parameter (a.parameter t))
    have hT : Continuous (B.op (a.parameter t)) := hB.continuous _ ht.2
    have hc : Continuous[Q.smoothInductionTopology (a.act σ) y,
        S.smoothInductionTopology (b.act (a.act σ)) z] (inPicture y z (B.op (a.parameter t))) :=
      (continuous_flatTransport _ (b.parameter (a.parameter t)) z
        (b.act_unitary (a.act_unitary hσ))).comp
        (hT.comp (continuous_flatTransport _ y (a.parameter t) (a.act_unitary hσ)))
    exact (ha F (M.comp (inPicture y z (B.op (a.parameter t)))) (hM.comp hc)).mono
      (show V ⊆ A.regular from inter_subset_left)
  · intro s _
    exact (hb (inPicture x y (A.op s) F) M hM).comp a.parameterEquiv.differentiable.differentiableOn
      (show MapsTo a.parameterEquiv V B.regular from fun _ ht => ht.2)

end Product

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
