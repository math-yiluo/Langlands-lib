import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSmoothMultiplier

/-! # Weak meromorphy of smooth systems and their composites -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Set
open Langlands.Analysis.Meromorphic
open scoped NNReal Manifold _root_.Topology

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open WeylLift WeylLift.CompactLabel

universe u v d r

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P Q : ParabolicPair R}

namespace RegularSystem

variable {ι : Type r} {D : ι → ParabolicPair R}
  {π : ∀ i, HilbertRepresentation.{v,d} (D i).zeroLeviSubgroup}
  {p : ∀ i, S.ComplexDual → (D i).ComplexDual}

/-- Meromorphic smooth coefficients in common coordinates and with the
inducing representations of the labels themselves at both ends. -/
def SmoothMeromorphic (A : RegularSystem D π p) : Prop :=
  ∀ i j (F : (D i).normalizedInductionSmooth (π i) (p i 0))
    (L : (D j).normalizedInductionSmooth (π j) (p j 0) →ₗ[ℂ] ℂ),
    Continuous[(D j).smoothInductionTopology (π j) (p j 0), inferInstance] L →
    IsMeromorphicOn 𝓘(ℂ, S.ComplexDual)
      (smoothPictureCoefficient (p i 0) (p j 0) (A.op i j) F L) (A.domain i j)

variable {A : RegularSystem D π p} (h : A.SmoothMeromorphic)

include h in
theorem SmoothMeromorphic.comp_holomorphic (i j k : ι)
    (hj : (π j).IsUnitary) (hk : (π k).IsUnitary)
    (F : (D i).normalizedInductionSmooth (π i) (p i 0))
    (L : (D k).normalizedInductionSmooth (π k) (p k 0) →ₗ[ℂ] ℂ)
    (hL : Continuous[(D k).smoothInductionTopology (π k) (p k 0), inferInstance] L) :
    DifferentiableOn ℂ (smoothPictureCoefficient (p i 0) (p k 0)
      (fun t => (A.op j k t).comp (A.op i j t)) F L) (A.domain i j ∩ A.domain j k) := by
  let : TopologicalSpace ↥((D j).normalizedInductionSmooth (π j) (p j 0)) :=
    (D j).smoothInductionTopology (π j) (p j 0)
  let : TopologicalSpace ↥((D k).normalizedInductionSmooth (π k) (p k 0)) :=
    (D k).smoothInductionTopology (π k) (p k 0)
  let f (s t : S.ComplexDual) := L (inPicture (p j 0) (p k 0) (A.op j k t)
    (inPicture (p i 0) (p j 0) (A.op i j s) F))
  have he : smoothPictureCoefficient (p i 0) (p k 0)
      (fun t => (A.op j k t).comp (A.op i j t)) F L = fun t => f t t := by
    funext t
    exact congrArg L (inPicture_comp (p i 0) (p j 0) (A.op i j t) (p k 0) (A.op j k t) F)
  rw [he]
  let : FiniteDimensional ℂ S.ComplexDual :=
    (ParabolicPair.ComplexDual.coordinates S).symm.finiteDimensional
  have ho := (h i j F 0 continuous_const).1.inter (h j k 0 L hL).1
  refine Langlands.Analysis.SeveralComplex.differentiableOn_diag_of_separately (G := f) ho ?_ ?_
  · intro t ht
    let : TopologicalSpace ↥((D j).normalizedInductionSmooth (π j) (p j t)) :=
      (D j).smoothInductionTopology (π j) (p j t)
    let : TopologicalSpace ↥((D k).normalizedInductionSmooth (π k) (p k t)) :=
      (D k).smoothInductionTopology (π k) (p k t)
    have hc : Continuous (inPicture (p j 0) (p k 0) (A.op j k t)) :=
      (continuous_flatTransport _ (p k t) (p k 0) hk).comp
        ((A.continuous j k t ht.2).comp (continuous_flatTransport _ (p j 0) (p j t) hj))
    exact (isHolomorphicOn_iff_differentiableOn_scalar.mp
      (h i j F (L.comp (inPicture (p j 0) (p k 0) (A.op j k t))) (hL.comp hc)).2.2.1).mono
      inter_subset_left
  · intro s _
    exact (isHolomorphicOn_iff_differentiableOn_scalar.mp
      (h j k (inPicture (p i 0) (p j 0) (A.op i j s) F) L hL).2.2.1).mono inter_subset_right

end RegularSystem

private theorem transfer_smooth {π : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
    {τ τ' : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup}
    {p : S.ComplexDual → P.ComplexDual} {q q' : S.ComplexDual → Q.ComplexDual}
    {U : Set S.ComplexDual}
    {A : ∀ t, (Ind P π (p t)).IntertwiningMap (Ind Q τ (q t))}
    {B : ∀ t, (Ind P π (p t)).IntertwiningMap (Ind Q τ' (q' t))}
    (hτ : τ = τ') (hq : ∀ t, q t = q' t)
    (he : ∀ t (F : P.normalizedInductionSmooth π (p t)), HEq (A t F).val (B t F).val)
    (h : ∀ (F : P.normalizedInductionSmooth π (p 0))
      (L : Q.normalizedInductionSmooth τ (q 0) →ₗ[ℂ] ℂ),
      Continuous[Q.smoothInductionTopology τ (q 0), inferInstance] L →
      IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) (smoothPictureCoefficient (p 0) (q 0) A F L) U) :
    ∀ (F : P.normalizedInductionSmooth π (p 0))
      (L : Q.normalizedInductionSmooth τ' (q' 0) →ₗ[ℂ] ℂ),
      Continuous[Q.smoothInductionTopology τ' (q' 0), inferInstance] L →
      IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) (smoothPictureCoefficient (p 0) (q' 0) B F L) U := by
  have hq' := funext hq
  subst τ' q'
  have hAB : A = B := by
    funext t
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro F
    exact Subtype.ext (eq_of_heq (he t F))
  rwa [← hAB]

namespace WeylLift.CompactLabel.Normalization.Smooth

variable {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {B : RootBases S} {a : ℝ≥0} {ha : a ≠ 0} {hi : σ.IsIrreducible} {hu : σ.IsUnitary}
  {c : RatioMultiplier S} {N : Normalization (B.integral ha hi hu c)} (h : N.Smooth)
  {m : CompactLabel S → CompactLabel S → S.ComplexDual → ℂ}
  (hm : ∀ i j, IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) (m i j) univ)

include h

theorem system : N.system.SmoothMeromorphic := by
  intro i j
  apply transfer_smooth (p := i.lift.parameter)
    (q := fun t => (i.lift.ratio j.lift).parameter (i.lift.parameter t))
    (q' := j.lift.parameter) (A := fun t => (N.family i j).op (i.lift.parameter t))
    (i.lift.ratio_act j.lift σ) (i.lift.ratio_parameter j.lift)
  · exact fun t F => heq_of_eq (N.onLift_apply i j rfl t F)
  · exact fun F L hL =>
      (B.meromorphic_smooth ha hi hu c h i j F L hL).pullback_equiv i.lift.parameterEquiv

theorem withMultiplier : (N.withMultiplier m hm).SmoothMeromorphic := by
  intro i j F L hL
  have he := (hm i j).mul (h.system i j F L hL)
  rw [univ_inter] at he
  have eq : smoothPictureCoefficient (i.lift.parameter 0) (j.lift.parameter 0)
      ((N.withMultiplier m hm).op i j) F L = m i j *
      smoothPictureCoefficient (i.lift.parameter 0) (j.lift.parameter 0) (N.system.op i j) F L := by
    funext t
    simp only [smoothPictureCoefficient, Normalization.withMultiplier, inPicture_smul,
      map_smul, smul_eq_mul, Pi.mul_apply]
  rw [eq]
  exact he

/-- The product is meromorphic with the full common regular set of the
two factors, even if the direct family has a smaller domain. -/
theorem comp (H : IntegralSystem (B.integral ha hi hu c)) (i j k : CompactLabel S)
    (F : i.pair.normalizedInductionSmooth (i.lift.act σ) (i.lift.parameter 0))
    (L : k.pair.normalizedInductionSmooth (k.lift.act σ) (k.lift.parameter 0) →ₗ[ℂ] ℂ)
    (hL : Continuous[k.pair.smoothInductionTopology (k.lift.act σ) (k.lift.parameter 0),
      inferInstance] L) :
    IsMeromorphicOn 𝓘(ℂ, S.ComplexDual)
      (smoothPictureCoefficient (i.lift.parameter 0) (k.lift.parameter 0)
        (fun t => ((N.withMultiplier m hm).op j k t).comp ((N.withMultiplier m hm).op i j t))
        F L) (N.system.domain i j ∩ N.system.domain j k) := by
  have hd := (h.withMultiplier hm).comp_holomorphic i j k
    (j.lift.act_unitary hu) (k.lift.act_unitary hu) F L hL
  have hm' := ((hm i j).mul (hm j k)).mul (h.system i k F L hL)
  rw [univ_inter, univ_inter] at hm'
  let : TopologicalSpace ↥(j.pair.normalizedInductionSmooth (j.lift.act σ) (j.lift.parameter 0)) :=
    j.pair.smoothInductionTopology (j.lift.act σ) (j.lift.parameter 0)
  have hi' := h.system i j F 0 continuous_const
  have hj' := h.system j k 0 L hL
  have ho := hi'.1.inter hj'.1
  have hden := hi'.2.1.inter_of_isOpen_right hj'.2.1 hj'.1
  refine (hm'.restrict_domain (ho.inter hm'.1)
    (hden.inter_of_isOpen_right hm'.2.1 hm'.1) inter_subset_right).enlarge_scalar
      inter_subset_left ho hd ?_
  rintro t ⟨⟨ht, ht'⟩, ht''⟩
  have hp := N.product H i j k ht ht' ht''
  simp only [smoothPictureCoefficient, Normalization.withMultiplier, Pi.mul_apply, ← hp,
    inPicture_comp (i.lift.parameter 0) (j.lift.parameter 0), inPicture_smul,
    map_smul, smul_eq_mul, mul_assoc]

end WeylLift.CompactLabel.Normalization.Smooth
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
