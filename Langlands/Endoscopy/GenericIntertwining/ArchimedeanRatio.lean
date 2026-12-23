import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCancellation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRegularGallery

/-! # Weyl lifts relative to a common source -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Analysis.Meromorphic
open _root_.MeasureTheory Set
open scoped Manifold _root_.Topology

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

universe u v d r

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P Q T : ParabolicPair R}

namespace WeylLift

variable (a : WeylLift S P) (b : WeylLift S Q) (c : WeylLift S T)
  {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}

theorem eq_of_rep {w v : WeylLift P Q} (h : w.rep = v.rep) : w = v := by
  have hm : w.levi = v.levi := by
    ext m
    rw [w.conjM, v.conjM, h]
  have ha : w.split = v.split := by
    apply LinearEquiv.ext
    intro X
    have he := w.conjA X
    rw [h, ← v.conjA, P.coverA_id, P.coverA_id, ← P.coe_splitPartExp, ← P.coe_splitPartExp] at he
    simpa only [P.splitCoord_splitPartExp] using congrArg P.splitCoord
      (show P.splitPartExp (w.split X) = P.splitPartExp (v.split X) from Subtype.ext he)
  cases w
  cases v
  congr

/-- Use the exact ratio of the two representatives. -/
def ratio : WeylLift P Q where
  rep := b.rep * a.rep⁻¹
  levi := b.levi.trans a.levi.symm
  split := b.split.trans a.split.symm
  conjM m := by
    change (a.inverseLift.levi (b.levi m) : G) = _
    rw [a.inverseLift.conjM, b.conjM]
    simp only [inverseLift]
    group
  conjA X := by
    change P.coverA (MonoidHom.id G) (a.inverseLift.split (b.split X)) = _
    rw [a.inverseLift.conjA, b.conjA]
    simp only [inverseLift]
    group

theorem ratio_rep : (a.ratio c).rep = (b.ratio c).rep * (a.ratio b).rep := by
  simp only [ratio]
  group

theorem ratio_self : a.ratio a = unitLift P :=
  eq_of_rep (mul_inv_cancel a.rep)

theorem ratio_inverse : (a.ratio b).inverseLift = b.ratio a := by
  apply eq_of_rep
  simp [inverseLift, ratio]

theorem ratio_act (σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup) :
    (a.ratio b).act (a.act σ) = b.act σ := by
  cases σ with
  | mk E ρ hc =>
    unfold act HilbertRepresentation.comap
    congr 1
    ext m x
    exact congrArg (fun g => ρ g x) (a.levi.apply_symm_apply (b.levi m))

theorem ratio_parameter (t : S.ComplexDual) :
    (a.ratio b).parameter (a.parameter t) = b.parameter t := by
  apply DFunLike.ext
  intro X
  exact congrArg t (a.split.apply_symm_apply (b.split X))

section Target

variable {τ τ' : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup}
  {π : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
  {s : P.ComplexDual} {t t' : Q.ComplexDual}

private def changeTarget (hτ : τ = τ') (ht : t = t')
    (A : (Ind P π s).IntertwiningMap (Ind Q τ t)) :
    (Ind P π s).IntertwiningMap (Ind Q τ' t') := hτ ▸ ht ▸ A

private theorem changeTarget_apply (hτ : τ = τ') (ht : t = t')
    (A : (Ind P π s).IntertwiningMap (Ind Q τ t)) (F : P.normalizedInductionSmooth π s) :
    HEq (changeTarget hτ ht A F).val (A F).val := by
  subst τ' t'
  rfl

private theorem changeTarget_continuous (hτ : τ = τ') (ht : t = t')
    {A : (Ind P π s).IntertwiningMap (Ind Q τ t)}
    (h : Continuous[P.smoothInductionTopology π s, Q.smoothInductionTopology τ t] A) :
    Continuous[P.smoothInductionTopology π s,
      Q.smoothInductionTopology τ' t'] (changeTarget hτ ht A) := by
  subst τ' t'
  exact h

private theorem changeTarget_mero {p : S.ComplexDual → P.ComplexDual}
    {q q' : S.ComplexDual → Q.ComplexDual} {U : Set S.ComplexDual}
    {A : ∀ z, (Ind P π (p z)).IntertwiningMap (Ind Q τ (q z))}
    (hτ : τ = τ') (hq : ∀ z, q z = q' z)
    (h : Tested (p 0) (q 0) A (fun f => IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) f U)) :
    Tested (p 0) (q' 0) (fun z => changeTarget hτ (hq z) (A z))
      (fun f => IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) f U) := by
  have hq' := funext hq
  subst τ' q'
  exact h

end Target

/-- Identify the twice transported target with the data of the final label. -/
def ratioOperator {t : S.ComplexDual}
    (A : (a.ratio b).Operator (a.act σ) (a.parameter t)) :
    (Ind P (a.act σ) (a.parameter t)).IntertwiningMap (Ind Q (b.act σ) (b.parameter t)) :=
  changeTarget (a.ratio_act b σ) (a.ratio_parameter b t) A

theorem ratioOperator_apply {t : S.ComplexDual}
    (A : (a.ratio b).Operator (a.act σ) (a.parameter t))
    (F : P.normalizedInductionSmooth (a.act σ) (a.parameter t)) :
    (a.ratioOperator b A F).val = (A F).val :=
  eq_of_heq (changeTarget_apply (a.ratio_act b σ) (a.ratio_parameter b t) A F)

theorem ratioOperator_mero
    (A : (a.ratio b).MeromorphicFamily (a.act σ) (a.parameter 0)) :
    Tested (a.parameter 0) (b.parameter 0)
      (fun t => a.ratioOperator b (A.op (a.parameter t)))
      (fun f => IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) f (a.parameter ⁻¹' A.regular)) :=
  changeTarget_mero (p := a.parameter) (q := fun t => (a.ratio b).parameter (a.parameter t))
    (q' := b.parameter) (a.ratio_act b σ) (a.ratio_parameter b)
    (A.mero.pullback_equiv a.parameterEquiv)

namespace MeromorphicFamily

variable {w : WeylLift P Q} {π π' : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
  {x x' : P.ComplexDual}

/-- Reindex a continuation by an equality of inducing data and base twists. -/
def changeSource (A : w.MeromorphicFamily π x) (hπ : π = π') (hx : x = x') :
    w.MeromorphicFamily π' x' := hπ ▸ hx ▸ A

theorem changeSource_regular (A : w.MeromorphicFamily π x) (hπ : π = π') (hx : x = x') :
    (A.changeSource hπ hx).regular = A.regular := by
  subst π' x'
  rfl

theorem changeSource_apply (A : w.MeromorphicFamily π x) (hπ : π = π') (hx : x = x')
    {s s' : P.ComplexDual} (hs : s = s')
    {F : P.normalizedInductionSmooth π s} {F' : P.normalizedInductionSmooth π' s'}
    (hF : HEq F.val F'.val) :
    HEq ((A.changeSource hπ hx).op s' F').val (A.op s F).val := by
  subst π' x' s'
  have he : F = F' := Subtype.ext (eq_of_heq hF)
  subst F'
  rfl

theorem NormalizedBy.changeSource {A J : w.MeromorphicFamily π x}
    {f : P.ComplexDual → ℂ} {U : Set P.ComplexDual}
    {hf : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) f U}
    (h : A.NormalizedBy J hf) (hπ : π = π') (hx : x = x') :
    (A.changeSource hπ hx).NormalizedBy (J.changeSource hπ hx) hf := by
  subst π' x'
  exact h

theorem FromIntegral.changeSource [MeasurableSpace w.domain] {μ : Measure w.domain}
    {A : w.MeromorphicFamily π x} (h : A.FromIntegral μ) (hπ : π = π') (hx : x = x') :
    (A.changeSource hπ hx).FromIntegral μ := by
  subst π' x'
  exact h

end MeromorphicFamily

/-- Exact ratios make the chart correction trivial, even though the
source and target types of the two factors still need identification. -/
theorem ratioOperator_comp (p : Product (a.ratio b) (b.ratio c) (a.ratio c))
    (A : (a.ratio b).MeromorphicFamily (a.act σ) (a.parameter 0))
    (B : (b.ratio c).MeromorphicFamily (b.act σ) (b.parameter 0))
    (t : S.ComplexDual) :
    (b.ratioOperator c (B.op (b.parameter t))).comp (a.ratioOperator b (A.op (a.parameter t))) =
      a.ratioOperator c (p.join (A.op (a.parameter t))
        ((B.changeSource (a.ratio_act b σ).symm (a.ratio_parameter b 0).symm).op
          ((a.ratio b).parameter (a.parameter t)))) := by
  have hz : p.z = 1 := by
    apply Subtype.ext
    exact mul_left_cancel ((p.rep.symm.trans (a.ratio_rep b c)).trans (mul_one _).symm)
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro F
  apply Subtype.ext
  change (b.ratioOperator c _ (a.ratioOperator b _ F)).val = (a.ratioOperator c _ F).val
  rw [ratioOperator_apply, ratioOperator_apply]
  have he := B.changeSource_apply (a.ratio_act b σ).symm (a.ratio_parameter b 0).symm
    (a.ratio_parameter b t).symm (F := a.ratioOperator b (A.op (a.parameter t)) F)
    (F' := A.op (a.parameter t) F) (heq_of_eq (a.ratioOperator_apply b _ F))
  rw [← eq_of_heq he]
  funext g
  simp only [Product.join, Representation.IntertwiningMap.comp_apply, Product.align_apply,
    hz, inv_one, map_one]
  rfl

end WeylLift

variable {ι : Type r} {D : ι → ParabolicPair R}

/-- Assemble all pairs of labels on the common source dual. -/
def RegularSystem.ofRatios (a : ∀ i, WeylLift S (D i))
    (σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup)
    (A : ∀ i j, ((a i).ratio (a j)).MeromorphicFamily ((a i).act σ) ((a i).parameter 0))
    (hA : ∀ i j, (A i j).RegularOnImaginary) :
    RegularSystem D (fun i => (a i).act σ) (fun i => (a i).parameter) where
  op i j t := (a i).ratioOperator (a j) ((A i j).op ((a i).parameter t))
  domain i j := (a i).parameter ⁻¹' (A i j).regular
  imaginary i j t ht := (hA i j).mem ((a i).parameter t) (fun X => ht ((a i).split X))
  mero i j := (a i).ratioOperator_mero (a j) (A i j)
  continuous i j t ht := WeylLift.changeTarget_continuous ((a i).ratio_act (a j) σ)
    ((a i).ratio_parameter (a j) t) ((hA i j).continuous _ ht)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
