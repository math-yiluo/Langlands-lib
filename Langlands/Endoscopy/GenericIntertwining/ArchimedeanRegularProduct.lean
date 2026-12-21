import Langlands.Endoscopy.GenericIntertwining.ArchimedeanReindex
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlatTopology

/-! # Products of scaled Weyl families and their smooth values -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis.Meromorphic
open Filter Set
open scoped Manifold _root_.Topology

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
  {x ν : P.ComplexDual}

namespace WeylLift.MeromorphicFamily

variable {w : WeylLift P Q} {A B C : w.MeromorphicFamily σ x}

/-- Equality on compact-finite tests on the common regular domain. -/
def Agrees (A B : w.MeromorphicFamily σ x) : Prop :=
  ∀ t ∈ A.regular ∩ B.regular, ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
    inPicture x (w.parameter x) (A.op t) F = inPicture x (w.parameter x) (B.op t) F

theorem Agrees.refl (A : w.MeromorphicFamily σ x) : A.Agrees A :=
  fun _ _ _ _ => rfl

theorem Agrees.symm (h : A.Agrees B) : B.Agrees A :=
  fun t ht F hF => (h t ⟨ht.2, ht.1⟩ F hF).symm

theorem Agrees.trans (h : A.Agrees B) (k : B.Agrees C) : A.Agrees C := by
  apply A.mero.eqOn_of_open C.mero B.isOpen B.dense.nonempty
  rintro t ⟨hb, ha, hc⟩ F hF
  exact (h t ⟨ha, hb⟩ F hF).trans (k t ⟨hb, hc⟩ F hF)

/-- Pointwise scaling on the intersection of the two regular domains. -/
def scale (A : w.MeromorphicFamily σ x) {c : P.ComplexDual → ℂ} {U : Set P.ComplexDual}
    (hc : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) c U) : w.MeromorphicFamily σ x where
  regular := U ∩ A.regular
  op t := c t • A.op t
  mero := A.mero.smul (fun _ h => hc.mul h)

/-- The assigned operator at `ν` is smooth-continuous and has the scalar
limits from the regular domain. This can hold even for `ν` outside it. -/
structure RegularAt (A : w.MeromorphicFamily σ x) (ν : P.ComplexDual) : Prop where
  continuous : Continuous[P.smoothInductionTopology σ ν,
    Q.smoothInductionTopology (w.act σ) (w.parameter ν)] (A.op ν)
  test : Tested x (w.parameter x) A.op (fun f => ContinuousWithinAt f A.regular ν)

theorem regularAt_of_mem (h : ν ∈ A.regular)
    (hc : Continuous[P.smoothInductionTopology σ ν,
      Q.smoothInductionTopology (w.act σ) (w.parameter ν)] (A.op ν)) : A.RegularAt ν := by
  refine ⟨hc, fun F hF L => ?_⟩
  exact (isHolomorphicOn_iff_differentiableOn_scalar.mp
    (A.mero F hF L).2.2.1).continuousOn ν h

/-- The two original regular domains need not contain the parameter. -/
theorem Agrees.specialize (h : A.Agrees B) (hσ : σ.IsUnitary)
    (hA : A.RegularAt ν) (hB : B.RegularAt ν) : A.op ν = B.op ν := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
  let : TopologicalSpace ↥(Q.normalizedInductionSmooth (w.act σ) (w.parameter ν)) :=
    Q.smoothInductionTopology (w.act σ) (w.parameter ν)
  have hd := A.dense.inter_of_isOpen_right B.dense B.isOpen
  have : (𝓝[A.regular ∩ B.regular] ν).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hd ν)
  have he := Tested.eq_of_limits (A := A.op) (D := B.op) (x := x) (y := w.parameter x)
    (l := 𝓝[A.regular ∩ B.regular] ν) (s := ν)
    (fun F hF L => (hA.test F hF L).mono inter_subset_left)
    (fun F hF L => (hB.test F hF L).mono inter_subset_right)
    (mem_of_superset self_mem_nhdsWithin h)
  have hj := Q.continuous_normalizedInductionEmbed (w.act σ) (w.parameter ν)
  exact eq_of_dense_tests he (P.dense_smoothInduction_kFinite σ ν hσ)
    (hj.comp hA.continuous) (hj.comp hB.continuous)

end WeylLift.MeromorphicFamily

namespace Product

variable {a : WeylLift P Q} {b : WeylLift Q S} {w : WeylLift P S} (p : Product a b w)
  {A A' : a.MeromorphicFamily σ x} {B B' : b.MeromorphicFamily (a.act σ) (a.parameter x)}
  {J J' : w.MeromorphicFamily σ x}
  (had : Langlands.Archimedean.IsAdmissible (a.act σ).action Q.zeroLevi.maximalCompact)
  (hbd : Langlands.Archimedean.IsAdmissible (b.act (a.act σ)).action S.zeroLevi.maximalCompact)

theorem joinFamily_congr (hA : A.Agrees A') (hB : B.Agrees B') :
    (p.joinFamily A B had hbd).Agrees (p.joinFamily A' B' had hbd) := by
  rintro t ⟨⟨ha, hb⟩, ha', hb'⟩ F hF
  simp only [joinFamily, inPicture_join _ _ (a.parameter x)]
  rw [hA t ⟨ha, ha'⟩ F hF, hB (a.parameter t) ⟨hb, hb'⟩ _
    (inPicture_kFinite x (a.parameter x) (A'.op t) hF)]

/-- It suffices to compare the scalar factors on one nonempty open set.
The operator values of the scaled families there may be given only by
agreement of meromorphic tests. -/
theorem agrees_scaled_join
    {c e : P.ComplexDual → ℂ} {d : Q.ComplexDual → ℂ}
    {U W D : Set P.ComplexDual} {V : Set Q.ComplexDual}
    (hc : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) c U)
    (hd : IsMeromorphicOn 𝓘(ℂ, Q.ComplexDual) d V)
    (he : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) e D)
    (ho : IsOpen W) (hne : W.Nonempty)
    (hf : ∀ t ∈ W, e t = c t * d (a.parameter t))
    (h : J.Agrees (p.joinFamily A B had hbd))
    (hA : A'.Agrees (A.scale hc)) (hB : B'.Agrees (B.scale hd)) (hJ : J'.Agrees (J.scale he)) :
    J'.Agrees (p.joinFamily A' B' had hbd) := by
  refine hJ.trans (WeylLift.MeromorphicFamily.Agrees.trans ?_
    (p.joinFamily_congr had hbd hA.symm hB.symm))
  apply (J.scale he).mero.eqOn_of_open
    (p.joinFamily (A.scale hc) (B.scale hd) had hbd).mero ho hne
  rintro t ⟨ht, ⟨_, hj⟩, ⟨_, ha⟩, _, hb⟩ F hF
  simp only [WeylLift.MeromorphicFamily.scale, joinFamily, join_smul, inPicture_smul, hf t ht]
  exact congrArg ((c t * d (a.parameter t)) • ·) (h t ⟨hj, ha, hb⟩ F hF)

theorem continuous_align (hσ : σ.IsUnitary) (ν : P.ComplexDual) :
    Continuous[S.smoothInductionTopology (b.act (a.act σ)) (b.parameter (a.parameter ν)),
      S.smoothInductionTopology (w.act σ) (w.parameter ν)] (p.align σ ν) := by
  let : TopologicalSpace ↥(S.normalizedInductionSmooth (b.act (a.act σ))
    (b.parameter (a.parameter ν))) :=
    S.smoothInductionTopology (b.act (a.act σ)) (b.parameter (a.parameter ν))
  apply ParabolicPair.continuous_smoothInduction_of_compact (b.act (a.act σ))
    (b.parameter (a.parameter ν)) (w.act σ) (w.parameter ν)
    (fun m => hσ (a.levi (b.levi m))) (fun m => hσ (w.levi m)) (p.align σ ν).toLinearMap
  intro k
  exact (σ.action p.z⁻¹).continuous.comp
    ((S.continuous_normalizedInductionCompactRestriction (b.act (a.act σ))
      (b.parameter (a.parameter ν))).eval (continuous_const (y := k)))

/-- The regular value of a product uses the two regular values at their
respective parameters. The limit is taken within the common domain. -/
theorem regularAt_joinFamily (hσ : σ.IsUnitary) (hA : A.RegularAt ν)
    (hB : B.RegularAt (a.parameter ν)) : (p.joinFamily A B had hbd).RegularAt ν := by
  constructor
  · let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
    let : TopologicalSpace ↥(Q.normalizedInductionSmooth (a.act σ) (a.parameter ν)) :=
      Q.smoothInductionTopology (a.act σ) (a.parameter ν)
    let : TopologicalSpace ↥(S.normalizedInductionSmooth (b.act (a.act σ))
      (b.parameter (a.parameter ν))) :=
      S.smoothInductionTopology (b.act (a.act σ)) (b.parameter (a.parameter ν))
    let : TopologicalSpace ↥(S.normalizedInductionSmooth (w.act σ) (w.parameter ν)) :=
      S.smoothInductionTopology (w.act σ) (w.parameter ν)
    exact (p.continuous_align hσ ν).comp (hB.continuous.comp hA.continuous)
  · have ht : Tendsto a.parameter (𝓝[A.regular ∩ a.parameter ⁻¹' B.regular] ν)
        (𝓝[B.regular] (a.parameter ν)) :=
      tendsto_nhdsWithin_iff.mpr ⟨a.parameterEquiv.continuous.continuousWithinAt,
        mem_of_superset self_mem_nhdsWithin (fun _ ht => ht.2)⟩
    exact p.join_limit (r := id) (A := A.op) (B := fun t => B.op (a.parameter t))
      (y := a.parameter x) (s := ν) (l := 𝓝[A.regular ∩ a.parameter ⁻¹' B.regular] ν)
      had hbd (fun F hF L => (hA.test F hF L).mono inter_subset_left)
      (fun F hF L => (hB.test F hF L).tendsto.comp ht)

theorem specialize_join (h : J.Agrees (p.joinFamily A B had hbd)) (hσ : σ.IsUnitary)
    (hA : A.RegularAt ν) (hB : B.RegularAt (a.parameter ν)) (hJ : J.RegularAt ν) :
    J.op ν = p.join (A.op ν) (B.op (a.parameter ν)) :=
  h.specialize hσ hJ (p.regularAt_joinFamily had hbd hσ hA hB)

end Product
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
