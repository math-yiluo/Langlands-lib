import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLiftProduct
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIntegralEvaluation

/-! # Exact composites and independence of regular domains -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Set Filter Langlands.Analysis.Meromorphic
open scoped Manifold _root_.Topology

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.MeromorphicFamily

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {a : WeylLift S P} {b : WeylLift P Q} {w v' : WeylLift S Q} {x : S.ComplexDual}

/-- Compose the operators using the product of the two representatives,
with the intersection of the two regular sets in source coordinates. -/
def composite (A : a.MeromorphicFamily σ x)
    (B : b.MeromorphicFamily (a.act σ) (a.parameter x))
    (had : Langlands.Archimedean.IsAdmissible (a.act σ).action P.zeroLevi.maximalCompact) :
    (a.inverseLift.ratio b).MeromorphicFamily σ x where
  regular := A.regular ∩ a.parameter ⁻¹' B.regular
  op t := (B.op (a.parameter t)).comp (A.op t)
  mero := (B.mero.pullback_equiv a.parameterEquiv).comp_meromorphic A.mero had

variable {A A' : a.MeromorphicFamily σ x}
  {B B' : b.MeromorphicFamily (a.act σ) (a.parameter x)}
  {C C' : w.MeromorphicFamily σ x}
  (had : Langlands.Archimedean.IsAdmissible (a.act σ).action P.zeroLevi.maximalCompact)
  (hu : σ.IsUnitary)

theorem RegularOnImaginary.composite (hA : A.RegularOnImaginary) (hB : B.RegularOnImaginary) :
    (A.composite B had).RegularOnImaginary where
  mem t ht := ⟨hA.mem _ ht, hB.mem _ (fun X => ht (a.split X))⟩
  continuous t ht := by
    let : TopologicalSpace ↥(S.normalizedInductionSmooth σ t) := S.smoothInductionTopology σ t
    let : TopologicalSpace ↥(P.normalizedInductionSmooth (a.act σ) (a.parameter t)) :=
      P.smoothInductionTopology (a.act σ) (a.parameter t)
    let : TopologicalSpace ↥(Q.normalizedInductionSmooth (b.act (a.act σ))
        (b.parameter (a.parameter t))) :=
      Q.smoothInductionTopology (b.act (a.act σ)) (b.parameter (a.parameter t))
    have h₁ : Continuous (A.op t) := hA.continuous _ ht.1
    have h₂ : Continuous (B.op (a.parameter t)) := hB.continuous _ ht.2
    have h := h₂.comp h₁
    exact h

include hu

theorem SmoothHolomorphic.composite (hA : A.SmoothHolomorphic) (hB : B.SmoothHolomorphic)
    (hr : B.RegularOnImaginary) : (A.composite B had).SmoothHolomorphic := by
  let y := a.parameter x
  let z := b.parameter y
  intro F
  change ∀ L : Q.normalizedInductionSmooth (b.act (a.act σ)) z →ₗ[ℂ] ℂ,
    Continuous[Q.smoothInductionTopology (b.act (a.act σ)) z, inferInstance] L →
      DifferentiableOn ℂ (smoothPictureCoefficient x z (A.composite B had).op F L)
        (A.composite B had).regular
  intro L hL
  let : TopologicalSpace ↥(P.normalizedInductionSmooth (a.act σ) y) :=
    P.smoothInductionTopology (a.act σ) y
  let : TopologicalSpace ↥(Q.normalizedInductionSmooth (b.act (a.act σ)) z) :=
    Q.smoothInductionTopology (b.act (a.act σ)) z
  let f (s t : S.ComplexDual) :=
    L (inPicture y z (B.op (a.parameter t)) (inPicture x y (A.op s) F))
  have he : smoothPictureCoefficient x ((a.inverseLift.ratio b).parameter x)
      (A.composite B had).op F L = fun t => f t t := by
    funext t
    exact congrArg L (inPicture_comp x y (A.op t) z (B.op (a.parameter t)) F)
  erw [he]
  let : FiniteDimensional ℂ S.ComplexDual :=
    (ParabolicPair.ComplexDual.coordinates S).symm.finiteDimensional
  refine Langlands.Analysis.SeveralComplex.differentiableOn_diag_of_separately (G := f)
    (A.composite B had).isOpen ?_ ?_
  · intro t ht
    let : TopologicalSpace ↥(P.normalizedInductionSmooth (a.act σ) (a.parameter t)) :=
      P.smoothInductionTopology (a.act σ) (a.parameter t)
    let : TopologicalSpace ↥(Q.normalizedInductionSmooth (b.act (a.act σ))
        (b.parameter (a.parameter t))) :=
      Q.smoothInductionTopology (b.act (a.act σ)) (b.parameter (a.parameter t))
    have hT : Continuous (B.op (a.parameter t)) := hr.continuous _ ht.2
    have hc : Continuous (inPicture y z (B.op (a.parameter t))) :=
      (continuous_flatTransport _ (b.parameter (a.parameter t)) z
        (b.act_unitary (a.act_unitary hu))).comp
        (hT.comp (continuous_flatTransport _ y (a.parameter t) (a.act_unitary hu)))
    exact (hA F (L.comp (inPicture y z (B.op (a.parameter t)))) (hL.comp hc)).mono
      (show (A.composite B had).regular ⊆ A.regular from inter_subset_left)
  · intro s _
    exact (hB (inPicture x y (A.op s) F) L hL).comp a.parameterEquiv.differentiable.differentiableOn
      (show MapsTo a.parameterEquiv (A.composite B had).regular B.regular from fun _ ht => ht.2)

theorem SmoothHolomorphic.continuous_origin (h : C.SmoothHolomorphic)
    (F : S.normalizedInductionSmooth σ x) (L : σ.Space →L[ℂ] ℂ) :
    ContinuousOn (fun t => L ((C.op t (flatTransport σ x t F)).val 1)) C.regular := by
  let y := w.parameter x
  let : TopologicalSpace ↥(Q.normalizedInductionSmooth (w.act σ) y) :=
    Q.smoothInductionTopology (w.act σ) y
  let E : Q.normalizedInductionSmooth (w.act σ) y →ₗ[ℂ] ℂ :=
    { toFun := fun H => L (H.val 1)
      map_add' := fun H K => L.map_add (H.val 1) (K.val 1)
      map_smul' := fun c H => L.map_smul c (H.val 1) }
  have hc : Continuous E := L.continuous.comp (continuous_section_eval (w.act_unitary hu) y 1)
  refine (h F E hc).continuousOn.congr fun t _ => ?_
  exact congrArg L (flatTransport_compact (w.act σ) (w.parameter t) y
    (C.op t (flatTransport σ x t F)) (1 : R.maximalCompact)).symm

/-- Compare different target lifts on a dense set. Evaluations at the identity
land in a common coefficient space and translations recover every value. -/
theorem SmoothHolomorphic.eq_of_dense {D : v'.MeromorphicFamily σ x}
    (hc : C.SmoothHolomorphic) (hd : D.SmoothHolomorphic) {U : Set S.ComplexDual}
    (hdense : Dense U)
    (h : ∀ t ∈ U ∩ (C.regular ∩ D.regular), ∀ F : S.normalizedInductionSmooth σ t,
      (C.op t F).val = (D.op t F).val)
    {t : S.ComplexDual} (ht : t ∈ C.regular) (ht' : t ∈ D.regular)
    (F : S.normalizedInductionSmooth σ t) : (C.op t F).val = (D.op t F).val := by
  let V := U ∩ (C.regular ∩ D.regular)
  have hv : Dense V := hdense.inter_of_isOpen_right
    (C.dense.inter_of_isOpen_right D.dense D.isOpen) (C.isOpen.inter D.isOpen)
  have : (𝓝[V] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hv t)
  funext g
  rw [← w.origin_translate (C.op t) F g, ← v'.origin_translate (D.op t) F g]
  obtain ⟨J, hJ⟩ := (flatTransport σ x t).surjective (Ind S σ t g⁻¹ F)
  rw [← hJ]
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  have h₁ := ((hc.continuous_origin hu J L t ht).mono
    (show V ⊆ C.regular from fun _ hs => hs.2.1)).tendsto
  have h₂ := ((hd.continuous_origin hu J L t ht').mono
    (show V ⊆ D.regular from fun _ hs => hs.2.2)).tendsto
  exact tendsto_nhds_unique (h₁.congr' (mem_of_superset self_mem_nhdsWithin fun s hs =>
    congrArg L (congrFun (h s hs (flatTransport σ x s J)) 1))) h₂

include had in
/-- Replacing the three families independently by equivalent meromorphic
families preserves the product throughout the new common regular domain. -/
theorem Composes.transfer (h : A.Composes B C)
    (ha : A.Agrees A') (hb : B.Agrees B') (hc : C.Agrees C')
    (rA : A.RegularOnImaginary) (rB : B.RegularOnImaginary) (rC : C.RegularOnImaginary)
    (rA' : A'.RegularOnImaginary) (rB' : B'.RegularOnImaginary) (rC' : C'.RegularOnImaginary)
    (sA : A'.SmoothHolomorphic) (sB : B'.SmoothHolomorphic) (sC : C'.SmoothHolomorphic) :
    A'.Composes B' C' := by
  intro t ht ht' ht'' F
  have hd := C.dense.inter_of_isOpen_right (A.composite B had).dense (A.composite B had).isOpen
  refine sC.eq_of_dense hu (sA.composite had hu sB rB') hd ?_ ht'' ⟨ht, ht'⟩ F
  rintro u ⟨⟨huC, huA, huB⟩, huC', huA', huB'⟩ J
  have h₁ := ha.specialize hu (rA.at_mem huA) (rA'.at_mem huA')
  have h₂ := hb.specialize (a.act_unitary hu) (rB.at_mem (ν := a.parameter u) huB)
    (rB'.at_mem huB')
  have h₃ := hc.specialize hu (rC.at_mem huC) (rC'.at_mem huC')
  change (C'.op u J).val = (B'.op (a.parameter u) (A'.op u J)).val
  rw [← h₁, ← h₂, ← h₃]
  exact h u huA huB huC J

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.MeromorphicFamily
