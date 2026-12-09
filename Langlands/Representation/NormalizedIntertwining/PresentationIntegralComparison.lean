import Langlands.Representation.NormalizedIntertwining.InversionCoordinateComparison
import Langlands.Representation.NormalizedIntertwining.PresentationIntegralAlgebraicTests

/-!
# Comparing standard integrals under a block refinement

Two reorderings with the same coordinate permutation have the same
integration matrices. A comparison of the inducing carriers that agrees
with evaluation identifies the two unnormalized integrals.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear MeasureTheory HarmonicAnalysis

universe uF uV uW

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {B C : BlockShape N} {σ : Equiv.Perm (Fin B.length)} {τ : Equiv.Perm (Fin C.length)}
  {π : Blocks.{uF, uV} T B} {ξ : Blocks.{uF, uW} T C}
  {s : Fin B.length → ℂ} {t : Fin C.length → ℂ}

set_option maxHeartbeats 1000000 in
/-- Evaluation-compatible maps between the source and target inductions
identify standard intertwiners with the same ambient coordinate permutation. -/
theorem IsIntertwiningIntegral.congr_of_eval
    (ν : letI := T.topology; letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier)
    {A : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s)}
    {D : InducedMap T C ξ t (permutedBlocks τ ξ) (permutedParameter τ t)}
    (hA : letI := T.topology; letI := borel F.Carrier;
      IsIntertwiningIntegral ν.measure σ π s A)
    (hD : letI := T.topology; letI := borel F.Carrier;
      IsIntertwiningIntegral ν.measure τ ξ t D)
    (hperm : B.blockPermutation σ⁻¹ = C.blockPermutation τ⁻¹)
    (E : induced T B π s →ₗ[ℂ] induced T C ξ t)
    (E' : induced T (permutedShape B σ) (permutedBlocks σ π) (permutedParameter σ s) →ₗ[ℂ]
      induced T (permutedShape C τ) (permutedBlocks τ ξ) (permutedParameter τ t))
    (c : BlockTensor T B π →ₗ[ℂ] BlockTensor T C ξ)
    (hsource : ∀ f g, inducedEval (π := ξ) (s := t) (E f) g =
      c (inducedEval (π := π) (s := s) f g))
    (htarget : ∀ f g,
      (PiTensorProduct.reindex ℂ (fun i => (ξ i : Type uW)) τ).symm
        (inducedEval (π := permutedBlocks τ ξ) (s := permutedParameter τ t) (E' f) g) =
      c ((PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ).symm
        (inducedEval (π := permutedBlocks σ π) (s := permutedParameter σ s) f g))) :
    ∀ f : induced T B π s, E' (A f) = D (E f) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := isTopologicalRing T
  let := T.fieldT2
  let := T.secondCountableTopology
  let := T.generalLinearLocallyCompactSpace N
  let := T.generalLinearNonarchimedean N
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let L := C.leviSubgroup F.Carrier
  let : LocallyCompactSpace L := (C.isClosed_leviSubgroup F.Carrier).locallyCompactSpace
  have hcofinal (K : OpenSubgroup L) :
      ∃ U : OpenSubgroup L, IsCompact (U : Set L) ∧ U ≤ K :=
    compactOpenSubgroupBasis L (K : Set L) K.mem_nhds_one
  let μB := Measure.pi fun _ : InversionCoordinates B σ => ν.measure
  let μC := Measure.pi fun _ : InversionCoordinates C τ => ν.measure
  let e := MeasurableEquiv.piCongrLeft (fun _ : InversionCoordinates C τ => F.Carrier)
    (inversionCoordinatesCongr B σ C τ hperm)
  have he : MeasurePreserving e μB μC :=
    measurePreserving_inversionCoordinatesCongr B σ C τ ν.measure hperm
  have hw := weylRepresentative_eq_of_coordinate_eq (F := F) B σ C τ hperm
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  let RB := PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ
  let RC := PiTensorProduct.reindex ℂ (fun i => (ξ i : Type uW)) τ
  change inducedEval (π := permutedBlocks τ ξ) (s := permutedParameter τ t) (E' (A f)) g =
    inducedEval (π := permutedBlocks τ ξ) (s := permutedParameter τ t) (D (E f)) g
  apply RC.symm.injective
  rw [htarget]
  let bB := fun x => inducedEval (π := π) (s := s) f
    ((weylRepresentative B σ)⁻¹ * inversionRadical B σ x * g)
  let bC := fun y => inducedEval (π := ξ) (s := t) (E f)
    ((weylRepresentative C τ)⁻¹ * inversionRadical C τ y * g)
  let vB := RB.symm
    (inducedEval (π := permutedBlocks σ π) (s := permutedParameter σ s) (A f) g)
  let vC := RC.symm
    (inducedEval (π := permutedBlocks τ ξ) (s := permutedParameter τ t) (D (E f)) g)
  change c vB = vC
  have hb (x : InversionCoordinates B σ → F.Carrier) : bC (e x) = c (bB x) := by
    have hmat : inversionRadical C τ (e x) = inversionRadical B σ x := by
      let q := inversionCoordinatesCongr B σ C τ hperm
      have hq : e x = x ∘ q.symm := by
        funext i
        obtain ⟨j, rfl⟩ := q.surjective i
        rw [Function.comp_apply, Equiv.symm_apply_apply]
        exact MeasurableEquiv.piCongrLeft_apply_apply q (β := fun _ => F.Carrier) x j
      rw [hq]
      exact inversionRadical_eq_of_coordinate_eq B σ C τ hperm x
    change inducedEval (π := ξ) (s := t) (E f)
      ((weylRepresentative C τ)⁻¹ * inversionRadical C τ (e x) * g) =
        c (inducedEval (π := π) (s := s) f
          ((weylRepresentative B σ)⁻¹ * inversionRadical B σ x * g))
    rw [hsource, hmat, hw]
  have hFine : SmoothWeakIntegral.HasIntegral (embeddedInducing T C ξ t).representation
      μC bC vC := hD.hasIntegral_coordinates ⟨rfl⟩ (E f) g
  have hCoarse : SmoothWeakIntegral.HasIntegral (embeddedInducing T C ξ t).representation
      μC bC (c vB) := by
    intro ℓ
    let ℓB := ℓ.val.comp c
    have htest : (fun x => ℓ.val (bC (e x))) = fun x => ℓB (bB x) :=
      funext fun x => congrArg ℓ.val (hb x)
    have hi := he.integrable_comp_of_integrable (hFine ℓ).1
    change MeasureTheory.Integrable (fun x => ℓ.val (bC (e x))) μB at hi
    rw [htest] at hi
    refine ⟨(hFine ℓ).1, ?_⟩
    calc
      (∫ y, ℓ.val (bC y) ∂μC) = ∫ x, ℓ.val (bC (e x)) ∂μB :=
        (he.integral_comp' (fun y => ℓ.val (bC y))).symm
      _ = ∫ x, ℓB (bB x) ∂μB := by rw [htest]
      _ = ℓ.val (c vB) := hA.integral_coordinates_apply ν f g ℓB hi
  have h := hCoarse.unique hcofinal (embeddedInducing T C ξ t).isSmooth hFine
  exact h

end Langlands.NormalizedIntertwining
