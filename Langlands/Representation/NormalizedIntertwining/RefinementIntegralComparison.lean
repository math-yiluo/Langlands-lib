import Langlands.HarmonicAnalysis.Distribution.RenardHeckeCompactHaar
import Langlands.Representation.Hecke.ActionIntegrand
import Langlands.Representation.NormalizedIntertwining.CompactTestIntegration
import Langlands.Representation.NormalizedIntertwining.InversionIntegralCoordinates
import Langlands.Representation.NormalizedIntertwining.RefinementTargetEquiv
import Langlands.Representation.NormalizedIntertwining.RefinementInversionCoordinates
import Langlands.Representation.NormalizedIntertwining.WeylRepresentativeGeometry

/-! # Scalar tests for the intertwining integral under refinement -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory MeasureTheory.Measure Parabolic

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (T : F.TopologicalData) {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

local notation "Bσ" => permutedShape B σ

/-- The compact Levi element in the permuted blocks. Its embedded matrix is
the Weyl conjugate of the original compact Levi element. -/
def permutedCompactLevi (m : maximalCompactLevi T B) : maximalCompactLevi T (Bσ) :=
  ⟨fun i => m.val (σ⁻¹ i), fun i _ => m.prop (σ⁻¹ i) (Set.mem_univ _)⟩

/-- Compact Levi conjugation on the inversion entries, using the original block labels. -/
def sourceInversionConjugation [MeasurableSpace F.Carrier] (m : maximalCompactLevi T B) :
    letI := T.topology
    ∀ [BorelSpace F.Carrier],
      (InversionCoordinates B σ → F.Carrier) ≃ᵐ (InversionCoordinates B σ → F.Carrier) := by
  let := T.topology
  intro _
  exact inversionConjugationEquiv B σ T (permutedCompactLevi T B σ m).val

/-- The input point after coordinate conjugation factors into an original Levi
translation and a shift of the evaluation point by the conjugate Levi element. -/
theorem inversionPoint_compactLevi_mul (m : maximalCompactLevi T B)
    (x : InversionCoordinates B σ → F.Carrier) (g : GeneralLinear N F.Carrier) :
    (weylRepresentative B σ)⁻¹ *
        inversionRadical B σ (inversionConjugation B σ (permutedCompactLevi T B σ m).val x) *
        ((Bσ).leviEmbedding F.Carrier (permutedCompactLevi T B σ m).val * g) =
      B.leviEmbedding F.Carrier m.val * ((weylRepresentative B σ)⁻¹ * inversionRadical B σ x * g) := by
  rw [inversionRadical_conj]
  have h := weylRepresentative_conj_leviEmbedding B σ m.val
  change _ = (Bσ).leviEmbedding F.Carrier (permutedCompactLevi T B σ m).val at h
  rw [← h]
  group

private theorem blockTensorRepresentation_reindex (π : Blocks.{uF, uV} T B)
    (m : maximalCompactLevi T B) (y : BlockTensor T B π) :
    let J := PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ
    J (blockTensorRepresentation T B π m.val y) =
      blockTensorRepresentation T (Bσ) (permutedBlocks σ π) (permutedCompactLevi T B σ m).val (J y) := by
  let := T.topology
  let J := PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ
  let ρ := blockTensorRepresentation T B π
  let ρ' := blockTensorRepresentation T (Bσ) (permutedBlocks σ π)
  let m' := (permutedCompactLevi T B σ m).val
  change J (ρ m.val y) = ρ' m' (J y)
  have h : J.toLinearMap.comp (ρ m.val) = (ρ' m').comp J.toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    change J (B.blockTensor (fun i => (π i).representation) m.val (PiTensorProduct.tprod ℂ v)) =
      (Bσ).blockTensor (fun i => (π (σ⁻¹ i)).representation) m' (J (PiTensorProduct.tprod ℂ v))
    rw [BlockShape.blockTensor_tprod, PiTensorProduct.reindex_tprod,
      PiTensorProduct.reindex_tprod]
    exact ((Bσ).blockTensor_tprod (fun i => (π (σ⁻¹ i)).representation) m'
      (fun i => v (σ⁻¹ i))).symm
  exact DFunLike.congr_fun h y

variable (S : BlockRefinement B) (π : Blocks.{uF, max uF uV} T B)
  (δ : ∀ i, Blocks.{uF, uV} T (S i)) (v : ∀ i, Fin (S i).length → ℝ)
  (s : Fin B.length → ℂ)

local notation "D" => B.flatten S
local notation "τ" => refinedPermutation B S σ
local notation "δD" => Parabolic.flattenedSmoothFamily F T B S δ
local notation "t" => refinedParameter B S v s
local notation "X" => (InversionCoordinates B σ → F.Carrier)

set_option maxHeartbeats 1500000 in
/-- The fine intertwining integral supplies all compact translates of fine
smooth-dual tests on the coarse integrand. -/
theorem refinementIntegral_tests [MeasurableSpace F.Carrier] (μ : Measure F.Carrier)
    (A : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s))
    (A' : InducedMap T D δD t (permutedBlocks τ δD) (permutedParameter τ t)) :
    letI := T.topology
    ∀ [BorelSpace F.Carrier] [μ.IsAddHaarMeasure]
      (e : ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i)),
      (∀ f, A' (refinementSourceEquiv T B S π δ v s e f) =
        refinementTargetEquiv T B S σ π δ v s e (A f)) →
      IsIntertwiningIntegral μ τ δD t A' →
      ∀ (f : induced T B π s) (g : GeneralLinear N F.Carrier)
        (m : maximalCompactLevi T B) (ℓ : SmoothDual (blockTensorRepresentation T D δD)),
      let ρ := blockTensorRepresentation T B π
      let L := refinementCoefficientEval T B S π δ v e
      let J := PiTensorProduct.reindex ℂ (fun i => (π i : Type (max uF uV))) σ
      let ν := Measure.pi fun _ : InversionCoordinates B σ => μ
      let G (x : X) := ℓ.val (L (ρ m.val (inducedEval f ((weylRepresentative B σ)⁻¹ * inversionRadical B σ x * g))))
      Integrable G ν ∧ (∫ x, G x ∂ν) = ℓ.val (L (ρ m.val (J.symm (inducedEval (A f) g)))) := by
  let := T.topology
  intro _ _ e hA hFine f g m ℓ
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.secondCountableTopology
  let := T.generalLinearTopologicalGroup N
  let ρ := blockTensorRepresentation T B π
  let L := refinementCoefficientEval T B S π δ v e
  let J := PiTensorProduct.reindex ℂ (fun i => (π i : Type (max uF uV))) σ
  let J' := PiTensorProduct.reindex ℂ (fun k => (δD k : Type uV)) τ
  let f' := refinementSourceEquiv T B S π δ v s e f
  let m' := permutedCompactLevi T B σ m
  let g' := (Bσ).leviEmbedding F.Carrier m'.val * g
  let ν := Measure.pi fun _ : InversionCoordinates B σ => μ
  let ν' := Measure.pi fun _ : InversionCoordinates D τ => μ
  let a := sourceInversionConjugation T B σ m
  let u (x : X) := x ∘ refinedInversionCoordinatesEquiv B σ S
  let G' (y : InversionCoordinates D τ → F.Carrier) := ℓ.val
    (inducedEval f' ((weylRepresentative D τ)⁻¹ * inversionRadical D τ y * g'))
  have hmp : MeasurePreserving (u ∘ a) ν ν' :=
    (measurePreserving_refinedInversionCoordinates B σ S μ).comp
      (measurePreserving_inversionConjugation B σ T μ m')
  have h := ((isIntertwiningIntegral_iff_coordinates T τ μ A').mp hFine f' g') ℓ
  change Integrable G' ν' ∧ (∫ y, G' y ∂ν') = ℓ.val (J'.symm (inducedEval (A' f') g')) at h
  have hpoint (x : X) : G' (u (a x)) = ℓ.val (L (ρ m.val
      (inducedEval f ((weylRepresentative B σ)⁻¹ * inversionRadical B σ x * g)))) := by
    dsimp only [G', u, a, g', f']
    rw [refined_weylRepresentative B S σ F, refined_inversionRadical,
      refinementSourceEquiv_eval]
    change ℓ.val (L (inducedEval f ((weylRepresentative B σ)⁻¹ *
      inversionRadical B σ (inversionConjugation B σ m'.val x) *
      ((Bσ).leviEmbedding F.Carrier m'.val * g)))) = _
    rw [inversionPoint_compactLevi_mul, inducedEval_compactLevi_mul T]
  have hout : J'.symm (inducedEval (A' f') g') = L (ρ m.val (J.symm (inducedEval (A f) g))) := by
    change J'.symm (inducedEval (A' (refinementSourceEquiv T B S π δ v s e f)) g') = _
    rw [hA, refinementTargetEquiv_eval]
    have he := inducedEval_compactLevi_mul T (A f) m' g
    change inducedEval (A f) g' = _ at he
    rw [he]
    have hre := blockTensorRepresentation_reindex T B σ π m (J.symm (inducedEval (A f) g))
    change J (ρ m.val (J.symm (inducedEval (A f) g))) =
      blockTensorRepresentation T (Bσ) (permutedBlocks σ π) m'.val
        (J (J.symm (inducedEval (A f) g))) at hre
    have hj : J (J.symm (inducedEval (A f) g)) = inducedEval (A f) g :=
      J.apply_symm_apply _
    have hρ := hre.trans (congrArg
      (fun z => blockTensorRepresentation T (Bσ) (permutedBlocks σ π) m'.val z) hj)
    rw [← hρ, refinementTargetCoefficientEval_reindex]
    exact J'.symm_apply_apply _
  have hcomp : Integrable (G' ∘ (u ∘ a)) ν := hmp.integrable_comp_of_integrable h.1
  have hi := (integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ h.1.aestronglyMeasurable)).symm
  rw [hmp.map_eq] at hi
  change (∫ x, G' (u (a x)) ∂ν) = (∫ y, G' y ∂ν') at hi
  change Integrable (fun x => G' (u (a x))) ν at hcomp
  simp only [hpoint] at hcomp hi
  exact ⟨hcomp, hi.trans (h.2.trans (congrArg (fun z => ℓ.val z) hout))⟩

set_option maxHeartbeats 2500000 in
/-- Under induction in stages and block reindexing, the fine standard integral
descends to the coarse standard integral. -/
theorem isIntertwiningIntegral_of_refinement [MeasurableSpace F.Carrier] (μ : Measure F.Carrier)
    (A : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s))
    (A' : InducedMap T D δD t (permutedBlocks τ δD) (permutedParameter τ t)) :
    letI := T.topology
    ∀ [BorelSpace F.Carrier] [μ.IsAddHaarMeasure],
      (∀ i, (π i).IsAdmissible) →
      ∀ (e : ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i)),
        (∀ f, A' (refinementSourceEquiv T B S π δ v s e f) =
          refinementTargetEquiv T B S σ π δ v s e (A f)) →
        IsIntertwiningIntegral μ τ δD t A' →
        IsIntertwiningIntegral μ σ π s A := by
  let := T.topology
  intro _ _ hπ e hA hFine
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.secondCountableTopology
  let := T.generalLinearTopologicalGroup N
  let := T.leviTopologicalGroup B
  apply (isIntertwiningIntegral_iff_coordinates T σ μ A).mpr
  intro f g φ
  let ρ := blockTensorRepresentation T B π
  let w := weylRepresentative (F := F) B σ
  let J := PiTensorProduct.reindex ℂ (fun i => (π i : Type (max uF uV))) σ
  let b := J.symm (inducedEval (A f) g)
  let ν := Measure.pi fun _ : InversionCoordinates B σ => μ
  let U (x : X) := inducedEval f (w⁻¹ * inversionRadical B σ x * g)
  let Λ := maximalCompactLevi T B × SmoothDual (blockTensorRepresentation T D δD)
  let l (i : Λ) : Module.Dual ℂ (BlockTensor T B π) :=
    i.2.val.comp ((refinementCoefficientEval T B S π δ v e).comp (ρ i.1.val))
  have hl (i : Λ) : Integrable (fun x => l i (U x)) ν ∧
      (∫ x, l i (U x) ∂ν) = l i b :=
    refinementIntegral_tests T B σ S π δ v s μ A A' e hA hFine f g i.1 i.2
  have hρ : IsAdmissible ρ := FiniteTensor.isAdmissible_external _ hπ
  obtain ⟨Kφ, hφ⟩ := SupercuspidalRemarks.exists_openSubgroup_invariant_of_isSmoothVector_dual
    ρ φ.property
  let d : B.Levi F.Carrier →* GeneralLinear N F.Carrier :=
    (MulAut.conj (g⁻¹ * w)).toMonoidHom.comp (B.leviEmbedding F.Carrier)
  have hd : Continuous d := (IsTopologicalGroup.continuous_conj _).comp
    (B.leviEmbeddingContinuous F.Carrier).continuous
  let H := (rightStabilizer f ⊓ rightStabilizer (A f)).comap d hd
  obtain ⟨K, hK, hle⟩ := T.leviCompactOpenCofinal B ((maximalCompactLeviOpen T B ⊓ Kφ) ⊓ H)
  let : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.mp hK
  let : MeasurableSpace K.toSubgroup := borel K.toSubgroup
  let : BorelSpace K.toSubgroup := ⟨rfl⟩
  let η : Measure K.toSubgroup := haarMeasure ⊤
  let : IsProbabilityMeasure η := Distribution.RenardHecke.isProbabilityMeasure_haarMeasure_top
  let ρK : _root_.Representation ℂ K.toSubgroup (BlockTensor T B π) :=
    ρ.comp K.toSubgroup.subtype
  let : Module.Finite ℂ ρK.invariants := hρ.2 K
  have hρK : Representation.AlgebraicCompact.HasFiniteContinuousOrbits ρK := by
    intro y
    have h : IsLocallyConstant (fun k : K.toSubgroup => ρK k y) :=
      (Hecke.orbitMap_locallyConstant ρ (hρ.1 y)).comp_continuous continuous_subtype_val
    exact ⟨Submodule.fg_span h.range_finite, fun ψ => (h.comp ψ).continuous⟩
  let m (k : K.toSubgroup) : maximalCompactLevi T B := ⟨k.val, (hle k.property).1.1⟩
  let c (k : K.toSubgroup) := (Bσ).leviEmbedding F.Carrier (permutedCompactLevi T B σ (m k)).val
  have hc (k : K.toSubgroup) : c k = g * d k.val * g⁻¹ := by
    have h := weylRepresentative_conj_leviEmbedding B σ k.val
    change w * B.leviEmbedding F.Carrier k.val * w⁻¹ = c k at h
    rw [← h]
    simp [d, MulAut.conj_apply, w, mul_assoc]
  let a (k : K.toSubgroup) := sourceInversionConjugation T B σ (m k)
  have ha (k : K.toSubgroup) : MeasurePreserving (a k) ν ν :=
    measurePreserving_inversionConjugation B σ T μ (permutedCompactLevi T B σ (m k))
  have hU (k : K.toSubgroup) (x : X) : U (a k x) = ρK k (U x) := by
    have h := inversionPoint_compactLevi_mul T B σ (m k) x ((c k)⁻¹ * g)
    change w⁻¹ * inversionRadical B σ (a k x) * (c k * ((c k)⁻¹ * g)) =
      B.leviEmbedding F.Carrier (m k).val *
        (w⁻¹ * inversionRadical B σ x * ((c k)⁻¹ * g)) at h
    simp only [mul_inv_cancel_left] at h
    have hshift : (c k)⁻¹ * g = g * (d k.val)⁻¹ := by rw [hc]; group
    have hk : (d k.val)⁻¹ ∈ rightStabilizer f :=
      (rightStabilizer f).inv_mem (hle k.property).2.1
    change inducedEval f (w⁻¹ * inversionRadical B σ (a k x) * g) = ρK k (U x)
    rw [h, inducedEval_compactLevi_mul T, hshift, ← mul_assoc,
      inducedEval_mul_rightStabilizer f hk]
    rfl
  have hb : b ∈ ρK.invariants := by
    intro k
    have hk : d k.val ∈ rightStabilizer (A f) := (hle k.property).2.2
    have h := inducedEval_compactLevi_mul T (A f) (permutedCompactLevi T B σ (m k)) g
    change inducedEval (A f) (c k * g) =
      blockTensorRepresentation T (Bσ) (permutedBlocks σ π)
        (permutedCompactLevi T B σ (m k)).val (inducedEval (A f) g) at h
    rw [hc, inv_mul_cancel_right, inducedEval_mul_rightStabilizer (A f) hk] at h
    apply J.injective
    refine (blockTensorRepresentation_reindex T B σ π (m k) b).trans ?_
    exact (congrArg (blockTensorRepresentation T (Bσ) (permutedBlocks σ π)
      (permutedCompactLevi T B σ (m k)).val) (J.apply_symm_apply _)).trans
      (h.symm.trans (J.apply_symm_apply _).symm)
  have hsep (y : ρK.invariants) (hy : ∀ i, l i y.val = 0) : y = 0 :=
    Subtype.ext (refinementScalarTests_separate T B S π δ v e y.val fun m ℓ => hy (m, ℓ))
  have hpair : Continuous (fun z : K.toSubgroup × X => a z.1 z.2) := by
    have hperm : Continuous (fun z : K.toSubgroup × X =>
        (permutedCompactLevi T B σ (m z.1)).val) := by
      exact continuous_pi fun i =>
        (continuous_apply (σ⁻¹ i)).comp (continuous_subtype_val.comp continuous_fst)
    exact (continuous_inversionConjugation B σ T).comp (hperm.prodMk continuous_snd)
  have hloc : IsLocallyConstant (fun z : K.toSubgroup × X => U (a z.1 z.2)) :=
    (inducedEval_isLocallyConstant T f).comp_continuous
      ((continuous_const.mul ((continuous_inversionRadical B σ T).comp hpair)).mul continuous_const)
  exact SmoothWeakIntegral.integrate_of_separating_compact_tests ρK hρK η ν a ha
    hU hb l hsep (fun i => (hloc.comp (l i)).continuous.measurable) hl φ.val
    (fun k y => hφ k.val (hle k.property).1.2 y)

end Langlands.NormalizedIntertwining
