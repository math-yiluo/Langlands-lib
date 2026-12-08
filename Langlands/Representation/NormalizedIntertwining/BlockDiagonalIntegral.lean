import Langlands.Representation.NormalizedIntertwining.BlockDiagonalMatrices
import Langlands.HarmonicAnalysis.SmoothWeakFubini
import Langlands.Representation.Tensor.SmoothDualSurjectivityProof
import Langlands.Representation.Geometric.FlattenedLevi
import Mathlib.MeasureTheory.Integral.Pi
import Langlands.Representation.NormalizedIntertwining.CompactExtension
import Langlands.Representation.NormalizedIntertwining.InversionIntegralCoordinates

/-!
# Intertwining integrals of block-diagonal permutations in stages

The weak intertwining integral of a block-diagonal permutation, evaluated on a section induced
in stages, is the regrouped tensor of the weak integrals of the inner permutations: the
integration variable splits over the outer blocks, the integrand is a pure tensor of inner
integrands, and weak integrals of pure tensors multiply. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory
open scoped TensorProduct

section ProductIntegral

variable {I : Type*} [Fintype I] {G X V : I → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- The tensor product of weak integrals over a product of measure spaces. -/
theorem hasIntegral_tprod_of_admissible (ρ : ∀ i, Representation ℂ (G i) (V i))
    (hadm : ∀ i, IsAdmissible (ρ i))
    (hcof : ∀ i (K : OpenSubgroup (G i)), ∃ L : OpenSubgroup (G i),
      IsCompact (L : Set (G i)) ∧ L ≤ K)
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, X i → V i) (v : ∀ i, V i)
    (h : ∀ i, SmoothWeakIntegral.HasIntegral (ρ i) (μ i) (f i) (v i)) :
    SmoothWeakIntegral.HasIntegral (FiniteTensor.external ρ) (Measure.pi μ)
      (fun x => PiTensorProduct.tprod ℂ (fun i => f i (x i))) (PiTensorProduct.tprod ℂ v) := by
  intro ℓ
  obtain ⟨L, rfl⟩ := FiniteTensor.smoothDualTensorMap_surjective ρ hadm hcof ℓ
  let T : (⨂[ℂ] i, SmoothDual (ρ i)) →ₗ[ℂ]
      ((⨂[ℂ] i, V i) →ₗ[ℂ] ℂ) :=
    (smoothDualPairing (FiniteTensor.external ρ)).comp
      (FiniteTensor.smoothDualTensorMap ρ)
  let U (x : ∀ i, X i) : ⨂[ℂ] i, V i :=
    PiTensorProduct.tprod ℂ (fun i => f i (x i))
  change Integrable (fun x => T L (U x)) (Measure.pi μ) ∧
    (∫ x, T L (U x) ∂Measure.pi μ) = T L (PiTensorProduct.tprod ℂ v)
  induction L using PiTensorProduct.induction_on with
  | smul_tprod c l =>
    let g (i : I) (x : X i) := (l i).val (f i x)
    have he (w : ∀ i, V i) :
        T (c • PiTensorProduct.tprod ℂ l)
            (PiTensorProduct.tprod ℂ w) = c * ∏ i, (l i).val (w i) := by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact congrArg (c * ·) (FiniteTensor.smoothDualTensorMap_tprod_apply ρ l w)
    simp only [U, he]
    refine ⟨(Integrable.fintype_prod_dep fun i => (h i (l i)).1).const_mul c, ?_⟩
    rw [integral_const_mul, integral_fintype_prod_eq_prod g]
    exact congrArg (c * ·) (Finset.prod_congr rfl fun i _ => (h i (l i)).2)
  | add L₁ L₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply]
    exact ⟨h₁.1.add h₂.1, (integral_add h₁.1 h₂.1).trans (congrArg₂ (· + ·) h₁.2 h₂.2)⟩

end ProductIntegral

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, uV} T (S g)) (σ : ∀ g, Equiv.Perm (Fin (S g).length))

local notation "e" => B.flattenBlockEquiv S
local notation "w" => blockDiagonalPermutation B S σ

/-- The block-diagonal Levi point `w_g⁻¹ n_g(x_g)` of the inner permutations. -/
def blockDiagonalRadicalLevi (x : InversionCoordinates (B.flatten S) w → F.Carrier) :
    B.Levi F.Carrier :=
  fun g => (weylRepresentative (F := F) (S g) (σ g))⁻¹ *
    inversionRadical (S g) (σ g) (fun q => x (blockDiagonalInversionCoordinatesEquiv B S σ ⟨g, q⟩))

theorem weylInv_mul_inversionRadical_blockDiagonal
    (x : InversionCoordinates (B.flatten S) w → F.Carrier) :
    (weylRepresentative (F := F) (B.flatten S) w)⁻¹ * inversionRadical (B.flatten S) w x =
      B.leviEmbedding F.Carrier (blockDiagonalRadicalLevi B S σ x) := by
  rw [weylRepresentative_blockDiagonal B S σ F, inversionRadical_blockDiagonal B S σ x,
    ← map_inv, ← map_mul]
  rfl

theorem determinantNorm_inversionRadical {N' : ℕ} (D : BlockShape N')
    (η : Equiv.Perm (Fin D.length)) (x : InversionCoordinates D η → F.Carrier) :
    T.determinantNorm N' (inversionRadical D η x) = 1 := by
  have hr : GeneralLinear.determinant (inversionRadical D η x) = 1 := by
    apply Units.ext
    exact (permutedShape D η).det_radicalMatrix F.Carrier _
  change T.normalizedAbsUnits (GeneralLinear.determinant (inversionRadical D η x)) = 1
  rw [hr, map_one]

theorem determinantNorm_blockDiagonalRadicalLevi
    (x : InversionCoordinates (B.flatten S) w → F.Carrier) (g : Fin B.length) :
    T.determinantNorm (B.size g) (blockDiagonalRadicalLevi B S σ x g) = 1 := by
  have hw : T.determinantNorm (B.size g) (weylRepresentative (F := F) (S g) (σ g)) = 1 :=
    determinantNorm_eq_one_of_mem_integralSubgroup (T := T) _
      (weylRepresentative_mem_maximalCompact T (S g) (σ g))
  rw [blockDiagonalRadicalLevi, map_mul, map_inv, hw, inv_one, one_mul,
    determinantNorm_inversionRadical]

set_option maxHeartbeats 1000000 in
/-- Regrouping the inner tensors into the flattened tensor intertwines the product of the inner
Levi actions with the flattened Levi action. -/
theorem flattenCoefficientTensor_comp_external (m : ∀ g, (S g).Levi F.Carrier) :
    letI := T.topology
    (Parabolic.flattenCoefficientTensor B S (fun g j => (δ g j : Type uV))).toLinearMap.comp
        (FiniteTensor.external (fun g => blockTensorRepresentation T (S g) (δ g)) m) =
      ((blockTensorRepresentation T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ))
          ((flattenedLeviProductEquiv F.Carrier B S).symm m)).comp
        (Parabolic.flattenCoefficientTensor B S (fun g j => (δ g j : Type uV))).toLinearMap := by
  let := T.topology
  let V (g : Fin B.length) (j : Fin (S g).length) := (δ g j : Type uV)
  let E := Parabolic.flattenCoefficientTensor B S V
  let R := FiniteTensor.sigmaRegroupLinearEquiv ℂ (fun g => Fin (S g).length)
    (fun q => V q.1 q.2)
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := R.surjective x
  suffices h : (E.toLinearMap.comp
      (FiniteTensor.external (fun g => blockTensorRepresentation T (S g) (δ g)) m)).comp
        R.toLinearMap =
      (((blockTensorRepresentation T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ))
        ((flattenedLeviProductEquiv F.Carrier B S).symm m)).comp E.toLinearMap).comp
          R.toLinearMap by
    exact LinearMap.congr_fun h y
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  change E (FiniteTensor.external (fun g => blockTensorRepresentation T (S g) (δ g)) m
      (R (PiTensorProduct.tprod ℂ v))) =
    (blockTensorRepresentation T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ))
      ((flattenedLeviProductEquiv F.Carrier B S).symm m) (E (R (PiTensorProduct.tprod ℂ v)))
  simp only [R, FiniteTensor.sigmaRegroupLinearEquiv_tprod, E,
    FiniteTensor.external_tprod, Parabolic.flattenCoefficientTensor_tprod]
  erw [FiniteTensor.external_tprod
    (fun k => (Parabolic.flattenedSmoothFamily F T B S δ k).representation) _
    (fun k => v ⟨((B.flattenBlockEquiv S).symm k).1, ((B.flattenBlockEquiv S).symm k).2⟩)]
  rfl

theorem blockDiagonalInversionCoordinateFunctions_apply [MeasurableSpace F.Carrier]
    (x : InversionCoordinates (B.flatten S) w → F.Carrier) (g : Fin B.length)
    (q : InversionCoordinates (S g) (σ g)) :
    blockDiagonalInversionCoordinateFunctions (F := F) B S σ x g q =
      x (blockDiagonalInversionCoordinatesEquiv B S σ ⟨g, q⟩) := by
  let c := blockDiagonalInversionCoordinatesEquiv B S σ
  change MeasurableEquiv.piCongrLeft (fun _ => F.Carrier) c.symm x ⟨g, q⟩ = x (c ⟨g, q⟩)
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => F.Carrier) c.symm x (c ⟨g, q⟩)
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- The block-diagonal radical Levi point in the coordinates of the inner permutations. -/
theorem blockDiagonalRadicalLevi_apply [MeasurableSpace F.Carrier]
    (x : InversionCoordinates (B.flatten S) w → F.Carrier) (g : Fin B.length) :
    blockDiagonalRadicalLevi B S σ x g =
      (weylRepresentative (F := F) (S g) (σ g))⁻¹ *
        inversionRadical (S g) (σ g) (blockDiagonalInversionCoordinateFunctions (F := F) B S σ x g) := by
  rw [blockDiagonalRadicalLevi]
  congr 2
  funext q
  rw [blockDiagonalInversionCoordinateFunctions_apply]

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 4000000 in
/-- Weak integral in stages for a pure tensor of inner functions: the coordinate integral of
the fine section `x ↦ f(w⁻¹ n(x))` is the regrouped tensor of the inner integrals. -/
theorem hasIntegral_blockDiagonal_tprod [MeasurableSpace F.Carrier]
    (hF : letI := T.topology; BorelSpace F.Carrier) (μ : Measure F.Carrier) [SigmaFinite μ]
    (u : ∀ g, Fin (S g).length → ℂ)
    (hδ : letI := T.topology; ∀ g j, (δ g j).IsAdmissible)
    (A : ∀ g, InducedMap T (S g) (δ g) (u g) (permutedBlocks (σ g) (δ g))
      (permutedParameter (σ g) (u g)))
    (hA : ∀ g, IsIntertwiningIntegral μ (σ g) (δ g) (u g) (A g))
    (φ : ∀ g, (innerBlocks T B S δ u g : Type (max uF uV))) :
    letI := T.topology
    SmoothWeakIntegral.HasIntegral
      (blockTensorRepresentation T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ))
      (Measure.pi fun _ : InversionCoordinates (B.flatten S) w => μ)
      (fun x => stagesTensorEvaluation T B S δ u (blockDiagonalRadicalLevi B S σ x)
        (PiTensorProduct.tprod ℂ φ))
      (Parabolic.flattenCoefficientTensor B S (fun g j => (δ g j : Type uV))
        (PiTensorProduct.tprod ℂ (fun g =>
          (PiTensorProduct.reindex ℂ (fun j => (δ g j : Type uV)) (σ g)).symm
            (inducedEval (A g (φ g)) 1)))) := by
  let := T.topology
  have : ∀ g, IsTopologicalGroup ((S g).Levi F.Carrier) := fun g => T.leviTopologicalGroup (S g)
  have : BorelSpace F.Carrier := hF
  -- the inner integrals at the identity
  have hinner (g : Fin B.length) := ((isIntertwiningIntegral_iff_coordinates T (σ g) μ (A g)).mp (hA g))
    (φ g) 1
  -- admissibility and cofinality of the inner Levi actions
  have hadm (g : Fin B.length) : IsAdmissible (blockTensorRepresentation T (S g) (δ g)) :=
    FiniteTensor.isAdmissible_external _ (fun j => hδ g j)
  have hcof (g : Fin B.length) : ∀ K : OpenSubgroup ((S g).Levi F.Carrier),
      ∃ L : OpenSubgroup ((S g).Levi F.Carrier),
        IsCompact (L : Set ((S g).Levi F.Carrier)) ∧ L ≤ K := by
    let := T.leviNonarchimedean (S g)
    let := T.leviLocallyCompactSpace (S g)
    exact Aubert.General.compactOpenCofinal_of_nonarchimedean _
  have hp := hasIntegral_tprod_of_admissible (fun g => blockTensorRepresentation T (S g) (δ g))
    hadm hcof (fun _ => Measure.pi fun _ => μ) _ _ hinner
  -- regroup into the flattened tensor
  let E := Parabolic.flattenCoefficientTensor B S (fun g j => (δ g j : Type uV))
  let ψ := flattenedLeviProductEquivContinuous F.Carrier B S
  let ρf := blockTensorRepresentation T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ)
  let Eint : (FiniteTensor.external (fun g => blockTensorRepresentation T (S g) (δ g))).IntertwiningMap
      (ρf.comp ψ.symm.toMonoidHom) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ E.toLinearMap fun m v =>
      LinearMap.congr_fun (flattenCoefficientTensor_comp_external T B S δ m) v
  have hq := (SmoothWeakIntegral.hasIntegral_comp_continuousMulEquiv_iff ρf ψ.symm _ _ _).mp
    (hp.map Eint)
  -- change of coordinates
  have hm := (SmoothWeakIntegral.hasIntegral_measurePreserving_equiv_iff (ρ := ρf)
    (blockDiagonalInversionCoordinateFunctions (F := F) B S σ)
    (measurePreserving_blockDiagonalInversionCoordinateFunctions B S σ μ) _ _).mp hq
  refine (congrArg (fun F' => SmoothWeakIntegral.HasIntegral ρf _ F' _) ?_).mp hm
  funext x
  rw [stagesTensorEvaluation_tprod]
  change E (PiTensorProduct.tprod ℂ _) = E (PiTensorProduct.tprod ℂ _)
  congr 2
  funext g
  rw [blockDiagonalRadicalLevi_apply, mul_one]

/-- The value of an inner operator at the identity, in the source tensor order. -/
def innerIntegralValue (u : ∀ g, Fin (S g).length → ℂ)
    (A : ∀ g, InducedMap T (S g) (δ g) (u g) (permutedBlocks (σ g) (δ g))
      (permutedParameter (σ g) (u g))) (g : Fin B.length) :
    (innerBlocks T B S δ u g : Type (max uF uV)) →ₗ[ℂ] BlockTensor T (S g) (δ g) where
  toFun φ := (PiTensorProduct.reindex ℂ (fun j => (δ g j : Type uV)) (σ g)).symm
    (inducedEval (A g φ) 1)
  map_add' φ ψ := by
    rw [map_add]
    exact map_add _ _ _
  map_smul' c φ := by
    rw [map_smul]
    exact map_smul _ c _

/-- The regrouped tensor of the inner operator values. -/
def stagesIntegralValue (u : ∀ g, Fin (S g).length → ℂ)
    (A : ∀ g, InducedMap T (S g) (δ g) (u g) (permutedBlocks (σ g) (δ g))
      (permutedParameter (σ g) (u g))) :
    BlockTensor T B (innerBlocks T B S δ u) →ₗ[ℂ]
      BlockTensor T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ) :=
  (Parabolic.flattenCoefficientTensor B S (fun g j => (δ g j : Type uV))).toLinearMap.comp
    (PiTensorProduct.map (innerIntegralValue T B S δ σ u A))

set_option backward.isDefEq.respectTransparency.types true in
theorem stagesIntegralValue_tprod (u : ∀ g, Fin (S g).length → ℂ)
    (A : ∀ g, InducedMap T (S g) (δ g) (u g) (permutedBlocks (σ g) (δ g))
      (permutedParameter (σ g) (u g)))
    (φ : ∀ g, (innerBlocks T B S δ u g : Type (max uF uV))) :
    stagesIntegralValue T B S δ σ u A (PiTensorProduct.tprod ℂ φ) =
      Parabolic.flattenCoefficientTensor B S (fun g j => (δ g j : Type uV))
        (PiTensorProduct.tprod ℂ (fun g =>
          (PiTensorProduct.reindex ℂ (fun j => (δ g j : Type uV)) (σ g)).symm
            (inducedEval (A g (φ g)) 1))) :=
  congrArg (fun z => Parabolic.flattenCoefficientTensor B S (fun g j => (δ g j : Type uV)) z)
    (PiTensorProduct.map_tprod (innerIntegralValue T B S δ σ u A) φ)

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 2000000 in
/-- Weak integral in stages for every outer tensor. -/
theorem hasIntegral_blockDiagonal [MeasurableSpace F.Carrier]
    (hF : letI := T.topology; BorelSpace F.Carrier) (μ : Measure F.Carrier) [SigmaFinite μ]
    (u : ∀ g, Fin (S g).length → ℂ)
    (hδ : letI := T.topology; ∀ g j, (δ g j).IsAdmissible)
    (A : ∀ g, InducedMap T (S g) (δ g) (u g) (permutedBlocks (σ g) (δ g))
      (permutedParameter (σ g) (u g)))
    (hA : ∀ g, IsIntertwiningIntegral μ (σ g) (δ g) (u g) (A g))
    (v : BlockTensor T B (innerBlocks T B S δ u)) :
    letI := T.topology
    SmoothWeakIntegral.HasIntegral
      (blockTensorRepresentation T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ))
      (Measure.pi fun _ : InversionCoordinates (B.flatten S) w => μ)
      (fun x => stagesTensorEvaluation T B S δ u (blockDiagonalRadicalLevi B S σ x) v)
      (stagesIntegralValue T B S δ σ u A v) := by
  let := T.topology
  induction v using PiTensorProduct.induction_on with
  | smul_tprod c φ =>
    have h := (hasIntegral_blockDiagonal_tprod T B S δ σ hF μ u hδ A hA φ).smul c
    rw [← stagesIntegralValue_tprod T B S δ σ u A φ] at h
    convert h using 1
    · funext x
      exact map_smul _ c _
    · exact map_smul _ c _
  | add v₁ v₂ h₁ h₂ =>
    convert h₁.add h₂ using 1
    · funext x
      exact map_add _ _ _
    · exact map_add _ _ _

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 4000000 in
/-- Intertwining integral in stages: on a section obtained by induction in stages, the
intertwining integral of the block-diagonal permutation evaluates to the regrouped tensor of
the inner intertwining integrals at the identity. -/
theorem blockDiagonal_integral_value [MeasurableSpace F.Carrier]
    (hF : letI := T.topology; BorelSpace F.Carrier) (μ : Measure F.Carrier) [SigmaFinite μ]
    (u : ∀ g, Fin (S g).length → ℂ)
    (hδ : letI := T.topology; ∀ g j, (δ g j).IsAdmissible)
    (A : ∀ g, InducedMap T (S g) (δ g) (u g) (permutedBlocks (σ g) (δ g))
      (permutedParameter (σ g) (u g)))
    (hA : ∀ g, IsIntertwiningIntegral μ (σ g) (δ g) (u g) (A g))
    (Af : InducedMap T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ)
      (flatParameter B S u) (permutedBlocks w (Parabolic.flattenedSmoothFamily F T B S δ))
      (permutedParameter w (flatParameter B S u)))
    (hAf : IsIntertwiningIntegral μ w (Parabolic.flattenedSmoothFamily F T B S δ)
      (flatParameter B S u) Af)
    (F' : induced T B (innerBlocks T B S δ u) 0) (x : GeneralLinear N F.Carrier) :
    (PiTensorProduct.reindex ℂ
        (fun k => (Parabolic.flattenedSmoothFamily F T B S δ k : Type uV)) w).symm
      (inducedEval (Af (coarseStagesEquiv T B S δ u F')) x) =
      stagesIntegralValue T B S δ σ u A (inducedEval F' x) := by
  let := T.topology
  let := T.leviTopology (B.flatten S)
  let := T.leviTopologicalGroup (B.flatten S)
  have : BorelSpace F.Carrier := hF
  have hc := ((isIntertwiningIntegral_iff_coordinates T w μ Af).mp hAf)
    (coarseStagesEquiv T B S δ u F') x
  have hint : (fun y => inducedEval (coarseStagesEquiv T B S δ u F')
      ((weylRepresentative (F := F) (B.flatten S) w)⁻¹ * inversionRadical (B.flatten S) w y * x)) =
      fun y => stagesTensorEvaluation T B S δ u (blockDiagonalRadicalLevi B S σ y)
        (inducedEval F' x) := by
    funext y
    rw [weylInv_mul_inversionRadical_blockDiagonal B S σ y]
    exact coarseStages_eval_levi T B S δ u F' (blockDiagonalRadicalLevi B S σ y)
      (determinantNorm_blockDiagonalRadicalLevi T B S σ y) x
  rw [hint] at hc
  have h2 := hasIntegral_blockDiagonal T B S δ σ hF μ u hδ A hA (inducedEval F' x)
  have hsm : IsSmooth (blockTensorRepresentation T (B.flatten S)
      (Parabolic.flattenedSmoothFamily F T B S δ)) :=
    FiniteTensor.isSmooth_external _ (fun k => (Parabolic.flattenedSmoothFamily F T B S δ k).property)
  exact SmoothWeakIntegral.HasIntegral.unique (T.leviCompactOpenCofinal (B.flatten S)) hsm hc h2

end Langlands.NormalizedIntertwining
