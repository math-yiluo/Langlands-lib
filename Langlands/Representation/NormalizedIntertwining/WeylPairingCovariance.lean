import Langlands.Representation.NormalizedIntertwining.WeylCovariantExchange
import Langlands.Representation.Induction.CompactQuotientProof
import Langlands.Representation.Tensor.UnitaryProof

/-! # Covariance of the pairing in Weyl coordinates -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear
open scoped BigOperators NNReal

universe uF uV

variable {p n : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {T : F.TopologicalData} {B : BlockShape n}
  {π : Blocks.{uF, uV} T B} {s : Fin B.length → ℂ}

set_option maxHeartbeats 600000 in
/-- Evaluation is invariant under left translation by the ambient upper block radical. -/
theorem inducedEval_unipotent_mul (f : induced T B π s) {u : GeneralLinear n F.Carrier}
    (hu : u ∈ B.unipotentSubgroup F.Carrier) (x : GeneralLinear n F.Carrier) :
    inducedEval f (u * x) = inducedEval f x := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  let τ : Representation ℂ (B.Levi F.Carrier) (BlockTensor T B π) :=
    (leviTensor T B π s).representation
  let u₀ := (B.unipotentAmbientEquiv F.Carrier).symm ⟨u, hu⟩
  have h := Induction.eval_covariant (B.parabolic F.Carrier)
    (twist (T.parabolicHalfModulus B) (τ.comp (B.leviProjection F.Carrier)))
    f u₀.val x
  change inducedEval f (u₀.val.val * x) =
    (T.parabolicHalfModulus B u₀ : ℂ) • τ (B.leviProjection F.Carrier u₀) (inducedEval f x) at h
  have he : u₀.val.val = u := congrArg Subtype.val
    ((B.unipotentAmbientEquiv F.Carrier).apply_symm_apply ⟨u, hu⟩)
  have hproj : B.leviProjection F.Carrier u₀ = 1 := u₀.property
  simpa only [he, T.parabolicHalfModulus_unipotent B, hproj, Units.val_one, map_one,
    Module.End.one_apply, one_smul] using h

set_option maxHeartbeats 600000 in
/-- Evaluation on a left Levi translate uses the twisted tensor action and the half-modulus. -/
theorem inducedEval_levi_mul (f : induced T B π s) (m : B.Levi F.Carrier)
    (x : GeneralLinear n F.Carrier) :
    letI := T.topology
    let τ : Representation ℂ (B.Levi F.Carrier) (BlockTensor T B π) :=
      (leviTensor T B π s).representation
    inducedEval f (B.leviEmbedding F.Carrier m * x) =
      (T.leviHalfModulus B m : ℂ) • τ m (inducedEval f x) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  let τ : Representation ℂ (B.Levi F.Carrier) (BlockTensor T B π) :=
    (leviTensor T B π s).representation
  have h := Induction.eval_covariant (B.parabolic F.Carrier)
    (twist (T.parabolicHalfModulus B) (τ.comp (B.leviProjection F.Carrier)))
    f (B.leviInParabolic F.Carrier m) x
  change inducedEval f (B.leviEmbedding F.Carrier m * x) =
    (T.parabolicHalfModulus B (B.leviInParabolic F.Carrier m) : ℂ) •
      τ (B.leviProjection F.Carrier (B.leviInParabolic F.Carrier m)) (inducedEval f x) at h
  rw [T.parabolicHalfModulus_section B, B.leviProjection_section] at h
  exact h

/-- Each induced vector has a single open right stabilizer for its whole function. -/
theorem exists_openSubgroup_inducedEval_mul (f : induced T B π s) :
    letI := T.topology
    ∃ J : OpenSubgroup (GeneralLinear n F.Carrier),
      ∀ x : GeneralLinear n F.Carrier, ∀ j ∈ J, inducedEval f (x * j) = inducedEval f x := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  let ρ := twist (T.parabolicHalfModulus B)
    ((leviTensor T B π s).representation.comp (B.leviProjection F.Carrier))
  let f₀ : Induction.SmoothFunctions (B.parabolic F.Carrier) ρ := f
  obtain ⟨J, hJ⟩ := f₀.property
  exact ⟨J, fun x j hj =>
    congrArg (fun v : Induction.EquivariantFunctions (B.parabolic F.Carrier) ρ => v.val x)
      (hJ ⟨j, hj⟩)⟩

private theorem star_determinantComplexPower_neg_star (r : ℕ) (z : ℂ)
    (m : GeneralLinear r F.Carrier) :
    star (T.determinantComplexPower r (-star z) m : ℂ) *
      (T.determinantComplexPower r z m : ℂ) = 1 := by
  let a := ((T.determinantNorm r m : ℝ≥0) : ℝ)
  have ha : (0 : ℝ) ≤ a := NNReal.coe_nonneg _
  have harg : (a : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg ha]
    exact Real.pi_ne_zero.symm
  have hc := (Complex.conj_cpow (a : ℂ) (-z) harg).symm
  rw [Complex.conj_ofReal, map_neg] at hc
  have hz : (a : ℂ) ^ z ≠ 0 := by
    change (((T.determinantNorm r m : ℝ≥0) : ℝ) : ℂ) ^ z ≠ 0
    rw [← T.determinantComplexPower_apply]
    exact (T.determinantComplexPower r z m).ne_zero
  simp only [T.determinantComplexPower_apply]
  change (starRingEnd ℂ) ((a : ℂ) ^ (-(starRingEnd ℂ) z)) * (a : ℂ) ^ z = 1
  rw [hc, Complex.cpow_neg, inv_mul_cancel₀ hz]

/-- A product form pairs the two determinant twists at parameters `s` and `-conj s`
invariantly under their simultaneous block Levi actions. -/
theorem leviTensor_pairing_neg_star
    (h : ∀ i, letI := T.topology; InvariantPositiveForm (π i).representation)
    (H : BlockTensor T B π →ₗ⋆[ℂ] BlockTensor T B π →ₗ[ℂ] ℂ)
    (hH : ∀ v w : ∀ i, (π i : Type uV),
      H (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
        ∏ i, (h i).inner (v i) (w i))
    (m : B.Levi F.Carrier) (v w : BlockTensor T B π) :
    letI := T.topology
    H ((leviTensor T B π (fun i => -star (s i))).representation m v)
      ((leviTensor T B π s).representation m w) = H v w := by
  let := T.topology
  let ρ : BlockTensor T B π →ₗ[ℂ] BlockTensor T B π :=
    (leviTensor T B π (fun i => -star (s i))).representation m
  let τ : BlockTensor T B π →ₗ[ℂ] BlockTensor T B π :=
    (leviTensor T B π s).representation m
  have ht (v w : ∀ i, (π i : Type uV)) :
      H (ρ (PiTensorProduct.tprod ℂ v)) (τ (PiTensorProduct.tprod ℂ w)) =
        H (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) := by
    let ρ₀ (i : Fin B.length) : Representation ℂ (GeneralLinear (B.size i) F.Carrier) (π i) :=
      (twistedBlocks T B π (fun j => -star (s j)) i).representation
    let τ₀ (i : Fin B.length) : Representation ℂ (GeneralLinear (B.size i) F.Carrier) (π i) :=
      (twistedBlocks T B π s i).representation
    change H (FiniteTensor.external ρ₀ m (PiTensorProduct.tprod ℂ v))
      (FiniteTensor.external τ₀ m (PiTensorProduct.tprod ℂ w)) = _
    rw [FiniteTensor.external_tprod, FiniteTensor.external_tprod, hH, hH]
    apply Finset.prod_congr rfl
    intro i _
    let a : ℂ := T.determinantComplexPower (B.size i) (-star (s i)) (m i)
    let b : ℂ := T.determinantComplexPower (B.size i) (s i) (m i)
    change (h i).inner (a • (π i).representation (m i) (v i))
        (b • (π i).representation (m i) (w i)) = _
    rw [(h i).smul_left, FiniteTensor.InvariantPositiveFormProof.core_inner_smul_right,
      (h i).invariant, ← mul_assoc]
    have hab : (starRingEnd ℂ) a * b = 1 := star_determinantComplexPower_neg_star (T := T) _ _ _
    rw [hab, one_mul]
  change H (ρ v) (τ w) = H v w
  induction v using PiTensorProduct.induction_on with
  | smul_tprod a v =>
    induction w using PiTensorProduct.induction_on with
    | smul_tprod b w =>
      simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, ht]
    | add w₁ w₂ hw₁ hw₂ =>
      simp only [map_add, hw₁, hw₂]
  | add v₁ v₂ hv₁ hv₂ =>
    simp only [map_add, LinearMap.add_apply, hv₁, hv₂]

/-- Reindexing sends the twisted Levi tensor action to that on the permuted blocks. -/
theorem leviTensor_reindex (σ : Equiv.Perm (Fin B.length)) (m : B.Levi F.Carrier)
    (v : BlockTensor T B π) :
    letI := T.topology
    PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ
        ((leviTensor T B π s).representation m v) =
      (leviTensor T (permutedShape B σ) (permutedBlocks σ π) (permutedParameter σ s)).representation
        (permutedLeviEquiv B σ m) (PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ v) := by
  let := T.topology
  let ρ (i : Fin B.length) : Representation ℂ (GeneralLinear (B.size i) F.Carrier) (π i) :=
    (twistedBlocks T B π s i).representation
  let e := FiniteTensor.reindexGroup (fun i => GeneralLinear (B.size i) F.Carrier) σ.symm
  have h := FiniteTensor.reindexEquiv_apply_action σ.symm ρ (e m) v
  change FiniteTensor.reindexEquiv σ.symm ρ (FiniteTensor.external ρ (e.symm (e m)) v) = _ at h
  rw [e.symm_apply_apply] at h
  exact h

variable (σ : Equiv.Perm (Fin B.length))
  (H : BlockTensor T (permutedShape B σ) (permutedBlocks σ π) →ₗ⋆[ℂ]
    BlockTensor T (permutedShape B σ) (permutedBlocks σ π) →ₗ[ℂ] ℂ)
  (f : induced T B π s)
  (g : induced T (permutedShape B σ) (permutedBlocks σ π)
    (permutedParameter σ fun i => -star (s i)))

/-- The pairing with the second vector evaluated in the source coordinates and the first
evaluated after left translation by the Weyl representative. -/
def weylPairing (x : GeneralLinear n F.Carrier) : ℂ :=
  H (inducedEval g (weylRepresentative B σ * x))
    (PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ (inducedEval f x))

/-- The common radical points act trivially on the pairing. -/
theorem weylPairing_common_mul (z : CommonRadicalCoordinates B σ → F.Carrier)
    (x : GeneralLinear n F.Carrier) :
    weylPairing σ H f g (commonRadicalPoint B σ z * x) = weylPairing σ H f g x := by
  obtain ⟨u, hu, he⟩ := commonRadicalPoint_mem_target (F := F) B σ z
  change (weylRepresentative B σ)⁻¹ * u * ((weylRepresentative B σ)⁻¹)⁻¹ = _ at he
  rw [inv_inv] at he
  have h : weylRepresentative B σ * (commonRadicalPoint B σ z * x) =
      u * (weylRepresentative B σ * x) := by
    rw [← he]
    group
  unfold weylPairing
  rw [h, inducedEval_unipotent_mul g hu,
    inducedEval_unipotent_mul f (commonRadicalPoint_mem_source B σ z)]

set_option maxHeartbeats 600000 in
/-- On the common Levi the pairing transforms by the product of half-moduli. -/
theorem weylPairing_levi_mul
    (h : ∀ i, letI := T.topology; InvariantPositiveForm (π i).representation)
    (hH : ∀ v w : ∀ i, (permutedBlocks σ π i : Type uV),
      H (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
        ∏ i, (h (σ⁻¹ i)).inner (v i) (w i))
    (m : B.leviSubgroup F.Carrier) (x : GeneralLinear n F.Carrier) :
    weylPairing σ H f g ((m : GeneralLinear n F.Carrier) * x) =
      ((weylPairingCoefficient T B σ m : ℝ) : ℂ) * weylPairing σ H f g x := by
  let A := permutedShape B σ
  let w := weylRepresentative (F := F) B σ
  let m₀ := (B.leviEquiv F.Carrier).symm m
  let m' := permutedLeviEquiv B σ m₀
  have hm : B.leviEmbedding F.Carrier m₀ = (m : GeneralLinear n F.Carrier) :=
    congrArg Subtype.val ((B.leviEquiv F.Carrier).apply_symm_apply m)
  have hmul : w * ((m : GeneralLinear n F.Carrier) * x) =
      A.leviEmbedding F.Carrier m' * (w * x) := by
    calc
      _ = (w * (m : GeneralLinear n F.Carrier) * w⁻¹) * (w * x) := by group
      _ = _ := by rw [← hm, weylRepresentative_conj_leviEmbedding B σ m₀]; rfl
  have hf := inducedEval_levi_mul f m₀ x
  dsimp only at hf
  rw [hm] at hf
  have hg := inducedEval_levi_mul g m' (w * x)
  dsimp only at hg
  let := T.topology
  let V := BlockTensor T (permutedShape B σ) (permutedBlocks σ π)
  let R : BlockTensor T B π ≃ₗ[ℂ] V :=
    PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ
  let τ : BlockTensor T B π →ₗ[ℂ] BlockTensor T B π :=
    (leviTensor T B π s).representation m₀
  let τ' : V →ₗ[ℂ] V :=
    (leviTensor T A (permutedBlocks σ π) (permutedParameter σ s)).representation m'
  let ρ : V →ₗ[ℂ] V :=
    (leviTensor T A (permutedBlocks σ π) (permutedParameter σ fun i => -star (s i))).representation m'
  let v : V := inducedEval g (w * x)
  let z : BlockTensor T B π := inducedEval f x
  let a : ℂ := T.leviHalfModulus A m'
  let b : ℂ := T.leviHalfModulus B m₀
  have hr := leviTensor_reindex (s := s) σ m₀ (inducedEval f x)
  change R (τ z) = τ' (R z) at hr
  have hp := leviTensor_pairing_neg_star (s := permutedParameter σ s)
    (fun i => h (σ⁻¹ i)) H hH m' v (R z)
  change H (ρ v) (τ' (R z)) = H v (R z) at hp
  change inducedEval f ((m : GeneralLinear n F.Carrier) * x) = b • τ z at hf
  change inducedEval g (A.leviEmbedding F.Carrier m' * (w * x)) = a • ρ v at hg
  unfold weylPairing
  rw [hmul, hg, hf]
  change H (a • ρ v) (R (b • τ z)) = _ * H v (R z)
  rw [R.map_smul, hr]
  simp only [map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, hp, a, b, smul_eq_mul,
    T.leviHalfModulus_apply, Complex.conj_ofReal, weylPairingCoefficient,
    NNReal.coe_mul, Complex.ofReal_mul, ← mul_assoc]
  rfl

/-- The right stabilizers of both induced vectors give an open right stabilizer
of the pairing. -/
theorem exists_openSubgroup_weylPairing_mul :
    letI := T.topology
    ∃ J : OpenSubgroup (GeneralLinear n F.Carrier),
      ∀ x : GeneralLinear n F.Carrier, ∀ j ∈ J,
        weylPairing σ H f g (x * j) = weylPairing σ H f g x := by
  let := T.topology
  obtain ⟨Jf, hf⟩ := exists_openSubgroup_inducedEval_mul f
  obtain ⟨Jg, hg⟩ := exists_openSubgroup_inducedEval_mul g
  refine ⟨Jf ⊓ Jg, fun x j hj => ?_⟩
  change j ∈ Jf ∧ j ∈ Jg at hj
  simp only [weylPairing, ← mul_assoc, hg _ _ hj.2, hf _ _ hj.1]

end Langlands.NormalizedIntertwining
