import Langlands.Group.LeftQuotient
import Langlands.Shimura.PEL.HarrisShelstadRankOneAdjointMeasure
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.Units

/-! # The rank-one discriminant orbits as left quotients -/

noncomputable section

open Function Langlands.QuotientIntegration Matrix MulAction Set
open scoped Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

local notation "V" => ℝ × ℂ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "U" r => ↥(signatureUnitary 2 r)

theorem rankOneSignatureMatrix_injective (r : ℕ) : Injective (rankOneSignatureMatrix r) := by
  intro p q h
  refine Prod.ext (Complex.ofReal_injective ?_) ?_
  · simpa [rankOneSignatureMatrix] using congrArg (fun A : Mat => A 0 0) h
  · simpa [rankOneSignatureMatrix] using congrArg (fun A : Mat => A 0 1) h

private instance rankOneMulAction (r : ℕ) : MulAction (U r) V where
  smul g p := rankOneAdjointEquiv g p
  one_smul p := by
    apply rankOneSignatureMatrix_injective r
    change rankOneSignatureMatrix r (rankOneAdjointEquiv 1 p) = rankOneSignatureMatrix r p
    simp [rankOneSignatureMatrix_adjointEquiv]
  mul_smul g h p := by
    apply rankOneSignatureMatrix_injective r
    change rankOneSignatureMatrix r (rankOneAdjointEquiv (g * h) p) =
      rankOneSignatureMatrix r (rankOneAdjointEquiv g (rankOneAdjointEquiv h p))
    simp only [rankOneSignatureMatrix_adjointEquiv, Subgroup.coe_mul, Units.val_mul,
      _root_.mul_inv_rev, mul_assoc]

/-- Continuity of conjugation in the real coordinates, jointly in the group and vector. -/
theorem continuous_rankOneAdjoint (r : ℕ) :
    Continuous (fun gp : (U r) × V => rankOneAdjointEquiv gp.1 gp.2) := by
  let F : (U r) × V → Mat := fun gp =>
    gp.1.val.val * rankOneSignatureMatrix r gp.2 * (gp.1.val⁻¹).val
  have hg : Continuous (fun gp : (U r) × V => gp.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hF : Continuous F :=
    ((Units.continuous_val.comp hg).mul
      ((rankOneSignatureMatrix r).continuous_of_finiteDimensional.comp continuous_snd)).mul
      (Units.continuous_coe_inv.comp hg)
  have h₀ : Continuous fun gp => F gp 0 0 :=
    (continuous_apply 0).comp ((continuous_apply 0).comp hF)
  have h₁ : Continuous fun gp => F gp 0 1 :=
    (continuous_apply 1).comp ((continuous_apply 0).comp hF)
  apply ((Complex.continuous_re.comp h₀).prodMk h₁).congr
  intro gp
  have h : F gp = rankOneSignatureMatrix r (rankOneAdjointEquiv gp.1 gp.2) :=
    (rankOneSignatureMatrix_adjointEquiv gp.1 gp.2).symm
  simp [h, rankOneSignatureMatrix]

private instance rankOneContinuousSMul (r : ℕ) : ContinuousSMul (U r) V :=
  ⟨continuous_rankOneAdjoint r⟩

/-- The unitary stabilizer of the point in discriminant coordinates. -/
abbrev rankOneCentralizer (r : ℕ) (p : V) : Subgroup (U r) := stabilizer (U r) p

/-- The unitary orbit of the point in discriminant coordinates. -/
abbrev rankOneOrbit (r : ℕ) (p : V) : Set V := orbit (U r) p

theorem mem_rankOneCentralizer_iff (r : ℕ) (p : V) (g : U r) :
    g ∈ rankOneCentralizer r p ↔ rankOneAdjointEquiv g p = p := Iff.rfl

theorem mem_rankOneOrbit_iff (r : ℕ) (p q : V) :
    q ∈ rankOneOrbit r p ↔ ∃ g : U r, rankOneAdjointEquiv g p = q := Iff.rfl

theorem isClosed_rankOneCentralizer (r : ℕ) (p : V) :
    IsClosed (rankOneCentralizer r p : Set (U r)) := by
  have hp : Continuous (fun g : U r => (g, p)) := continuous_id.prodMk continuous_const
  have h := (continuous_rankOneAdjoint r).comp hp
  exact isClosed_eq h continuous_const

theorem isClosed_signatureUnitary_two (r : ℕ) : IsClosed (signatureUnitary 2 r : Set Matˣ) := by
  let σ := signatureAdjoint 2 r
  have hσ : Continuous (σ : Mat → Mat) := σ.linear.continuous_of_finiteDimensional
  have hs : (signatureUnitary 2 r : Set Matˣ) = {u : Matˣ | u.val * σ u.val = 1} :=
    Set.ext (AlgebraInvolution.mem_unitary_iff σ)
  rw [hs]
  exact isClosed_eq (Units.continuous_val.mul (hσ.comp Units.continuous_val)) continuous_const

/-- On a closed orbit, inverse conjugation identifies the left coset space with the orbit. -/
def rankOneOrbitQuotient (r : ℕ) (p : V) (hc : IsClosed (rankOneOrbit r p)) :
    LeftQuotient (rankOneCentralizer r p) ≃ₜ rankOneOrbit r p := by
  let O := rankOneOrbit r p
  let H := rankOneCentralizer r p
  let x : O := ⟨p, mem_orbit_self p⟩
  letI : LocallyCompactSpace O := hc.locallyCompactSpace
  letI : ProperSpace Mat := FiniteDimensional.proper ℝ Mat
  letI : SigmaCompactSpace Mat :=
    ⟨⟨fun n => Metric.closedBall 0 (n : ℝ), fun _ => isCompact_closedBall _ _,
      Metric.iUnion_closedBall_nat _⟩⟩
  letI : SigmaCompactSpace Matᵐᵒᵖ :=
    (MulOpposite.opHomeomorph : Mat ≃ₜ Matᵐᵒᵖ).symm.isClosedEmbedding.sigmaCompactSpace
  letI : SigmaCompactSpace Matˣ := Units.isClosedEmbedding_embedProduct.sigmaCompactSpace
  letI : SigmaCompactSpace (U r) := (isClosed_signatureUnitary_two r).sigmaCompactSpace
  letI : ContinuousSMul (U r) O :=
    ⟨((continuous_rankOneAdjoint r).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let F : LeftQuotient H → O := descend H (fun g => g⁻¹ • x) (by
    intro h g
    apply Subtype.ext
    change ((h.val * g)⁻¹ : U r) • p = g⁻¹ • p
    have hh : h.val • p = p := h.property
    rw [_root_.mul_inv_rev, mul_smul, inv_smul_eq_iff.mpr hh.symm])
  have hq := leftQuotient_isOpenQuotientMap H
  refine IsHomeomorph.homeomorph F ⟨?_, ?_, ?_, ?_⟩
  · exact hq.isQuotientMap.continuous_iff.mpr (continuous_inv.smul continuous_const)
  · exact hq.isOpenMap_iff.mpr
      ((isOpenMap_smul_of_sigmaCompact x).comp (Homeomorph.inv (U r)).isOpenMap)
  · intro q s he
    induction q using Quotient.inductionOn with
    | h g =>
      induction s using Quotient.inductionOn with
      | h k =>
        have h : (g⁻¹ : U r) • p = k⁻¹ • p := congrArg Subtype.val he
        apply Quotient.sound
        apply QuotientGroup.rightRel_apply.mpr
        change (k * g⁻¹) • p = p
        rw [mul_smul, h, smul_inv_smul]
  · rintro ⟨q, ⟨g, hg⟩⟩
    refine ⟨leftQuotientMap H g⁻¹, Subtype.ext ?_⟩
    change (g⁻¹⁻¹ : U r) • p = q
    rwa [inv_inv]

@[simp] theorem rankOneOrbitQuotient_apply (r : ℕ) (p : V)
    (hc : IsClosed (rankOneOrbit r p)) (g : U r) :
    ((rankOneOrbitQuotient r p hc) (leftQuotientMap (rankOneCentralizer r p) g) : V) =
      rankOneAdjointEquiv g⁻¹ p := rfl

theorem rankOneOrbit_elliptic {t : ℝ} (ht : t ≠ 0) :
    rankOneOrbit 1 (t, 0) =
      {p : V | rankOneQuadraticForm (-1) p = t ^ 2 ∧ 1 ≤ p.1 / t} := by
  ext ⟨x, z⟩
  rw [mem_rankOneOrbit_iff]
  simpa only [rankOneQuadraticForm, neg_one_mul, sub_eq_add_neg, mem_ofPred_eq,
    RankOneUnitaryConj, ← rankOneSignatureMatrix_one, ← rankOneSignatureMatrix_adjointEquiv,
    (rankOneSignatureMatrix_injective 1).eq_iff] using harrisShelstadRankOneOrbits.1 t x z ht

theorem rankOneOrbit_split {t : ℝ} (ht : 0 < t) :
    rankOneOrbit 1 (0, (t : ℂ)) = {p : V | rankOneQuadraticForm (-1) p = -(t ^ 2)} := by
  ext ⟨x, z⟩
  rw [mem_rankOneOrbit_iff]
  simpa only [rankOneQuadraticForm, neg_one_mul, sub_eq_add_neg, mem_ofPred_eq,
    RankOneUnitaryConj, ← rankOneSignatureMatrix_one, ← rankOneSignatureMatrix_adjointEquiv,
    (rankOneSignatureMatrix_injective 1).eq_iff] using harrisShelstadRankOneOrbits.2 t x z ht

private theorem signatureAdjoint_two_two (X : Mat) : signatureAdjoint 2 2 X = star X := by
  have hJ : signatureMatrix 2 2 = (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [signatureMatrix, Matrix.diagonal, one_apply]
  simp [signatureAdjoint_eq, hJ, star_eq_conjTranspose]

private theorem hermitian_definite (p : V) : (rankOneSignatureMatrix 2 p).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rankOneSignatureMatrix, rankOneSignatureSign]

theorem rankOneOrbit_definite (t : ℝ) :
    rankOneOrbit 2 (t, 0) = {p : V | rankOneQuadraticForm 1 p = t ^ 2} := by
  ext p
  have hbase : rankOneQuadraticForm 1 (t, (0 : ℂ)) = t ^ 2 := by simp [rankOneQuadraticForm]
  constructor
  · rintro ⟨g, rfl⟩
    exact (rankOneQuadraticForm_adjointEquiv g (t, 0)).trans hbase
  · intro hp
    let X := rankOneSignatureMatrix 2 (t, 0)
    let Y := rankOneSignatureMatrix 2 p
    let hX : X.IsHermitian := hermitian_definite _
    let hY : Y.IsHermitian := hermitian_definite _
    have hsign : rankOneSignatureSign 2 = 1 := by norm_num [rankOneSignatureSign]
    have hdet : X.det = Y.det := by
      simp only [X, Y, det_rankOneSignatureMatrix, hsign,
        hbase, show rankOneQuadraticForm 1 p = t ^ 2 from hp]
    have htr (q : V) : (rankOneSignatureMatrix 2 q).trace = 0 := by
      simp [rankOneSignatureMatrix, Matrix.trace_fin_two]
    have hev : hX.eigenvalues = hY.eigenvalues := hX.eigenvalues_eq_eigenvalues_iff hY |>.mpr (by
      simp only [charpoly_fin_two, X, Y, htr, show (rankOneSignatureMatrix 2 (t, 0)).det =
        (rankOneSignatureMatrix 2 p).det from hdet])
    let u : Matrix.unitaryGroup (Fin 2) ℂ := hY.eigenvectorUnitary * star hX.eigenvectorUnitary
    let g : U 2 := ⟨Unitary.toUnits u, (AlgebraInvolution.mem_unitary_iff _ _).mpr (by
      rw [signatureAdjoint_two_two]
      exact Unitary.coe_mul_star_self u)⟩
    refine ⟨g, rankOneSignatureMatrix_injective 2 ?_⟩
    change rankOneSignatureMatrix 2 (rankOneAdjointEquiv g (t, 0)) = Y
    rw [rankOneSignatureMatrix_adjointEquiv]
    change Unitary.conjStarAlgAut ℂ Mat u X = Y
    dsimp only [u]
    rw [Unitary.conjStarAlgAut_mul_apply, hX.conjStarAlgAut_star_eigenvectorUnitary, hev,
      ← hY.spectral_theorem]

/-- The regular rank-one orbits used in the elliptic and split limits are closed. -/
def HarrisShelstadRankOneClosedOrbitsStatement : Prop :=
  (∀ t : ℝ, t ≠ 0 → IsClosed (rankOneOrbit 1 (t, 0))) ∧
  (∀ t : ℝ, 0 < t → IsClosed (rankOneOrbit 1 (0, (t : ℂ)))) ∧
  (∀ t : ℝ, IsClosed (rankOneOrbit 2 (t, 0)))

theorem harrisShelstadRankOneClosedOrbits : HarrisShelstadRankOneClosedOrbitsStatement := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
  · rw [rankOneOrbit_elliptic ht]
    exact (isClosed_eq (continuous_rankOneQuadraticForm (-1)) continuous_const).inter
      (isClosed_le continuous_const (continuous_fst.div_const t))
  · rw [rankOneOrbit_split ht]
    exact isClosed_eq (continuous_rankOneQuadraticForm (-1)) continuous_const
  · rw [rankOneOrbit_definite]
    exact isClosed_eq (continuous_rankOneQuadraticForm 1) continuous_const

end Langlands.Shimura.KottwitzReal
