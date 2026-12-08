import Langlands.Shimura.PEL.HarrisShelstadRegularCompactness
import Langlands.Representation.RealReductive.UnitaryCartan
import Langlands.Shimura.Unitary.SignatureSimilitudeDeformation

/-!
# Compactness of conjugators for separated unitary spectra

The spectral projections of a conjugate of a diagonal unitary point bound the
entries of its conjugator. The bounds are uniform on compact sets of separated
spectra and compact sets of conjugates.
-/

open Matrix Topology Langlands.Shimura
open scoped Matrix.Norms.Elementwise

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p

omit [Fintype ι] in
private theorem unitaryMatrices_inv (g : G) :
    unitaryMatrices ι n p g⁻¹ =
      productUnitaryInvolution ι n p (unitaryMatrices ι n p g) := by
  let σ := productUnitaryInvolution ι n p
  let u := g.val
  have h := (AlgebraInvolution.mem_unitary_iff σ u).mp g.property
  change ((u⁻¹ : Aˣ) : A) = σ (u : A)
  calc
    ((u⁻¹ : Aˣ) : A) = ((u⁻¹ : Aˣ) : A) * 1 := (mul_one _).symm
    _ = σ (u : A) := by rw [← h, ← mul_assoc, Units.inv_mul, one_mul]

/-- In the unitary group the inverse is determined continuously by the matrix entries,
and the matrix equations define a closed subset. -/
theorem isClosedEmbedding_unitaryMatrices :
    IsClosedEmbedding (unitaryMatrices ι n p) := by
  let σ := productUnitaryInvolution ι n p
  have hσ : Continuous (σ : A → A) := σ.linear.continuous_of_finiteDimensional
  have hclosed : IsClosed (productUnitaryGroup ι n p : Set Aˣ) := by
    rw [show (productUnitaryGroup ι n p : Set Aˣ) =
      {u : Aˣ | (u : A) * σ (u : A) = 1} from Set.ext σ.mem_unitary_iff]
    exact isClosed_eq (Units.continuous_val.mul (hσ.comp Units.continuous_val))
      continuous_const
  have he : IsClosedEmbedding (Units.embedProduct A ∘ (Subtype.val : G → Aˣ)) :=
    Units.isClosedEmbedding_embedProduct.comp hclosed.isClosedEmbedding_subtypeVal
  have heq : Units.embedProduct A ∘ (Subtype.val : G → Aˣ) =
      (fun X : A => (X, MulOpposite.op (σ X))) ∘ unitaryMatrices ι n p := by
    funext g
    exact Prod.ext rfl (congrArg MulOpposite.op (unitaryMatrices_inv g))
  exact .of_comp (isEmbedding_graph (MulOpposite.opHomeomorph.continuous.comp hσ)) (heq ▸ he)

open private KottwitzReal.diagonalSpectralProjection continuousOn_diagonalSpectralProjection
  diagonalSpectralProjection_conj from Langlands.Shimura.PEL.HarrisShelstadRegularCompactness

/-- The interpolation polynomial for the eigenvalue `d k`, evaluated at `Y`.
For a conjugate of `diagonal d` with injective `d`, this is the projection onto
the `d k` eigenspace. -/
def diagonalSpectralProjection (d : Fin n → ℂ) (k : Fin n) (Y : Mat) : Mat :=
  KottwitzReal.diagonalSpectralProjection d k Y

private theorem continuousOn_spectralProjection (k : Fin n) :
    ContinuousOn (fun z : (Fin n → ℂ) × Mat => diagonalSpectralProjection z.1 k z.2)
      {z | Function.Injective z.1} :=
  continuousOn_diagonalSpectralProjection k

private theorem spectralProjection_conj (X : Matˣ) (d : Fin n → ℂ)
    (hd : Function.Injective d) (k : Fin n) :
    diagonalSpectralProjection d k ((X⁻¹ : Matˣ).val * diagonal d * X.val) =
      (X⁻¹ : Matˣ).val * diagonal (Pi.single k (1 : ℂ)) * X.val :=
  diagonalSpectralProjection_conj X d hd k

private def matrixUnitAt (g : G) (i : ι) : Matˣ where
  val := unitaryMatrices ι n p g i
  inv := unitaryMatrices ι n p g⁻¹ i
  val_inv := congrFun g.val.val_inv i
  inv_val := congrFun g.val.inv_val i

omit [Fintype ι] in
private theorem norm_spectralProjection_conj_apply (g : G) (i : ι) (d : Fin n → ℂ)
    (hd : Function.Injective d) (k a : Fin n) :
    ‖diagonalSpectralProjection d k (unitaryMatrices ι n p g⁻¹ i * diagonal d *
      unitaryMatrices ι n p g i) a a‖ = ‖unitaryMatrices ι n p g i k a‖ ^ 2 := by
  let X := matrixUnitAt g i
  change ‖diagonalSpectralProjection d k ((X⁻¹ : Matˣ).val * diagonal d * X.val) a a‖ = _
  rw [spectralProjection_conj X d hd k]
  have hentry : ((X⁻¹ : Matˣ).val * diagonal (Pi.single k (1 : ℂ)) * X.val) a a =
      (X⁻¹ : Matˣ).val a k * X.val k a := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [Matrix.mul_diagonal]
    · intro l _ hl
      simp [Matrix.mul_diagonal, Pi.single_eq_of_ne hl]
    · simp
  have hinv := congrArg (fun Y : A => Y i a k) (unitaryMatrices_inv g)
  change (X⁻¹ : Matˣ).val a k = signatureAdjoint n (p i) X.val a k at hinv
  have hsign (j : Fin n) : ‖(if j.val < p i then (1 : ℂ) else -1)‖ = 1 := by
    split_ifs <;> simp
  change _ = ‖X.val k a‖ ^ 2
  rw [hentry, hinv, ComplexMatrix.signatureAdjoint_entry]
  simp only [norm_mul, hsign, norm_star, one_mul, mul_one, pow_two]

/-- Conjugators from a compact set of diagonal spectra with no repetitions to a compact
set in the group lie in one compact set. -/
theorem exists_compact_unitary_conjugators
    {T : Set (ι → Fin n → ℂ)} (hT : IsCompact T)
    (hinj : ∀ d ∈ T, ∀ i, Function.Injective (d i))
    {L : Set G} (hL : IsCompact L) :
    ∃ K : Set G, IsCompact K ∧
      ∀ d ∈ T, ∀ γ : G, (∀ i, unitaryMatrices ι n p γ i = diagonal (d i)) →
        ∀ g : G, g⁻¹ * γ * g ∈ L → g ∈ K := by
  let Q : Set ((ι → Fin n → ℂ) × G) := T ×ˢ L
  let P (z : (ι → Fin n → ℂ) × G) (i : ι) (k a : Fin n) : ℂ :=
    diagonalSpectralProjection (z.1 i) k (unitaryMatrices ι n p z.2 i) a a
  have hP : ContinuousOn P Q := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro k
    let b (z : (ι → Fin n → ℂ) × G) := (z.1 i, unitaryMatrices ι n p z.2 i)
    have hb : Continuous b := ((continuous_apply i).comp continuous_fst).prodMk
      ((continuous_apply i).comp
        ((isClosedEmbedding_unitaryMatrices (ι := ι) (n := n) (p := p)).continuous.comp
          continuous_snd))
    have hmap : Set.MapsTo b Q {z | Function.Injective z.1} := fun z hz => hinj z.1 hz.1 i
    have hproj := (continuousOn_spectralProjection k).comp hb.continuousOn hmap
    exact continuousOn_pi.mpr fun a =>
      (continuous_id.matrix_elem a a).comp_continuousOn hproj
  obtain ⟨R, hR⟩ := (hT.prod hL).exists_bound_of_continuousOn hP
  let B : ℝ := max R 1
  have hB : 0 ≤ B := zero_le_one.trans (le_max_right _ _)
  let K := unitaryMatrices ι n p ⁻¹' Metric.closedBall (0 : A) B
  refine ⟨K, isClosedEmbedding_unitaryMatrices.isCompact_preimage (isCompact_closedBall _ _), ?_⟩
  intro d hd γ hγ g hg
  have hentry (i : ι) (k a : Fin n) : ‖unitaryMatrices ι n p g i k a‖ ≤ B := by
    have hproj : ‖P (d, g⁻¹ * γ * g) i k a‖ ≤ R :=
      (norm_le_pi_norm _ a).trans ((norm_le_pi_norm _ k).trans
        ((norm_le_pi_norm _ i).trans (hR _ ⟨hd, hg⟩)))
    change ‖diagonalSpectralProjection (d i) k
      (unitaryMatrices ι n p g⁻¹ i * unitaryMatrices ι n p γ i *
        unitaryMatrices ι n p g i) a a‖ ≤ R at hproj
    rw [hγ, norm_spectralProjection_conj_apply g i (d i) (hinj d hd i)] at hproj
    by_cases h : ‖unitaryMatrices ι n p g i k a‖ ≤ 1
    · exact h.trans (le_max_right _ _)
    · exact (le_self_pow₀ (le_of_not_ge h) (by decide : (2 : ℕ) ≠ 0)).trans
        (hproj.trans (le_max_left _ _))
  change unitaryMatrices ι n p g ∈ Metric.closedBall (0 : A) B
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg hB).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hB).mpr fun k =>
      (pi_norm_le_iff_of_nonneg hB).mpr (hentry i k)

/-- On a compact set of angles with injective factor spectra, conjugation pulls a
compactly supported function back to functions supported in a common compact set. -/
theorem exists_compact_unitary_orbit_support
    {S : Set (TorusAngles ι n)} (hS : IsCompact S)
    (hreg : ∀ θ ∈ S, ∀ i, Function.Injective (fun k => circlePoint (θ (i, k))))
    {f : G → ℂ} (hf : HasCompactSupport f) :
    ∃ K : Set G, IsCompact K ∧
      ∀ θ ∈ S, tsupport (fun g : G => f (g⁻¹ * torusPoint ι n p θ * g)) ⊆ K := by
  let d (θ : TorusAngles ι n) (i : ι) (k : Fin n) := circlePoint (θ (i, k))
  have hd : Continuous d := continuous_pi fun i => continuous_pi fun k =>
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_apply (i, k))).mul continuous_const)
  have hinj : ∀ v ∈ d '' S, ∀ i, Function.Injective (v i) := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact hreg θ hθ
  obtain ⟨K, hK, hconj⟩ := exists_compact_unitary_conjugators (hS.image hd) hinj hf
  refine ⟨K, hK, fun θ hθ => closure_minimal ?_ hK.isClosed⟩
  intro g hg
  exact hconj (d θ) ⟨θ, hθ, rfl⟩ (torusPoint ι n p θ) (fun _ => rfl) g (subset_closure hg)

end

end Langlands.RealReductive
