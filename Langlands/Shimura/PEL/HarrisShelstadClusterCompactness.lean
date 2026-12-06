import Langlands.Shimura.PEL.HarrisKottwitzClosedOrbits
import Langlands.Shimura.PEL.HarrisNonEllipticDeformation
import Langlands.Shimura.Unitary.SignatureSpectralCluster

/-! Uniform compactness modulo the centralizer of the limiting spectral clusters. -/

noncomputable section

open Algebra NumberField Matrix Set Topology
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

section Matrices

variable {n : ℕ}

local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private def clusterIndices (a : V) (c : ℂ) : Finset (Fin n) := Finset.univ.filter fun i => a i = c

private def recombineClusters (a d : V) (Y : Mat) : Mat :=
  ∑ c ∈ Finset.univ.image a, c • spectralClusterProjection (clusterIndices a c) d Y

private theorem separated_clusterIndices (a d : V) (h : ∀ i j, a i ≠ a j → d i ≠ d j) (c : ℂ) :
    ∀ i ∈ clusterIndices a c, ∀ j ∉ clusterIndices a c, d i ≠ d j := by
  intro i hi j hj
  apply h i j
  simp [clusterIndices] at hi hj
  rwa [hi, ne_comm]

private theorem recombineClusters_diagonal (a d : V) (h : ∀ i j, a i ≠ a j → d i ≠ d j) :
    recombineClusters a d (diagonal d) = diagonal a := by
  unfold recombineClusters
  simp_rw [fun c => signatureSpectralCluster (clusterIndices a c) d (separated_clusterIndices a d h c)]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    rw [Finset.sum_eq_single (a i)]
    · simp [clusterIndices]
    · intro c _ hne
      simp [clusterIndices, Ne.symm hne]
    · intro hn
      exact False.elim (hn (Finset.mem_image_of_mem a (Finset.mem_univ i)))
  · simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij]

private theorem recombineClusters_conj (a d : V) (Y : Mat) (u : Matˣ) :
    recombineClusters a d (u.val * Y * (u⁻¹ : Matˣ).val) =
      u.val * recombineClusters a d Y * (u⁻¹ : Matˣ).val := by
  unfold recombineClusters
  simp_rw [spectralClusterProjection_conj, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

private theorem continuousOn_recombineClusters (a : V) :
    ContinuousOn (fun p : V × Mat => recombineClusters a p.1 p.2)
      {p | ∀ i j, a i ≠ a j → p.1 i ≠ p.1 j} := by
  unfold recombineClusters
  apply continuousOn_finsetSum
  intro c _
  have hp := (continuousOn_spectralClusterProjection (clusterIndices a c)).mono
    (t := {p : V × Mat | ∀ i j, a i ≠ a j → p.1 i ≠ p.1 j}) fun p hp =>
      separated_clusterIndices a p.1 hp c
  exact hp.const_smul c

private theorem continuousOn_recombineClusters_comp {Z : Type*} [TopologicalSpace Z]
    (a : V) {T : Set Z} (d : Z → V) (Y : Z → Mat) (hd : Continuous d) (hY : Continuous Y)
    (hsep : ∀ z ∈ T, ∀ i j, a i ≠ a j → d z i ≠ d z j) :
    ContinuousOn (fun z => recombineClusters a (d z) (Y z)) T := by
  let b (z : Z) : V × Mat := (d z, Y z)
  let S : Set (V × Mat) := {p | ∀ i j, a i ≠ a j → p.1 i ≠ p.1 j}
  have hb : Continuous b := hd.prodMk hY
  have hm : MapsTo b T S := fun z hz => hsep z hz
  change ContinuousOn ((fun p : V × Mat => recombineClusters a p.1 p.2) ∘ b) T
  exact (continuousOn_recombineClusters a).comp (f := b) hb.continuousOn hm

end Matrices

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "I" => E →+* ℝ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => (I → Mat)
local notation "P" => pointMatrices D C
local notation "θ" => MonoidHom.id G₁

/-- Conjugators taking nearby diagonal points into a compact set lie in a fixed compact set
modulo the centralizer of the reference point, when its distinct clusters stay separated. -/
def HarrisShelstadClusterCompactnessStatement : Prop :=
  ∀ (γ₀ : G) (a : I → Fin n → ℂ), IsSemisimple D C γ₀ →
    (∀ τ, P (normalized σ γ₀).val τ = diagonal (a τ)) →
  ∀ (T : Set (I → Fin n → ℂ)), IsCompact T →
    (∀ d ∈ T, ∀ τ i j, a τ i ≠ a τ j → d τ i ≠ d τ j) →
  ∀ (B : Set G₁), IsCompact B →
    ∃ U : Set (LeftQuotient (twistedCentralizer θ (normalized σ γ₀))), IsCompact U ∧
      ∀ d ∈ T, ∀ y : G₁, (∀ τ, P y.val τ = diagonal (d τ)) →
        ∀ x : G₁, x⁻¹ * y * x ∈ B → leftQuotientMap _ x ∈ U

set_option maxHeartbeats 650000 in
theorem harrisShelstadClusterCompactness : HarrisShelstadClusterCompactnessStatement D C := by
  let _ : Module.Finite ℚ A := D.finite_rat
  let _ : T2Space G₁ := t2Space_normOne σ
  let _ : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let _ : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  intro γ₀ a hss ha T hT hsep B hB
  let δ₀ := normalized σ γ₀
  let j := twistedOrbitFunction θ δ₀ id
  have hj : IsClosedEmbedding j := isClosedEmbedding_twistedOrbitFunction_id θ continuous_id δ₀
    (by simpa only [twistedConj_apply, MonoidHom.id_apply] using isClosed_normalizedOrbit D C γ₀ hss)
  let q (p : (I → Fin n → ℂ) × G₁) : M := fun τ => recombineClusters (a τ) (p.1 τ) (P p.2.val τ)
  have hc : ContinuousOn q (T ×ˢ B) := by
    apply continuousOn_pi.mpr
    intro τ
    let d (p : (I → Fin n → ℂ) × G₁) := p.1 τ
    let Y (p : (I → Fin n → ℂ) × G₁) := P p.2.val τ
    have hd : Continuous d := (continuous_apply τ).comp continuous_fst
    have hm : Continuous (fun p : (I → Fin n → ℂ) × G₁ => P p.2.val) :=
      ((continuous_pointMatrices D C).comp continuous_subtype_val).comp continuous_snd
    have hY : Continuous Y := (continuous_apply τ).comp hm
    change ContinuousOn (fun p => recombineClusters (a τ) (d p) (Y p)) (T ×ˢ B)
    exact continuousOn_recombineClusters_comp (a τ) d Y hd hY (fun p hp => hsep p.1 hp.1 τ)
  obtain ⟨R, hR⟩ := (hT.prod hB).exists_bound_of_continuousOn hc
  let K := {z : G₁ | ‖P z.val‖ ≤ R}
  have hK : IsCompact K := by
    apply isCompact_of_isClosed_of_pointMatrices_norm_le D C
      (isClosed_le ((continuous_pointMatrices D C).comp continuous_subtype_val).norm continuous_const)
      R
    exact fun _ hz => hz
  refine ⟨j ⁻¹' K, hj.isCompact_preimage hK, ?_⟩
  intro d hd y hy x hx
  change ‖P ((x⁻¹ * δ₀ * x : G₁) : G)‖ ≤ R
  have he : P ((x⁻¹ * δ₀ * x : G₁) : G) = q (d, x⁻¹ * y * x) := by
    funext τ
    let U := pointMatrixUnitAt D C x.val τ
    have hconj (z : G₁) : P ((x⁻¹ * z * x : G₁) : G) τ =
        (U⁻¹ : Matˣ).val * P z.val τ * U.val := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, pointMatrices_mul_apply]
      rfl
    rw [hconj, ha τ]
    change _ = recombineClusters (a τ) (d τ) (P ((x⁻¹ * y * x : G₁) : G) τ)
    rw [hconj, hy τ]
    simpa only [inv_inv, recombineClusters_diagonal (a τ) (d τ) (hsep d hd τ)] using
      (recombineClusters_conj (a τ) (d τ) (diagonal (d τ)) U⁻¹).symm
  rw [he]
  exact hR _ ⟨hd, hx⟩

end Langlands.Shimura.KottwitzReal
