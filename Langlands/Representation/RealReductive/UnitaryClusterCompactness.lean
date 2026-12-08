import Langlands.Shimura.PEL.HarrisShelstadClusterCompactness
import Langlands.Representation.RealReductive.UnitaryRegularOrbital
import Langlands.Shimura.Unitary.ClosedUnitaryOrbit
import Langlands.Shimura.Unitary.SignatureSpectralCluster
import Langlands.TraceFormula.TwistedOrbitClosedEmbedding

/-!
# Compactness modulo a diagonal unitary centralizer

When the eigenvalue clusters of a reference torus point remain separated,
the conjugate of the reference point can be recovered continuously from the
conjugate of the nearby point. This gives a common compact set of conjugators
modulo the reference centralizer.
-/

open Matrix Polynomial Topology Langlands.Shimura Langlands.TraceFormula
open Langlands.QuotientIntegration

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p

private theorem exists_separable_aeval_of_diagonal_family (a : ι → Fin n → ℂ) :
    ∃ P : ℂ[X], P.Separable ∧ aeval (fun i => diagonal (a i) : A) P = 0 := by
  let S := Finset.univ.image fun j : ι × Fin n => a j.1 j.2
  let P : ℂ[X] := ∏ z ∈ S, (X - Polynomial.C z)
  refine ⟨P, separable_prod_X_sub_C_iff'.mpr (fun _ _ _ _ h => h), ?_⟩
  funext i
  rw [aeval_pi_apply₂]
  change aeval (diagonalAlgHom ℂ (a i)) P = 0
  rw [aeval_algHom_apply, aeval_pi]
  have h (k : Fin n) : aeval (a i k) P = 0 := by
    rw [show P = ∏ z ∈ S, (X - Polynomial.C z) from rfl, map_prod]
    apply Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ (i, k)))
    simp
  change diagonal (fun k => aeval (a i k) P) = 0
  simp only [h, diagonal_zero]

open scoped Matrix.Norms.Operator in
/-- The orbit map of any diagonal unitary point is a closed embedding of
the quotient by its centralizer. -/
theorem isClosedEmbedding_unitary_diagonal_orbit {z : G} {a : ι → Fin n → ℂ}
    (ha : ∀ i, unitaryMatrices ι n p z i = diagonal (a i)) :
    IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id G) z id) := by
  let : LocallyCompactSpace A := inferInstanceAs (LocallyCompactSpace (ι → Fin n → Fin n → ℂ))
  let : SecondCountableTopology A :=
    inferInstanceAs (SecondCountableTopology (ι → Fin n → Fin n → ℂ))
  let hG := isClosedEmbedding_unitaryMatrices (ι := ι) (n := n) (p := p)
  let : LocallyCompactSpace G := hG.locallyCompactSpace
  let : SecondCountableTopology G := hG.isEmbedding.secondCountableTopology
  apply isClosedEmbedding_twistedOrbitFunction_id (MonoidHom.id G) continuous_id
  let σ := productUnitaryInvolution ι n p
  let intoLevel (g : G) : σ.SimilitudeLevel 1 := ⟨g.val, by
    apply Units.ext
    exact (σ.mem_unitary_iff g.val).mp g.property⟩
  have hInto : Continuous intoLevel := continuous_subtype_val.subtype_mk _
  obtain ⟨P, hP, hzero⟩ := exists_separable_aeval_of_diagonal_family a
  have hz : aeval (intoLevel z).val.val P = 0 := by
    change aeval (unitaryMatrices ι n p z) P = 0
    rw [funext ha, hzero]
  have hClosed := (σ.isClosed_unitaryOrbit_of_separable_complex 1 (intoLevel z) hP hz).preimage
    hInto
  convert hClosed using 1
  ext y
  change (∃ g : G, g⁻¹ * z * g = y) ↔ ∃ k : G, k.val * z.val = y.val * k.val
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    change g.val⁻¹ * z.val = (g.val⁻¹ * z.val * g.val) * g.val⁻¹
    group
  · rintro ⟨k, hk⟩
    refine ⟨k⁻¹, Subtype.ext ?_⟩
    change (k.val⁻¹)⁻¹ * z.val * k.val⁻¹ = y.val
    rw [inv_inv]
    exact mul_inv_eq_iff_eq_mul.mpr hk

open private recombineClusters recombineClusters_diagonal recombineClusters_conj
  continuousOn_recombineClusters from Langlands.Shimura.PEL.HarrisShelstadClusterCompactness

/-- Reconstruct the reference diagonal spectrum by applying its eigenvalues
to the spectral cluster projectors for the current spectrum. -/
def recombineSpectralClusters (a d : Fin n → ℂ) (Y : Mat) : Mat :=
  recombineClusters a d Y

private theorem recombineSpectralClusters_diagonal (a d : Fin n → ℂ)
    (h : ∀ k l, a k ≠ a l → d k ≠ d l) :
    recombineSpectralClusters a d (diagonal d) = diagonal a :=
  recombineClusters_diagonal a d h

private theorem recombineSpectralClusters_conj (a d : Fin n → ℂ) (Y : Mat) (u : Matˣ) :
    recombineSpectralClusters a d (u.val * Y * (u⁻¹ : Matˣ).val) =
      u.val * recombineSpectralClusters a d Y * (u⁻¹ : Matˣ).val :=
  recombineClusters_conj a d Y u

private theorem continuousOn_recombineSpectralClusters (a : Fin n → ℂ) :
    ContinuousOn (fun z : (Fin n → ℂ) × Mat => recombineSpectralClusters a z.1 z.2)
      {z | ∀ k l, a k ≠ a l → z.1 k ≠ z.1 l} :=
  continuousOn_recombineClusters a

/-- A compact family of diagonal spectra separated across the reference clusters
has uniformly compact inverse images of compact sets of conjugates, modulo the
reference centralizer. -/
theorem exists_compact_unitary_cluster_conjugators
    {z : G} {a : ι → Fin n → ℂ} (ha : ∀ i, unitaryMatrices ι n p z i = diagonal (a i))
    {T : Set (ι → Fin n → ℂ)} (hT : IsCompact T)
    (hsep : ∀ d ∈ T, ∀ i k l, a i k ≠ a i l → d i k ≠ d i l)
    {L : Set G} (hL : IsCompact L) :
    ∃ K : Set (LeftQuotient (pointCentralizer ι n p z)), IsCompact K ∧
      ∀ d ∈ T, ∀ γ : G, (∀ i, unitaryMatrices ι n p γ i = diagonal (d i)) →
        ∀ g : G, g⁻¹ * γ * g ∈ L → leftQuotientMap _ g ∈ K := by
  let Q : Set ((ι → Fin n → ℂ) × G) := T ×ˢ L
  let R (x : (ι → Fin n → ℂ) × G) : A :=
    fun i => recombineSpectralClusters (a i) (x.1 i) (unitaryMatrices ι n p x.2 i)
  have hmat : IsClosedEmbedding (unitaryMatrices ι n p) := isClosedEmbedding_unitaryMatrices
  have hR : ContinuousOn R Q := by
    apply continuousOn_pi.mpr
    intro i
    let b (x : (ι → Fin n → ℂ) × G) := (x.1 i, unitaryMatrices ι n p x.2 i)
    have hd : Continuous (fun x : (ι → Fin n → ℂ) × G => x.1 i) :=
      (continuous_apply i).comp continuous_fst
    have hY : Continuous (fun x : (ι → Fin n → ℂ) × G => unitaryMatrices ι n p x.2 i) := by
      have hproj : Continuous (fun a : A => a i) := continuous_apply i
      have hentry : Continuous (fun g : G => unitaryMatrices ι n p g i) :=
        hproj.comp hmat.continuous
      exact hentry.comp continuous_snd
    have hb : Continuous b := hd.prodMk hY
    let S : Set ((Fin n → ℂ) × Mat) :=
      {z | ∀ k l, a i k ≠ a i l → z.1 k ≠ z.1 l}
    have hm : Set.MapsTo b Q S :=
      fun x hx => hsep x.1 hx.1 i
    change ContinuousOn ((fun z : (Fin n → ℂ) × Mat =>
      recombineSpectralClusters (a i) z.1 z.2) ∘ b) Q
    exact (continuousOn_recombineSpectralClusters (a i)).comp (f := b) hb.continuousOn hm
  let j := twistedOrbitFunction (MonoidHom.id G) z id
  let K := (unitaryMatrices ι n p ∘ j) ⁻¹' (R '' Q)
  have hj : IsClosedEmbedding j := isClosedEmbedding_unitary_diagonal_orbit ha
  refine ⟨K, (hmat.comp hj).isCompact_preimage ((hT.prod hL).image_of_continuousOn hR), ?_⟩
  intro d hd γ hγ g hg
  refine ⟨(d, g⁻¹ * γ * g), ⟨hd, hg⟩, ?_⟩
  change R (d, g⁻¹ * γ * g) = unitaryMatrices ι n p (g⁻¹ * z * g)
  funext i
  let u : Matˣ := Units.map (Pi.evalRingHom (fun _ : ι => Mat) i).toMonoidHom g.val
  have hconj (x : G) : unitaryMatrices ι n p (g⁻¹ * x * g) i =
      (u⁻¹ : Matˣ).val * unitaryMatrices ι n p x i * u.val := rfl
  simp only [R, hconj, ha, hγ]
  simpa only [inv_inv, recombineSpectralClusters_diagonal (a i) (d i) (hsep d hd i)] using
    recombineSpectralClusters_conj (a i) (d i) (diagonal (d i)) u⁻¹

end

end Langlands.RealReductive
