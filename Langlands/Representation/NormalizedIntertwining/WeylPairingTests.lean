import Langlands.Representation.NormalizedIntertwining.WeylPairingCovariance
import Langlands.Representation.NormalizedIntertwining.InversionWeakIntegral

/-! # Smooth scalar tests for the two intertwining integrals -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear MeasureTheory

universe uF uV

private theorem mem_smoothVectors_dual_of_fixed {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (J : OpenSubgroup G) (ℓ : V →ₗ[ℂ] ℂ)
    (hℓ : ∀ m ∈ J, ∀ v, ℓ (ρ m v) = ℓ v) : ℓ ∈ smoothVectors ρ.dual := by
  refine ⟨J, ?_⟩
  change ∀ j : J, ρ.dual (j : G) ℓ = ℓ
  intro j
  exact LinearMap.ext fun v => hℓ (j : G)⁻¹ (J.inv_mem j.property) v

variable {p n : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {T : F.TopologicalData} {B : BlockShape n}
  {π : Blocks.{uF, uV} T B} {s : Fin B.length → ℂ}
  {σ : Equiv.Perm (Fin B.length)}

local notation "V'" => BlockTensor T (permutedShape B σ) (permutedBlocks σ π)

variable (h : ∀ i, letI := T.topology; InvariantPositiveForm (π i).representation)
  (H : BlockTensor T (permutedShape B σ) (permutedBlocks σ π) →ₗ⋆[ℂ]
    BlockTensor T (permutedShape B σ) (permutedBlocks σ π) →ₗ[ℂ] ℂ)
  (hH : ∀ v w : ∀ i, (permutedBlocks σ π i : Type uV),
    H (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
      ∏ i, (h (σ⁻¹ i)).inner (v i) (w i))

include hH

set_option maxHeartbeats 600000 in
/-- Pairing against a fixed vector in the first slot gives a smooth linear functional
on the original embedded Levi representation, after reindexing the argument. -/
def forwardPairingTest (v : V') :
    letI := T.topology
    letI := isTopologicalRing T
    let ρ : Representation ℂ (B.leviSubgroup F.Carrier) (BlockTensor T B π) :=
      (embeddedInducing T B π s).representation
    SmoothDual ρ := by
  let := T.topology
  let := isTopologicalRing T
  intro ρ
  let A := permutedShape B σ
  let R : BlockTensor T B π ≃ₗ[ℂ] V' :=
    PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ
  let τ' : Representation ℂ (A.Levi F.Carrier) V' :=
    (leviTensor T A (permutedBlocks σ π) (permutedParameter σ s)).representation
  let ρ' : Representation ℂ (A.Levi F.Carrier) V' :=
    (leviTensor T A (permutedBlocks σ π) (permutedParameter σ fun i => -star (s i))).representation
  let e : B.leviSubgroup F.Carrier →* A.Levi F.Carrier :=
    (FiniteTensor.reindexGroup (fun i => GeneralLinear (B.size i) F.Carrier) σ.symm).toMonoidHom.comp
      (B.leviEquiv F.Carrier).symm.toMonoidHom
  have he : Continuous e :=
    (continuous_pi fun i => continuous_apply (σ⁻¹ i)).comp
      (B.leviEquivContinuous F.Carrier).symm.continuous
  have hρ' : IsSmooth ρ' := (leviTensor T A (permutedBlocks σ π)
    (permutedParameter σ fun i => -star (s i))).isSmooth
  refine ⟨(H v).comp R.toLinearMap, ?_⟩
  obtain ⟨J, hJ⟩ := hρ' v
  change ∀ j : J, ρ' (j : A.Levi F.Carrier) v = v at hJ
  apply mem_smoothVectors_dual_of_fixed ρ (J.comap e he)
  intro m hm z
  have hv := hJ ⟨e m, hm⟩
  have hz := leviTensor_reindex (s := s) σ ((B.leviEquiv F.Carrier).symm m) z
  change R (ρ m z) = τ' (e m) (R z) at hz
  have hp := leviTensor_pairing_neg_star (s := permutedParameter σ s)
    (fun i => h (σ⁻¹ i)) H hH (e m) v (R z)
  change H (ρ' (e m) v) (τ' (e m) (R z)) = H v (R z) at hp
  rw [hv, ← hz] at hp
  exact hp

set_option maxHeartbeats 600000 in
/-- Conjugating the pairing in the first slot gives a smooth linear functional on
the embedded Levi representation at the permuted opposite parameter. -/
def reversePairingTest (z : V') :
    letI := T.topology
    letI := isTopologicalRing T
    let ρ : Representation ℂ ((permutedShape B σ).leviSubgroup F.Carrier) V' :=
      (embeddedInducing T (permutedShape B σ) (permutedBlocks σ π)
        (permutedParameter σ fun i => -star (s i))).representation
    SmoothDual ρ := by
  let := T.topology
  let := isTopologicalRing T
  intro ρ
  let A := permutedShape B σ
  let e := (A.leviEquivContinuous F.Carrier).symm
  let τ' : Representation ℂ (A.Levi F.Carrier) V' :=
    (leviTensor T A (permutedBlocks σ π) (permutedParameter σ s)).representation
  let ρ' : Representation ℂ (A.Levi F.Carrier) V' :=
    (leviTensor T A (permutedBlocks σ π) (permutedParameter σ fun i => -star (s i))).representation
  let ℓ : V' →ₗ[ℂ] ℂ := {
    toFun v := star (H v z)
    map_add' v w := by simp only [map_add, LinearMap.add_apply, star_add]
    map_smul' c v := by
      simp only [map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul,
        star_mul, starRingEnd_apply, star_star, mul_comm] }
  have hτ' : IsSmooth τ' :=
    (leviTensor T A (permutedBlocks σ π) (permutedParameter σ s)).isSmooth
  refine ⟨ℓ, ?_⟩
  obtain ⟨J, hJ⟩ := hτ' z
  change ∀ j : J, τ' (j : A.Levi F.Carrier) z = z at hJ
  apply mem_smoothVectors_dual_of_fixed ρ (J.comap e.toMonoidHom e.continuous)
  intro m hm v
  have hz := hJ ⟨e m, hm⟩
  have hp := leviTensor_pairing_neg_star (s := permutedParameter σ s)
    (fun i => h (σ⁻¹ i)) H hH (e m) v z
  change H (ρ' (e m) v) (τ' (e m) z) = H v z at hp
  rw [hz] at hp
  exact congrArg star hp

variable [MeasurableSpace F.Carrier] {μ : Measure F.Carrier}
  (f : induced T B π s)
  (g : induced T (permutedShape B σ) (permutedBlocks σ π)
    (permutedParameter σ fun i => -star (s i)))

set_option maxHeartbeats 600000 in
/-- The forward scalar integral exists and evaluates to the pairing with the
forward intertwiner at the Weyl-translated point. -/
theorem integral_weylPairing_forward (hF : letI := T.topology; BorelSpace F.Carrier)
    {L : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hL : IsIntertwiningIntegral μ σ π s L) (k : GeneralLinear n F.Carrier) :
    Integrable (fun x => weylPairing σ H f g (forwardRadicalPoint B σ x * k))
        (Measure.pi fun _ : InversionCoordinates B σ => μ) ∧
      (∫ x, weylPairing σ H f g (forwardRadicalPoint B σ x * k)
        ∂(Measure.pi fun _ : InversionCoordinates B σ => μ)) =
      H (inducedEval g (weylRepresentative B σ * k))
        (inducedEval (L f) (weylRepresentative B σ * k)) := by
  let := T.topology
  let := isTopologicalRing T
  let w := weylRepresentative (F := F) B σ
  let R : BlockTensor T B π ≃ₗ[ℂ] V' :=
    PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ
  let v : V' := inducedEval g (w * k)
  let ℓ := forwardPairingTest (s := s) h H hH v
  have hI := hasIntegral_inversionCoordinates hF hL f k ℓ
  let ν := Measure.pi fun _ : InversionCoordinates B σ => μ
  let φ := fun x => H v (R (inversionCoordinateIntegrand σ f k x))
  change Integrable φ ν ∧
    (∫ x, φ x ∂ν) = H v (R (R.symm (inducedEval (L f) (w * k)))) at hI
  rw [R.apply_symm_apply] at hI
  have he : (fun x => weylPairing σ H f g (forwardRadicalPoint B σ x * k)) = φ := by
    funext x
    have hw : w * (forwardRadicalPoint B σ x * k) = inversionRadical B σ x * (w * k) := by
      change w * ((w⁻¹ * inversionRadical B σ x * w) * k) = _
      group
    change H (inducedEval g (w * (forwardRadicalPoint B σ x * k))) _ = H v _
    rw [hw, inducedEval_unipotent_mul g (inversionRadical_mem σ x)]
    rfl
  rw [he]
  exact hI

set_option maxHeartbeats 600000 in
/-- The reverse scalar integral is the pairing with the reverse intertwiner
evaluated at the translate by the product of the Weyl representatives. -/
theorem integral_weylPairing_reverse (hF : letI := T.topology; BorelSpace F.Carrier)
    {L : InducedMap T (permutedShape B σ) (permutedBlocks σ π)
      (permutedParameter σ fun i => -star (s i))
      (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π))
      (permutedParameter (B := permutedShape B σ) σ⁻¹
        (permutedParameter σ fun i => -star (s i)))}
    (hL : IsIntertwiningIntegral (B := permutedShape B σ) μ σ⁻¹ (permutedBlocks σ π)
      (permutedParameter σ fun i => -star (s i)) L) (k : GeneralLinear n F.Carrier) :
    (∫ y, weylPairing σ H f g (reverseRadicalPoint B σ y * k)
      ∂(Measure.pi fun _ : InversionCoordinates (permutedShape B σ) σ⁻¹ => μ)) =
      H ((PiTensorProduct.reindex ℂ (fun i => (permutedBlocks σ π i : Type uV))
          (σ⁻¹ : Equiv.Perm (Fin (permutedShape B σ).length))).symm
          (inducedEval (L g) (reverseWeylProduct B σ * k)))
        (PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ (inducedEval f k)) := by
  let := T.topology
  let := isTopologicalRing T
  let A := permutedShape B σ
  let w := weylRepresentative (F := F) B σ
  let w' := weylRepresentative (F := F) A σ⁻¹
  let R' := PiTensorProduct.reindex ℂ (fun i => (permutedBlocks σ π i : Type uV))
    (σ⁻¹ : Equiv.Perm (Fin A.length))
  let z : V' := PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ (inducedEval f k)
  let ℓ := reversePairingTest (s := s) h H hH z
  have hI := hasIntegral_inversionCoordinates hF hL g (w * k) ℓ
  let ν := Measure.pi fun _ : InversionCoordinates A σ⁻¹ => μ
  let φ := fun y => H (inversionCoordinateIntegrand (B := A) σ⁻¹ g (w * k) y) z
  let a := H (R'.symm (inducedEval (L g) (w' * (w * k)))) z
  have hi : (∫ y, star (φ y) ∂ν) = star a := hI.2
  have hc : (∫ y, star (φ y) ∂ν) = star (∫ y, φ y ∂ν) :=
    integral_conj (μ := ν) (f := φ)
  have he : (fun y => weylPairing σ H f g (reverseRadicalPoint B σ y * k)) = φ := by
    funext y
    have hw : w * (reverseRadicalPoint B σ y * k) =
        forwardRadicalPoint A σ⁻¹ y * (w * k) := by
      change w * (((w' * w)⁻¹ * inversionRadical A σ⁻¹ y * ((w' * w)⁻¹)⁻¹) * k) =
        (w'⁻¹ * inversionRadical A σ⁻¹ y * (w'⁻¹)⁻¹) * (w * k)
      group
    unfold weylPairing
    rw [hw, inducedEval_unipotent_mul f (reverseRadicalPoint_mem_source B σ y)]
    rfl
  calc
    _ = ∫ y, φ y ∂ν := congrArg (fun ψ => ∫ y, ψ y ∂ν) he
    _ = a := star_injective (hc.symm.trans hi)
    _ = _ := congrArg (fun x => H (R'.symm (inducedEval (L g) x)) z) (mul_assoc w' w k).symm

end Langlands.NormalizedIntertwining
