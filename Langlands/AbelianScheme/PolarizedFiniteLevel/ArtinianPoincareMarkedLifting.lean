import Langlands.AbelianScheme.ArtinianMarkedMorphismLifting
import Langlands.AbelianScheme.PolarizedFiniteLevel.ArtinianPoincareTensorStatement

/-! # Lifting a marked polarization from the filtered Poincaré tensor -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham Langlands.Algebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

variable {P : Prerequisites.{u}} {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  {I : Ideal R} [IsLocalRing (R ⧸ I)] (hI : I * I = ⊥)
  {dual : ArtinianPoincareDualFamily (R := R) P} (tensor : ArtinianPoincareTensorFamily P dual)
  (ht : tensor.Perfect I) (hHodge : tensor.HodgeCompatible I) (hSwap : tensor.PolarizationSwap I hI)
  (hMark : tensor.MarkingCompatible I hI)
  {A : AbelianScheme (Spec (CommRingCat.of R))} (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]
  (W : DualWitness (quotientBaseChange I A)) (lam : quotientBaseChange I A ⟶ W.dual P)
  (hp : W.IsPolarization P lam)

local notation "D" => dual A

/-- The inverse pairing induced by transporting the cross tensor through the polarization. -/
def ArtinianPoincareTensorFamily.polarizationPairing : H1 A.X.hom U ≃ₗ[R] Module.Dual R (H1 A.X.hom U) :=
  let L : (D).cohomology ≃ₗ[R] H1 A.X.hom U := deRhamPullbackIsoOfIsogeny (A := A) (B := (D).abelian) hI U (D).cover
    ((D).quotientPolarization_isIsogeny I W lam hp)
  inverseTensorPairing (tensor A U) (ht A U W lam hp) L

include hSwap in
/-- The induced pairing of the reduced polarization is skew. -/
theorem ArtinianPoincareTensorFamily.polarizationPairing_skew (x y : H1 A.X.hom U) :
    tensor.polarizationPairing hI ht U W lam hp x y = -tensor.polarizationPairing hI ht U W lam hp y x := by
  let L : (D).cohomology ≃ₗ[R] H1 A.X.hom U :=
    deRhamPullbackIsoOfIsogeny (A := A) (B := (D).abelian) hI U (D).cover
      ((D).quotientPolarization_isIsogeny I W lam hp)
  have h : TensorProduct.comm R (H1 A.X.hom U) (H1 A.X.hom U)
      (TensorProduct.map LinearMap.id L.toLinearMap (tensor A U)) =
      -(TensorProduct.map LinearMap.id L.toLinearMap (tensor A U)) := hSwap A U W lam hp
  exact inverseTensorPairing_skew (tensor A U) (ht A U W lam hp) L h x y

include hHodge hMark hSwap in
/-- Self-annihilation of the marked Hodge step gives a lift of the actual
reduced polarization when the Poincaré tensor satisfies the filtered and marking identities. -/
theorem exists_markedPolarizationLift_of_poincareTensor
    (A' : AbelianScheme (Spec (CommRingCat.of R))) (e : quotientBaseChange I A' ≅ quotientBaseChange I A)
    (U' : Scheme.AffineOpenCover.{u} A'.X.left) [Finite U'.I₀]
    (hF : let F := (hodgeF1 A'.X.hom U').comap (deRhamPullbackH1 (A := A') (B := A) hI U' U e.hom)
      ∀ y, y ∈ F ↔ ∀ x ∈ F, tensor.polarizationPairing hI ht U W lam hp x y = 0) :
    ∃ (W' : DualWitness A') (lam' : A' ⟶ W'.dual P),
      W'.pullbackMap P (quotientBaseMap I) (W'.pullback P (quotientBaseMap I)) lam' =
        DualWitness.transportMap P e (W'.pullback P (quotientBaseMap I)) W lam := by
  let D' := dual A'
  let W₁ : DualWitness (quotientBaseChange I A') := D'.witness.pullback P (quotientBaseMap I)
  let lam₁ := DualWitness.transportMap P e W₁ W lam
  have hp₁ : W₁.IsPolarization P lam₁ := DualWitness.isPolarization_iso_transport P e W₁ W lam hp
  let d := (D).quotientDualMarking D' I W e
  let a := (D).quotientPolarization I W lam
  let L : (D).cohomology ≃ₗ[R] H1 A.X.hom U := deRhamPullbackIsoOfIsogeny (A := A) (B := (D).abelian) hI U (D).cover
    ((D).quotientPolarization_isIsogeny I W lam hp)
  let E := deRhamPullbackIsoOfIsogeny (A := A') (B := A) hI U' U (isIsogeny_of_iso e)
  let G := deRhamPullbackIsoOfIsogeny (A := D'.abelian) (B := (D).abelian) hI D'.cover (D).cover (isIsogeny_of_iso d)
  let F := (hodgeF1 A'.X.hom U').comap E.toLinearMap
  have hMap : TensorProduct.map E.toLinearMap G.toLinearMap (tensor A U) = tensor A' U' :=
    hMark A A' U U' W e
  have hLift (z : (D).cohomology) (hz : G z ∈ hodgeF1 D'.abelian.X.hom D'.cover) :
      E (L z) ∈ hodgeF1 A'.X.hom U' := by
    change L z ∈ F
    apply (hF (L z)).mpr
    intro x hx
    have hc := (hHodge A' U' W₁ lam₁ hp₁ (inverseTensorDuality (tensor A' U') (ht A' U' W₁ lam₁ hp₁) (G z))).mp (by
      rw [tensorContraction_inverseTensorDuality]
      exact hz) (E x) hx
    have hn := inverseTensorDuality_natural (tensor A U) (ht A U W lam hp) E G (tensor A' U')
      (ht A' U' W₁ lam₁ hp₁) hMap x z
    rw [hn] at hc
    have hs := tensor.polarizationPairing_skew hI ht hSwap U W lam hp x (L z)
    have hl : tensor.polarizationPairing hI ht U W lam hp (L z) x = 0 := by
      change inverseTensorDuality (tensor A U) (ht A U W lam hp) (L.symm (L z)) x = 0
      rwa [LinearEquiv.symm_apply_apply]
    rw [hs, hl, neg_zero]
  obtain ⟨lam', hlam'⟩ := exists_lift_of_marked_deRhamPreservation hI U (D).cover U' D'.cover e d a hLift
  let W' := D'.witness.pullback P (quotientBaseMap I)
  refine ⟨D'.witness, lam', ?_⟩
  change (baseChange (quotientBaseMap I)).map lam' ≫ (D'.quotientIso I W').hom =
    e.hom ≫ lam ≫ W'.map P W e.hom
  rw [← (D).quotientDualMarking_comp D' I W e, ← Category.assoc ((baseChange (quotientBaseMap I)).map lam') d.hom,
    hlam']
  simp only [a, W', Category.assoc, Iso.inv_hom_id_assoc]

end Langlands.AbelianScheme.PolarizedFiniteLevel
