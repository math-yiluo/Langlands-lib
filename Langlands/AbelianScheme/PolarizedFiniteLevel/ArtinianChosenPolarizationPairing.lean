import Langlands.AbelianScheme.PolarizedFiniteLevel.ArtinianPoincareMarkedLifting

/-! # Specialization and adjunction for a chosen Poincaré pairing -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham Langlands.Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.AbelianScheme.PolarizedFiniteLevel.ArtinianPoincareTensorFamily

variable {P : Prerequisites.{u}} {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R]
  [Algebra ℚ R] {I : Ideal R} [IsLocalRing (R ⧸ I)] (hI : I * I = ⊥)
  {dual : ArtinianPoincareDualFamily (R := R) P} (t : ArtinianPoincareTensorFamily P dual)
  (ht : t.Perfect I) (ht₀ : t.QuotientPerfect I hI) (hHodge₀ : t.QuotientHodgeCompatible I hI)
  (hSwap : t.PolarizationSwap I hI) (hFun : t.DualEndomorphismCompatible I hI)
  {A : AbelianScheme (Spec (CommRingCat.of R))} (U : Scheme.AffineOpenCover.{u} A.X.left)
  [Finite U.I₀] (W : DualWitness (quotientBaseChange I A))
  (lam : quotientBaseChange I A ⟶ W.dual P) (hp : W.IsPolarization P lam)

local notation "T" => R ⧸ I
local notation "H" => H1 A.X.hom U
local notation "H₀" => H1 (scalarStructure A.X.hom T) (scalarAffineCover A.X.hom T U)
local notation "D" => dual A
set_option quotPrecheck false in
local notation "red" => scalarPullbackH1 A.X.hom T U
set_option quotPrecheck false in
local notation "a" => (D).quotientPolarization I W lam
set_option quotPrecheck false in
local notation "ha" => (D).quotientPolarization_isIsogeny I W lam hp
set_option quotPrecheck false in
local notation "L" => deRhamPullbackIsoOfIsogeny hI U (D).cover ha
set_option quotPrecheck false in
local notation "L₀" => specializedDeRhamIsoOfIsogeny hI U (D).cover ha
set_option quotPrecheck false in
local notation "pairing" => t.polarizationPairing hI ht U W lam hp

/-- Inverse contraction with the specialized tensor and reduced polarization. -/
def quotientPolarizationPairing : H₀ ≃ₗ[T] Module.Dual T H₀ :=
  inverseTensorPairing (onQuotient I hI t A U) (ht₀ A U W lam hp) L₀

set_option quotPrecheck false in
local notation "B₀" => quotientPolarizationPairing hI t ht₀ U W lam hp

/-- The chosen pairing specializes to the chosen pairing on the quotient. -/
theorem quotientPolarizationPairing_apply (x y : H) :
    B₀ (red x) (red y) = Ideal.Quotient.mk I (pairing x y) := by
  let E := deRhamH1QuotientEquiv hI A U
  let G := deRhamH1QuotientEquiv hI (D).abelian (D).cover
  have hL (z : (D).cohomology) : L₀ (G ((1 : T) ⊗ₜ[R] z)) = E ((1 : T) ⊗ₜ[R] L z) := by
    change L₀ (deRhamH1QuotientEquiv hI (D).abelian (D).cover ((1 : T) ⊗ₜ[R] z)) =
      deRhamH1QuotientEquiv hI A U ((1 : T) ⊗ₜ[R] L z)
    rw [deRhamH1QuotientEquiv_one_tmul, deRhamH1QuotientEquiv_one_tmul]
    exact scalarPullbackH1_deRhamPullbackIsoOfIsogeny hI U (D).cover ha z
  rw [← deRhamH1QuotientEquiv_one_tmul hI A U x, ← deRhamH1QuotientEquiv_one_tmul hI A U y]
  exact inverseTensorPairing_baseChange E G (t A U) (ht A U W lam hp) L
    (ht₀ A U W lam hp) L₀ hL x y

include ht hSwap in
/-- The quotient pairing is skew by surjectivity of specialization. -/
theorem quotientPolarizationPairing_skew (x y : H₀) : B₀ x y = -B₀ y x := by
  obtain ⟨x, rfl⟩ := scalarPullbackH1_surjective_of_squareZero hI A U x
  obtain ⟨y, rfl⟩ := scalarPullbackH1_surjective_of_squareZero hI A U y
  rw [quotientPolarizationPairing_apply hI t ht ht₀, quotientPolarizationPairing_apply hI t ht ht₀,
    t.polarizationPairing_skew hI ht hSwap, map_neg]

include ht hSwap hHodge₀ in
/-- The reduced Hodge step equals its annihilator under the quotient pairing. -/
theorem quotientPolarizationPairing_hodge (y : H₀) :
    let F₀ := hodgeF1 (scalarStructure A.X.hom T) (scalarAffineCover A.X.hom T U)
    y ∈ F₀ ↔ ∀ x ∈ F₀, B₀ x y = 0 := by
  let F₀ := hodgeF1 (scalarStructure A.X.hom T) (scalarAffineCover A.X.hom T U)
  let D₀ := hodgeF1 (scalarStructure (D).abelian.X.hom T)
    (scalarAffineCover (D).abelian.X.hom T (D).cover)
  have hIso : L₀ ((L₀).symm y) ∈ F₀ ↔ (L₀).symm y ∈ D₀ :=
    specializedDeRhamIsoOfIsogeny_mem_hodge_iff hI U (D).cover ha ((L₀).symm y)
  rw [LinearEquiv.apply_symm_apply] at hIso
  have hAnn : tensorContraction (onQuotient I hI t A U) (B₀ y) ∈ D₀ ↔
      ∀ x ∈ F₀, B₀ y x = 0 := hHodge₀ A U W lam hp (B₀ y)
  have hC : tensorContraction (onQuotient I hI t A U) (B₀ y) = (L₀).symm y :=
    tensorContraction_inverseTensorPairing _ _ _ _
  rw [hC] at hAnn
  change y ∈ F₀ ↔ _
  rw [hIso.trans hAnn]
  constructor
  · intro hy x hx
    rw [quotientPolarizationPairing_skew hI t ht ht₀ hSwap, hy x hx, neg_zero]
  · intro hy x hx
    rw [quotientPolarizationPairing_skew hI t ht ht₀ hSwap U W lam hp y x, hy x hx, neg_zero]

include hFun in
/-- The actual reduced Rosati equation gives adjunction on the chosen pairing. -/
theorem polarizationPairing_adjoint
    (g k : Hom0 (quotientBaseChange I A) (quotientBaseChange I A))
    (he : comp0 _ _ _ g (homToHom0 lam) =
      comp0 _ _ _ (homToHom0 lam) (W.dualEndomorphismHom0 P k))
    (x y : H) :
    pairing (deRhamRationalPullback (A := A) (B := A) hI U U g x) y =
      pairing x (deRhamRationalPullback (A := A) (B := A) hI U U k y) := by
  let gp := deRhamRationalPullback (A := A) (B := A) hI U U g
  let kp := deRhamRationalPullback (A := A) (B := A) hI U U k
  let kd := deRhamRationalPullback (A := (D).abelian) (B := (D).abelian) hI (D).cover (D).cover
    ((D).quotientDualEndomorphism I W k)
  have hTensor : TensorProduct.map kp LinearMap.id (t A U) =
      TensorProduct.map LinearMap.id kd (t A U) := hFun A U W k
  have hEq : gp.comp (L).toLinearMap = (L).toLinearMap.comp kd := by
    have hComp := congrArg (deRhamRationalPullback (A := A) (B := (D).abelian) hI U (D).cover)
      ((D).quotientPolarization_dual_relation I W lam g k he)
    rw [deRhamRationalPullback_comp (A := A) (B := A) (C := (D).abelian) hI U U (D).cover,
      deRhamRationalPullback_comp (A := A) (B := (D).abelian) (C := (D).abelian) hI U (D).cover (D).cover]
      at hComp
    simp only [deRhamRationalPullback_ofHom] at hComp
    exact hComp
  exact inverseTensorPairing_adjoint (t A U) (ht A U W lam hp) L gp kp kd hTensor hEq x y

end Langlands.AbelianScheme.PolarizedFiniteLevel.ArtinianPoincareTensorFamily
