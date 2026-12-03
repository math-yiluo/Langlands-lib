import Langlands.AbelianScheme.PolarizedFiniteLevel.ArtinianPoincareMarkedLifting
import Langlands.AbelianScheme.RationalHodgeMorphismLifting

/-! # The annihilator of a marked Hodge step -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham Langlands.Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

variable {P : Prerequisites.{u}} {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  {I : Ideal R} [IsLocalRing (R ⧸ I)] (hI : I * I = ⊥)
  {dual : ArtinianPoincareDualFamily (R := R) P} (tensor : ArtinianPoincareTensorFamily P dual)
  (ht : tensor.Perfect I) (hHodge : tensor.HodgeCompatible I) (hSwap : tensor.PolarizationSwap I hI)
  (hMark : tensor.MarkingCompatible I hI)
  {A A' : AbelianScheme (Spec (CommRingCat.of R))}
  (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} A'.X.left)
  [Finite U.I₀] [Finite V.I₀]
  (W : DualWitness (quotientBaseChange I A)) (lam : quotientBaseChange I A ⟶ W.dual P)
  (hp : W.IsPolarization P lam) (e : quotientBaseChange I A' ≅ quotientBaseChange I A)

local notation "D" => dual A
local notation "D'" => dual A'
set_option quotPrecheck false in
local notation "a" => (dual A).quotientPolarization I W lam
set_option quotPrecheck false in
local notation "d" => (dual A).quotientDualMarking (dual A') I W e
local notation "q" => quotientBaseMap I

private abbrev polPullback : (D).cohomology ≃ₗ[R] H1 A.X.hom U :=
  deRhamPullbackIsoOfIsogeny hI U (D).cover ((D).quotientPolarization_isIsogeny I W lam hp)

private abbrev primalMarkPullback : H1 A.X.hom U ≃ₗ[R] H1 A'.X.hom V :=
  deRhamPullbackIsoOfIsogeny hI V U (isIsogeny_of_iso e)

private abbrev dualMarkPullback : (D).cohomology ≃ₗ[R] (D').cohomology :=
  deRhamPullbackIsoOfIsogeny hI (D').cover (D).cover (isIsogeny_of_iso d)

/-- The dual Hodge step transported through the dual marking and the reduced
polarization into the degree-one cohomology of the reference scheme. -/
def markedDualHodgeF1 : Submodule R (H1 A.X.hom U) :=
  (hodgeF1 (D').abelian.X.hom (D').cover).comap
    ((dualMarkPullback (dual := dual) hI W e).toLinearMap.comp (polPullback (dual := dual) hI U W lam hp).symm.toLinearMap)

set_option quotPrecheck false in
local notation "F" => (hodgeF1 A'.X.hom V).comap (deRhamPullbackH1 hI V U e.hom)
local notation "B" => tensor.polarizationPairing hI ht U W lam hp

include hHodge hSwap hMark in
/-- The Hodge compatibility of the Poincaré tensor identifies the transported
dual step with the annihilator of the transported primal step. -/
theorem mem_markedDualHodgeF1_iff (y : H1 A.X.hom U) :
    y ∈ markedDualHodgeF1 (dual := dual) hI U W lam hp e ↔ ∀ x ∈ F, B x y = 0 := by
  let E := primalMarkPullback hI U V e
  let G := dualMarkPullback (dual := dual) hI W e
  let L := polPullback (dual := dual) hI U W lam hp
  let W' := (D').witness.pullback P q
  let lam' := DualWitness.transportMap P e W' W lam
  have hp' : W'.IsPolarization P lam' := DualWitness.isPolarization_iso_transport P e W' W lam hp
  let φ := inverseTensorDuality (tensor A' V) (ht A' V W' lam' hp') (G (L.symm y))
  have hMap : TensorProduct.map E.toLinearMap G.toLinearMap (tensor A U) = tensor A' V :=
    hMark A A' U V W e
  have hAnn : G (L.symm y) ∈ hodgeF1 (D').abelian.X.hom (D').cover ↔
      ∀ z ∈ hodgeF1 A'.X.hom V, φ z = 0 := by
    have h := hHodge A' V W' lam' hp' φ
    rw [show tensorContraction (tensor A' V) φ = G (L.symm y) from
      tensorContraction_inverseTensorDuality _ _ _] at h
    exact h
  have hφ (x : H1 A.X.hom U) : φ (E x) = B y x :=
    inverseTensorDuality_natural (tensor A U) (ht A U W lam hp) E G (tensor A' V)
      (ht A' V W' lam' hp') hMap x (L.symm y)
  have hSkew (x : H1 A.X.hom U) : B x y = -B y x :=
    tensor.polarizationPairing_skew hI ht hSwap U W lam hp x y
  change G (L.symm y) ∈ hodgeF1 (D').abelian.X.hom (D').cover ↔ _
  rw [hAnn]
  constructor
  · intro h x hx
    rw [hSkew x, ← hφ x, h (E x) hx, neg_zero]
  · intro h z hz
    obtain ⟨x, rfl⟩ := E.surjective z
    change x ∈ F at hz
    rw [hφ x, tensor.polarizationPairing_skew hI ht hSwap U W lam hp y x,
      h x hz, neg_zero]

include hHodge hSwap hMark in
/-- If the transported polarization on the reduction lifts as a rational
isomorphism to the dual of the marked scheme, its transported Hodge step is
self-annihilating. -/
theorem markedHodgeF1_selfOrthogonal_of_rationalPolarizationLift
    (f : Rationalization.of A' ≅ Rationalization.of (D').abelian)
    (hf : comp0 _ _ _ (rationalBaseChangeHom q f.hom) (homToHom0 (d).hom) =
      comp0 _ _ _ (homToHom0 e.hom) (homToHom0 a)) :
    ∀ y, y ∈ F ↔ ∀ x ∈ F, B x y = 0 := by
  let E := primalMarkPullback hI U V e
  let G := dualMarkPullback (dual := dual) hI W e
  let L := polPullback (dual := dual) hI U W lam hp
  let f₀ := rationalBaseChangeIso q f
  let T := deRhamRationalPullback hI V (D').cover f₀.hom
  have hEq : E.toLinearMap.comp L.toLinearMap = T.comp G.toLinearMap := by
    have h := congrArg (deRhamRationalPullback hI V (D).cover) hf
    rw [deRhamRationalPullback_comp hI V (D').cover (D).cover,
      deRhamRationalPullback_comp hI V U (D).cover,
      deRhamRationalPullback_ofHom, deRhamRationalPullback_ofHom, deRhamRationalPullback_ofHom] at h
    exact h.symm
  have hFil (z : (D').cohomology) : T z ∈ hodgeF1 A'.X.hom V ↔ z ∈ hodgeF1 (D').abelian.X.hom (D').cover := by
    have h := markedHodgeF1_baseChangeIso hI V (D').cover f
    exact SetLike.ext_iff.mp h z
  intro y
  rw [← mem_markedDualHodgeF1_iff hI tensor ht hHodge hSwap hMark U V W lam hp e]
  change E y ∈ hodgeF1 A'.X.hom V ↔ G (L.symm y) ∈ hodgeF1 (D').abelian.X.hom (D').cover
  have he := LinearMap.congr_fun hEq (L.symm y)
  change E (L (L.symm y)) = T (G (L.symm y)) at he
  rw [LinearEquiv.apply_symm_apply] at he
  rw [he, hFil]

end Langlands.AbelianScheme.PolarizedFiniteLevel
