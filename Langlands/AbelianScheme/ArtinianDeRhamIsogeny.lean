import Langlands.AbelianScheme.ArtinianDeRhamReductionNaturality
import Langlands.AbelianScheme.ArtinianDeRhamSpecialization
import Langlands.AbelianScheme.LocalIsogenyRationalInverse

/-! # Corrected pullback by a reduced isogeny -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  {I : Ideal R} [IsLocalRing (R ⧸ I)] (hI : I * I = ⊥)
  {A B : AbelianScheme (Spec (CommRingCat.of R))}
  (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  [Finite U.I₀] [Finite V.I₀]
  {a : quotientBaseChange I A ⟶ quotientBaseChange I B} (ha : IsIsogeny a)

/-- A reduced isogeny gives an isomorphism of the degree-one de Rham modules
of the two thicker abelian schemes. -/
def deRhamPullbackIsoOfIsogeny : H1 B.X.hom V ≃ₗ[R] H1 A.X.hom U :=
  LinearEquiv.ofLinearMap (deRhamPullbackH1 (A := A) (B := B) hI U V a)
    (deRhamRationalPullback (A := B) (B := A) hI V U (localIsogenyInverse ha))
    (by rw [← deRhamRationalPullback_ofHom, ← deRhamRationalPullback_comp,
      comp0_localIsogenyInverse, deRhamRationalPullback_id])
    (by rw [← deRhamRationalPullback_ofHom, ← deRhamRationalPullback_comp,
      localIsogenyInverse_comp0, deRhamRationalPullback_id])

@[simp]
theorem deRhamPullbackIsoOfIsogeny_toLinearMap :
    (deRhamPullbackIsoOfIsogeny (A := A) (B := B) hI U V ha).toLinearMap =
      deRhamPullbackH1 (A := A) (B := B) hI U V a := rfl

local notation "T" => R ⧸ I
local notation "U₀" => scalarAffineCover A.X.hom T U
local notation "V₀" => scalarAffineCover B.X.hom T V

/-- The specialization of an isogeny pullback is an equivalence on the actual
cohomology modules of the quotient schemes. -/
def specializedDeRhamIsoOfIsogeny :
    H1 (scalarStructure B.X.hom T) V₀ ≃ₗ[T] H1 (scalarStructure A.X.hom T) U₀ :=
  (deRhamH1QuotientEquiv hI B V).symm.trans
    (((deRhamPullbackIsoOfIsogeny hI U V ha).baseChange R T).trans (deRhamH1QuotientEquiv hI A U))

/-- The cohomology comparison for an isogeny commutes with specialization. -/
theorem scalarPullbackH1_deRhamPullbackIsoOfIsogeny (z : H1 B.X.hom V) :
    specializedDeRhamIsoOfIsogeny hI U V ha (scalarPullbackH1 B.X.hom T V z) =
      scalarPullbackH1 A.X.hom T U (deRhamPullbackIsoOfIsogeny hI U V ha z) := by
  rw [← deRhamH1QuotientEquiv_one_tmul hI B V z]
  let e := deRhamPullbackIsoOfIsogeny hI U V ha
  let eT : T ⊗[R] H1 B.X.hom V ≃ₗ[T] T ⊗[R] H1 A.X.hom U := e.baseChange R T
  change deRhamH1QuotientEquiv hI A U
    (eT ((deRhamH1QuotientEquiv hI B V).symm (deRhamH1QuotientEquiv hI B V ((1 : T) ⊗ₜ[R] z)))) = _
  rw [LinearEquiv.symm_apply_apply, show eT ((1 : T) ⊗ₜ[R] z) = (1 : T) ⊗ₜ[R] e z from rfl,
    deRhamH1QuotientEquiv_one_tmul]

/-- The specialized equivalence is the actual pullback on the quotient schemes. -/
@[simp]
theorem specializedDeRhamIsoOfIsogeny_toLinearMap :
    (specializedDeRhamIsoOfIsogeny hI U V ha).toLinearMap = specializedDeRhamPullbackH1 hI U V a := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := scalarPullbackH1_surjective_of_squareZero hI B V z
  change specializedDeRhamIsoOfIsogeny hI U V ha (scalarPullbackH1 B.X.hom T V x) = _
  rw [scalarPullbackH1_deRhamPullbackIsoOfIsogeny]
  exact scalarPullbackH1_deRhamPullbackH1 hI U V a x

/-- On the quotient schemes, an isogeny identifies their Hodge steps. -/
theorem specializedDeRhamIsoOfIsogeny_mem_hodge_iff (z : H1 (scalarStructure B.X.hom T) V₀) :
    specializedDeRhamIsoOfIsogeny hI U V ha z ∈ hodgeF1 (scalarStructure A.X.hom T) U₀ ↔
      z ∈ hodgeF1 (scalarStructure B.X.hom T) V₀ := by
  obtain ⟨x, rfl⟩ := scalarPullbackH1_surjective_of_squareZero hI B V z
  rw [scalarPullbackH1_deRhamPullbackIsoOfIsogeny]
  change scalarPullbackH1 A.X.hom T U (deRhamPullbackH1 hI U V a x) ∈ _ ↔ _
  constructor
  · intro hx
    have hr := deRhamRationalPullback_maps_reducedHodge (A := B) (B := A) hI V U
      (localIsogenyInverse ha) (deRhamPullbackH1 hI U V a x) hx
    change scalarPullbackH1 B.X.hom T V
      ((deRhamPullbackIsoOfIsogeny hI U V ha).symm (deRhamPullbackIsoOfIsogeny hI U V ha x)) ∈ _ at hr
    rwa [LinearEquiv.symm_apply_apply] at hr
  · exact deRhamPullbackH1_maps_reducedHodge hI U V a x

end Langlands.AbelianScheme
