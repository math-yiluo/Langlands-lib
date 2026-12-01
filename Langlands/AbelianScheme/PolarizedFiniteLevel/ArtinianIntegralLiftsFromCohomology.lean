import Langlands.AbelianScheme.ArtinianInvariantHodgeSummand
import Langlands.AbelianScheme.ArtinianMarkedMorphismLifting
import Langlands.AbelianScheme.PolarizedFiniteLevel.ArtinianPolarizationCohomologyStatement

/-! # Simultaneous polarized integral lifting from the filtered comparison -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

variable (P : Prerequisites.{u})
  {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  (I : Ideal R) [IsLocalRing (R ⧸ I)] (hI : I * I = ⊥) (hm : IsLocalRing.maximalIdeal R * I = ⊥)
  (A : AbelianScheme (Spec (CommRingCat.of R)))
  (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]
  (β : U.I₀ → U.I₀) (hβ : ∀ i, coverOpens U i ≤ ι[A.X].left ⁻¹ᵁ coverOpens U (β i))
  (hInv : Function.Involutive β)
  (W : DualWitness (quotientBaseChange I A)) (lam₀ : quotientBaseChange I A ⟶ W.dual P)

local notation "A₀" => quotientBaseChange I A
local notation "D₀" => W.dual P
local notation "q" => quotientBaseMap I

variable {D : Type u} [Ring D] [StarRing D] [Algebra ℚ D] [FiniteDimensional ℚ D] [IsSimpleRing D]
  (r : D →ₐ[ℚ] End0 (quotientBaseChange I A))

include hI hm hβ hInv in
/-- The filtered comparison and the chosen reference lift produce simultaneous
integral lifts of the polarization and each specified multiple of the action. -/
theorem exists_marked_polarizedIntegralLifts_of_cohomology
    (hcomp : ArtinianPolarizationCohomologyStatement P) (hpol : W.IsPolarization P lam₀)
    (hRos : ∀ a, comp0 A₀ A₀ D₀ (r a).asHom (homToHom0 lam₀) =
      comp0 A₀ D₀ D₀ (homToHom0 lam₀) (W.dualEndomorphismHom0 P (r (star a)).asHom))
    {J : Type u} (a : J → D) (m : J → ℤ) (g : J → (A₀ ⟶ A₀))
    (hg : ∀ i, homToHom0 (g i) = m i • (r (a i)).asHom) :
    ∃ (A' : AbelianScheme (Spec (CommRingCat.of R))) (e : quotientBaseChange I A' ≅ A₀)
      (W' : DualWitness A') (lam' : A' ⟶ W'.dual P),
      W'.pullbackMap P q (W'.pullback P q) lam' =
        DualWitness.transportMap P e (W'.pullback P q) W lam₀ ∧
      ∃ f : J → (A' ⟶ A'), ∀ i, (baseChange q).map (f i) ≫ e.hom = e.hom ≫ g i := by
  obtain ⟨B, B₀, hB, hB₀, hRed, hLag, hAdj, hLift⟩ := hcomp R I hI hm A U W lam₀ hpol
  let rOp := r.op
  have hRosAdj (b : Dᵐᵒᵖ) (x y : H1 A.X.hom U) :
      B (deRhamRationalEnd (A := A) hI U (rOp b) x) y =
        B x (deRhamRationalEnd (A := A) hI U (rOp (star b)) y) :=
    hAdj (r b.unop).asHom (r (star b.unop)).asHom (hRos b.unop) x y
  obtain ⟨L, hLF, hLFree, hQF, hQFree, hLRed, hStable, hIsot⟩ :=
    exists_artinianInvariantHodgeSummand I hI A U β hβ hInv rOp B B₀ hB hB₀ hRed hLag hRosAdj
  have hMaps (i : J) (x : H1 A.X.hom U) (hx : x ∈ L) :
      deRhamPullbackH1 (A := A) (B := A) hI U U (g i) x ∈ L := by
    rw [← deRhamRationalPullback_ofHom, hg, map_zsmul]
    change m i • (deRhamRationalPullback (A := A) (B := A) hI U U (r (a i)).asHom x) ∈ L
    rw [← Int.cast_smul_eq_zsmul R]
    exact L.smul_mem _ (hStable (MulOpposite.op (a i)) x hx)
  obtain ⟨A', e, V, hV, hVhodge, f, hf⟩ := exists_marked_artinianLifts_of_invariantSummand
    hI U hm L hLF hLFree hQF hQFree hLRed g hMaps
  let := hV
  obtain ⟨W', lam', hlam'⟩ := hLift A' e V (hVhodge.symm ▸ hIsot)
  exact ⟨A', e, W', lam', hlam', f, hf⟩

end Langlands.AbelianScheme.PolarizedFiniteLevel
