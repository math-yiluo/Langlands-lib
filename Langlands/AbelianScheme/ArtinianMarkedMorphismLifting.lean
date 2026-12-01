import Langlands.AbelianScheme.ArtinianDeRhamPullback
import Langlands.AbelianScheme.ArtinianHodgeSummandRealization

/-! # Lifting a morphism between marked abelian schemes -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  {I : Ideal R} (hI : I * I = ⊥)
  {A B A' B' : AbelianScheme (Spec (CommRingCat.of R))}
  (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  (U' : Scheme.AffineOpenCover.{u} A'.X.left) (V' : Scheme.AffineOpenCover.{u} B'.X.left)
  [Finite U.I₀] [Finite V.I₀] [Finite U'.I₀] [Finite V'.I₀]
  (e : quotientBaseChange I A' ≅ quotientBaseChange I A)
  (f : quotientBaseChange I B' ≅ quotientBaseChange I B)
  (a : quotientBaseChange I A ⟶ quotientBaseChange I B)

/-- A reduced homomorphism lifts between marked schemes when its corrected
pullback preserves their Hodge steps after transport along the markings. -/
theorem exists_lift_of_marked_deRhamPreservation
    (h : ∀ z : H1 B.X.hom V,
      deRhamPullbackH1 (A := B') (B := B) hI V' V f.hom z ∈ hodgeF1 B'.X.hom V' →
      deRhamPullbackH1 (A := A') (B := A) hI U' U e.hom
        (deRhamPullbackH1 (A := A) (B := B) hI U V a z) ∈ hodgeF1 A'.X.hom U') :
    ∃ g : A' ⟶ B', (baseChange (quotientBaseMap I)).map g ≫ f.hom = e.hom ≫ a := by
  let b := e.hom ≫ a ≫ f.inv
  have hb : b ≫ f.hom = e.hom ≫ a := by simp [b]
  have comm : (deRhamPullbackH1 (A := A') (B := B') hI U' V' b).comp
      (deRhamPullbackH1 (A := B') (B := B) hI V' V f.hom) =
    (deRhamPullbackH1 (A := A') (B := A) hI U' U e.hom).comp
      (deRhamPullbackH1 (A := A) (B := B) hI U V a) := by
    rw [← deRhamPullbackH1_comp, ← deRhamPullbackH1_comp, hb]
  obtain ⟨g, hg⟩ := exists_lift_of_deRhamPullbackH1_preserves hI U' V' b (by
    intro w hw
    let z := deRhamPullbackH1 (A := B) (B := B') hI V V' f.inv w
    have hzw : deRhamPullbackH1 (A := B') (B := B) hI V' V f.hom z = w := by
      change ((deRhamPullbackH1 (A := B') (B := B) hI V' V f.hom).comp
        (deRhamPullbackH1 (A := B) (B := B') hI V V' f.inv)) w = w
      rw [← deRhamPullbackH1_comp, f.hom_inv_id, deRhamPullbackH1_id]
      rfl
    rw [← hzw]
    change ((deRhamPullbackH1 (A := A') (B := B') hI U' V' b).comp
      (deRhamPullbackH1 (A := B') (B := B) hI V' V f.hom)) z ∈ hodgeF1 A'.X.hom U'
    rw [comm]
    exact h z (hzw.symm ▸ hw))
  exact ⟨g, hg ▸ hb⟩

variable (hm : IsLocalRing.maximalIdeal R * I = ⊥)
  (L : Submodule R (H1 A.X.hom U))
  (hLF : Module.Finite R L) (hLFree : Module.Free R L)
  (hQF : Module.Finite R (H1 A.X.hom U ⧸ L)) (hQFree : Module.Free R (H1 A.X.hom U ⧸ L))
  (hLred : L ⊔ I • ⊤ = hodgeF1 A.X.hom U ⊔ I • ⊤)

include hm hLF hLFree hQF hQFree hLred in
/-- A lifted Hodge summand stable under a family of reduced endomorphisms
is realized by a single marked abelian scheme on which all the endomorphisms lift. -/
theorem exists_marked_artinianLifts_of_invariantSummand {J : Type u}
    (a : J → (quotientBaseChange I A ⟶ quotientBaseChange I A))
    (ha : ∀ i x, x ∈ L → deRhamPullbackH1 (A := A) (B := A) hI U U (a i) x ∈ L) :
    ∃ (B : AbelianScheme (Spec (CommRingCat.of R)))
      (e : quotientBaseChange I B ≅ quotientBaseChange I A)
      (V : Scheme.AffineOpenCover.{u} B.X.left),
      ∃ hV : Finite V.I₀,
        letI := hV
        (hodgeF1 B.X.hom V).comap (deRhamPullbackH1 (A := B) (B := A) hI V U e.hom) = L ∧
        ∃ g : J → (B ⟶ B), ∀ i, (baseChange (quotientBaseMap I)).map (g i) ≫ e.hom = e.hom ≫ a i := by
  obtain ⟨B, e, V, hV, β, hβ, hOver, _, _, hL⟩ :=
    artinianHodgeSummandRealization R I hI hm A U L hLF hLFree hQF hQFree hLred
  let := hV
  let C : CompatibleDeRhamCharts e.hom V U := ⟨β, hβ⟩
  have hc : (hodgeF1 B.X.hom V).comap (deRhamPullbackH1 (A := B) (B := A) hI V U e.hom) = L := by
    rw [deRhamPullbackH1_eq_of_compatible hI V U e.hom C]
    exact hL
  have hlift (i : J) : ∃ g : B ⟶ B, (baseChange (quotientBaseMap I)).map g ≫ e.hom = e.hom ≫ a i := by
    apply exists_lift_of_marked_deRhamPreservation hI U U V V e e (a i)
    intro z hz
    change z ∈ (hodgeF1 B.X.hom V).comap (deRhamPullbackH1 (A := B) (B := A) hI V U e.hom) at hz
    change deRhamPullbackH1 (A := A) (B := A) hI U U (a i) z ∈
      (hodgeF1 B.X.hom V).comap (deRhamPullbackH1 (A := B) (B := A) hI V U e.hom)
    rw [hc] at hz ⊢
    exact ha i z hz
  choose g hg using hlift
  exact ⟨B, e, V, hV, hc, g, hg⟩

end Langlands.AbelianScheme
