import Langlands.GroupScheme.Absolute.MaximalTorusPointsStatement
import Langlands.GroupScheme.Rational.LocalTorusH1FinitenessProof
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Torus.SplitReflection

/-! # Positive powers on the rational points of a torus -/

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme
open GaloisPointComparison

set_option backward.isDefEq.respectTransparency false in
theorem torusRationalPointsDivisible : TorusRationalPointsDivisibleStatement.{u} := by
  intro k _ _ S hS n hn
  have hs := hS.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  obtain ⟨I, hI, e, _⟩ := TorusH1.split_coordinates _ hs k
  let b := (rationalCoeffEquiv k S.toGrp).trans e
  refine ⟨fun x => ?_, TorusH1.finite_roots b (Nat.pos_of_ne_zero hn) 1⟩
  have hroot (i : I) : ∃ a : kˣ, a ^ n = b x i := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (b x i : k) (Nat.pos_of_ne_zero hn)
    have hz' : z ≠ 0 := by
      intro he
      rw [he, zero_pow hn] at hz
      exact (b x i).ne_zero hz.symm
    exact ⟨Units.mk0 z hz', Units.ext (by simpa using hz)⟩
  choose a ha using hroot
  refine ⟨b.symm a, b.injective ?_⟩
  rw [map_pow, MulEquiv.apply_symm_apply]
  exact funext ha

end Langlands.GroupScheme
