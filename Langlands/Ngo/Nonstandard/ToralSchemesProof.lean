import Langlands.Ngo.Nonstandard.ToralSchemes
import Langlands.Ngo.Nonstandard.ToralComparisonProof
import Langlands.Ngo.Nonstandard.ToralDiscriminantProof

/-! # Comparing the split quotient maps and their regular opens -/

open AlgebraicGeometry CategoryTheory
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

universe u i j y z

/-- The split quotient square of Ngô 1.12.6 and the pullback of its regular open. -/
theorem toralSchemeComparison {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) (R : Type u) [CommRing R] :
    ToralSchemeComparisonStatement ψ R := by
  intro h₁ h₂
  obtain ⟨⟨t, ht, _⟩, h⟩ := toralComparison ψ R h₁ h₂
  obtain ⟨c, hc, _⟩ := (h t ht).2
  refine ⟨t, c, ht, hc, ?_, ?_⟩
  · have hsq : CommAlgCat.ofHom (toralInvariants R B.datum).val ≫ (CommAlgCat.isoMk t).hom =
        (CommAlgCat.isoMk c).hom ≫ CommAlgCat.ofHom (toralInvariants R A.datum).val := by
      exact CommAlgCat.hom_ext (AlgHom.ext fun f => (hc f).symm)
    have hmap := congrArg (algSpec (CommRingCat.of R)).map (congrArg Quiver.Hom.op hsq)
    rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp] at hmap
    exact hmap
  · intro htwo
    obtain ⟨s, hs⟩ := toralDiscriminant ψ R htwo h₁ h₂ t c ht hc
    change PrimeSpectrum.basicOpen (c (rootDiscriminant R B.datum)) =
      PrimeSpectrum.basicOpen (rootDiscriminant R A.datum)
    rw [hs, Algebra.smul_def]
    apply SetLike.ext
    intro p
    exact not_congr (p.asIdeal.unit_mul_mem_iff_mem
      (s.isUnit.map (algebraMap R (toralInvariants R A.datum))))

end Langlands.Ngo.Nonstandard
