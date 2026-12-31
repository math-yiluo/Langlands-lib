import Langlands.Stabilization.Local.WeightedPadic.TwistedParabolicModel
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.Rational.ReductiveParabolicContraction

/-! # Realization of a parabolic model with twisted actions -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme

universe u

private theorem radicalAction {S : Scheme.{u}} {G U : GroupScheme S} {i : U ⟶ G}
    {ψ : (Gm S).toGrp ⟶ G} (hi : (Dynamic.unipotent ψ).IsRepresentedBy i)
    (σ : G ≅ G) (hσ : ψ ≫ σ.hom = ψ) : ∃ e : U ≅ U, e.hom ≫ i = i ≫ σ.hom := by
  have hinv : ψ ≫ σ.inv = ψ := by
    calc
      _ = (ψ ≫ σ.hom) ≫ σ.inv := by rw [hσ]
      _ = ψ := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have he : Dynamic.unipotent ψ = (Dynamic.unipotent ψ).comap σ.inv := by
    have h := Dynamic.unipotent_eq_comap_of_iso ψ σ.symm
    rw [Iso.symm_hom, hinv] at h
    exact h
  have hi' := hi.comp_iso σ
  rw [← he] at hi'
  exact ⟨hi'.isoOfIsRepresentedBy hi, hi'.isoOfIsRepresentedBy_hom_comp hi⟩

/-- Choose the radical from the rational Levi structure and transport it
along each automorphism preserving the dynamic subgroup. -/
theorem twistedParabolicModel : TwistedParabolicModelStatement.{u} := by
  intro F _ G M i ψ hG hi
  let : Smooth G.X.hom := hG.smooth
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let D := fixedLeviParabolicModel hG ψ hi
  obtain ⟨U, r, hr, hm⟩ := D.levi.exists_unipotentRadical
  have hc := hr.1.isClosedSubgroup.comp D.parabolic.isClosedSubgroup
  have hu : (Dynamic.unipotent ψ).IsRepresentedBy (r ≫ D.p) :=
    ⟨hc.mono_overHom, Dynamic.range_comp_radical_eq_unipotent_of_reductive
      hG ψ D.p D.parabolic_rep r hr.1⟩
  exact ⟨{ toFixedLeviParabolicModel := D
           U := U
           affineU := hc.isAffineHom
           finiteU := hc.locallyOfFiniteType
           r := r
           unipotent := hr
           decomposition := hm
           radical_rep := hu
           action := radicalAction hu }⟩

end Langlands.Stabilization.Local.WeightedPadic
