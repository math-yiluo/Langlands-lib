import Langlands.AlgebraicGeometry.EtaleRelationBaseChangeProof
import Langlands.AlgebraicGeometry.EtaleRelationQuotientProof
import Langlands.AlgebraicGeometry.EtaleStratumNeighborhoodProof
import Langlands.Ngo.Hitchin.CoinvariantFinitenessProof
import Langlands.Ngo.Hitchin.ComponentRelationsProof
import Langlands.Ngo.Hitchin.ComponentSheaves

/-!
# Cocharacter quotients on monodromy strata

Both systems of relations contain the neutral relations, so their stalks
are quotients of the same monodromy coinvariants at each point.
-/

open AlgebraicGeometry CategoryTheory Representation
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.EtaleRelationQuotient

universe u v w

namespace Langlands.Ngo.Hitchin

private theorem finite_of_neutralRelations_le_ker
    {G : Type v} [Group G] {M : Type u} [AddCommGroup M]
    (ρ : Representation ℤ G M) (P : Subgroup G × Subgroup G)
    [Finite (Coinvariants (ρ.comp P.2.subtype))]
    {A : Type u} [AddCommGroup A] (q : M →+ A) (hq : Function.Surjective q)
    (hle : neutralRelations ρ P ≤ q.ker) : Finite A := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective
    (Coinvariants.mk (ρ.comp P.2.subtype)).toAddMonoidHom (Coinvariants.mk_surjective _)
  have : Finite (M ⧸ neutralRelations ρ P) := Finite.of_injective e e.injective
  exact Finite.of_surjective _
    (QuotientAddGroup.lift_surjective_of_surjective (neutralRelations ρ P) q hq hle)

/-- The two cocharacter sheaves have the prescribed stalks and restrictions,
with a unique compatible epimorphism from the neutral model to the full one. -/
theorem componentSheaves : ComponentSheavesStatement.{u, v, w} := by
  intro X S G _ _ M _ _ _ ρ K _ _ _ W₀ F hF p
  obtain ⟨_, _, hneutral, hfull, hinc⟩ :=
    (cocharacterRelations.{v, u, w, u} M K).2 G ρ W₀
  have hfamily (N : Subgroup G × Subgroup G → AddSubgroup M) (hN : Monotone N)
      (hle : neutralRelations ρ ≤ N) : ComponentQuotientOnStrata ρ p N := by
    obtain ⟨hopen, hcommon⟩ := (etaleStratumNeighborhood X S _ F hF).2.2.2 M N hN
    obtain ⟨hepi, hpresents, _⟩ := etaleRelationQuotient X M (N ∘ p) hopen
    refine ⟨hopen, hepi, hpresents, hcommon, ?_, ?_⟩
    · intro Y f P hf
      exact (etaleRelationBaseChange X Y f M (N ∘ p) hopen).2 (N P)
        (fun y => congrArg N (hf y))
    · intro L _ _ s P hzero
      have : Finite (Coinvariants (ρ.comp P.2.subtype)) :=
        (coinvariantFiniteness.{v, u, 0} G M ρ P.2).1.mpr hzero
      let U := Scheme.Etale.mk (𝟙 X)
      let t : (Scheme.pointSmallEtale s).fiber.obj U := Over.homMk s (Category.comp_id s)
      obtain ⟨hsurj, hker⟩ := hpresents L s U t
      exact finite_of_neutralRelations_le_ker ρ P (germ (projection (N ∘ p)) s U t).hom
        hsurj ((hle P).trans hker.symm.le)
  have hle : neutralRelations ρ ≤ componentRelations ρ W₀ := fun P => (hinc P).2
  have hn := hfamily _ hneutral le_rfl
  have hc := hfamily _ hfull hle
  refine ⟨hn, hc, ?_⟩
  exact (etaleRelationQuotient X M (neutralRelations ρ ∘ p) hn.1).2.2.2
    (componentRelations ρ W₀ ∘ p) hc.1 (fun x => hle (p x))

end Langlands.Ngo.Hitchin
