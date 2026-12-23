import Langlands.Stabilization.Geometric.Descent.GlobalDescendant
import Langlands.Stabilization.Geometric.Descent.QuotientLevels

/-! # Testing the level on a Jordan product -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj NumberField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.IdentityComponent GroupScheme.GaloisPointComparison
open Global Global.AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]

private theorem localSection_eq {M : GroupScheme (Spec (CommRingCat.of F))}
    (s : rationalPoints M) (v : Place F) : localSection s v = toUnit _ ≫ s := by
  let f := CommAlgCat.ofHom (Algebra.ofId F (NumberField.AdeleRing (𝓞 F) F))
  let g := CommAlgCat.ofHom (adeleProjection F v)
  change (algSpec _).map g.op ≫ (algSpec _).map f.op ≫ (ringTestSelfIso F).hom ≫ s = _
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun z => z ≫ s) (toUnit_unique _ _)

private theorem conj_product_iff {M : Type*} [Group M] {K : Subgroup M} {s g a : M}
    (hg : g * s * g⁻¹ ∈ K) (ha : a * s = s * a) (u : M) :
    g * a * (s * u) * (g * a)⁻¹ ∈ K ↔ g * a * u * (g * a)⁻¹ ∈ K := by
  rw [← K.mul_mem_cancel_left hg (y := g * a * u * (g * a)⁻¹)]
  have h : g * a * (s * u) * (g * a)⁻¹ = g * s * g⁻¹ * (g * a * u * (g * a)⁻¹) := by
    rw [← mul_assoc (g * a) s u, mul_assoc g a s, ha]
    group
  rw [h]

/-- The outside-level restriction on the entire rational element in (2.6). -/
def RationalPair.Meets {G : GlobalKGroup F} {i : G.Index} {s : (G.component i).points}
    (S : Finset (Place F)) (K : Levels (G.component i).G) (p : RationalPair G i s) : Prop :=
  ∃ b, ConjugatesOutside S K p.element b

namespace GlobalDescendant

variable {G H Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {i : G.Index} {l : H.Index} {s : (G.component i).points}
    (E : GlobalDescendant q s H l) (hc : RationalComponentRatioStatement.{u})

include hc in
theorem inclusion_range_le : SubgroupFunctor.range E.inclusion ≤
    (G.component i).G.pointCentralizer s := by
  intro T t ht
  obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp ht
  have he := (hc _ _ _ _ _ _ (q.toCentralExtension.componentQuotient i) s).1
  have hx : a ≫ E.inclusion.hom.hom ∈
      (SubgroupFunctor.range (neutralι (G.component i).reductive s)).carrier T := by
    rw [he, SubgroupFunctor.mem_range]
    exact ⟨a ≫ E.iso.hom.hom.hom, by rw [inclusion, Grp.comp_hom_hom, Category.assoc]⟩
  obtain ⟨b, hb⟩ := SubgroupFunctor.mem_range.mp hx
  rw [neutralι, Grp.comp_hom_hom, ← Category.assoc] at hb
  exact (fullCentralizer (G.component i).reductive s).represents.2.le T ⟨_, hb⟩

include hc in
theorem local_commutes (v : Place F) (a : AdelicGroupPoints F (H.component l).G) :
    let b := atPlace F _ v (AdelicGroupPoints.map F _ _ E.inclusion a)
    b * localSection s v = localSection s v * b := by
  dsimp only
  rw [localSection_eq, ← mem_pointCentralizer, atPlace_map]
  exact E.inclusion_range_le hc _ ⟨atPlace F _ v a, rfl⟩

variable {S : Finset (Place F)} {K : Levels (G.component i).G}
    {g : AdelicGroupPoints F (G.component i).G}

include hc in
/-- The outside test on the Jordan product at the composite conjugator is exactly
that on the unipotent factor with the induced levels. -/
theorem product_iff (hg : ConjugatesOutside S K s g)
    (u : (H.component l).points) (a : AdelicGroupPoints F (H.component l).G) :
    ConjugatesOutside S K (s * rationalPoints.map E.inclusion u)
        (g * AdelicGroupPoints.map F _ _ E.inclusion a) ↔
      ConjugatesOutside S (E.levels K g) u a := by
  rw [E.conjugatesOutside_iff]
  unfold ConjugatesOutside
  refine forall_congr' fun v => forall_congr' fun hv => ?_
  have hm (y : (G.component i).points) : localSection (s * y) v =
      localSection s v * localSection y v := by simp only [localSection, map_mul]
  rw [hm, map_mul]
  exact conj_product_iff (hg v hv) (E.local_commutes hc v a) _

include hc in
/-- Outside-level condition on the rational pair of the ambient expansion. -/
theorem pair_meets (hg : ConjugatesOutside S K s g) (p : RationalPair G i s)
    (u : (H.component l).points) (hp : p.element = s * rationalPoints.map E.inclusion u)
    (hu : ∃ a, ConjugatesOutside S (E.levels K g) u a) :
    p.Meets S K := by
  unfold RationalPair.Meets
  obtain ⟨a, ha⟩ := hu
  rw [hp]
  exact ⟨_, (E.product_iff hc hg u a).mpr ha⟩

end GlobalDescendant
end Langlands.Stabilization.Geometric.Descent
