import Langlands.Stabilization.Geometric.Descent.LocalComponents

/-! # Lifts of the rational component group and their action on the descendant -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.IdentityComponent
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.Descent

section Field

variable {K : Type u} [Field K] [CharZero K]
    {A B : GroupScheme (Spec (CommRingCat.of K))}

/-- For a lift of a centralizing section, membership in the descendant is
exactly neutrality of this section in the full centralizer. -/
theorem mem_descendant_iff_neutral (hB : IsConnectedReductive B) (x : rationalPoints B)
    (p : A ⟶ B) (a : rationalPoints A) (b : rationalPoints (fullCentralizer hB x).group)
    (hb : rationalPoints.map (fullCentralizer hB x).hom b = rationalPoints.map p a) :
    a ∈ (rationalPoints.map (descendantι hB x p)).range ↔
      b ∈ rationalIdentitySubgroup (fullCentralizer hB x).group := by
  let C := fullCentralizer hB x
  let := C.closed.mono_overHom
  change a ∈ (SubgroupFunctor.range (descendantι hB x p)).carrier (𝟙_ _) ↔ _
  rw [range_descendantι, SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range,
    mem_rationalIdentitySubgroup]
  apply exists_congr
  intro y
  change y ≫ (neutralι hB x).hom.hom = rationalPoints.map p a ↔ _
  rw [← hb, neutralι, Grp.comp_hom_hom, ← Category.assoc, rationalPoints.map_apply]
  exact cancel_mono C.hom.hom.hom

end Field

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    (q : GlobalCentralExtension G Q) {S : Finset (Place F)} {j : G.Indices S}
    (x : Q.ComponentPoints S (q.indicesAt S j))

/-- The full inverse image of the centralizer of the quotient element. -/
def localLifts : Subgroup (G.ComponentPoints S j) :=
  (localCentralizerInclusion x).range.comap (q.pointsAt S j)

theorem mem_localLifts (g : G.ComponentPoints S j) :
    g ∈ localLifts q x ↔ Commute x (q.pointsAt S j g) :=
  mem_range_localCentralizerInclusion _ _

private theorem exists_section (g : localLifts q x) :
    ∃ b, localCentralizerInclusion x b = q.pointsAt S j g.val := g.property

/-- Factor the quotient through its full centralizer. -/
def localLiftMap : localLifts q x →* LocalCentralizerPoints x where
  toFun g := (exists_section q x g).choose
  map_one' := by
    apply localCentralizerInclusion_injective
    rw [(exists_section q x 1).choose_spec, map_one]
    exact map_one _
  map_mul' g h := by
    apply localCentralizerInclusion_injective
    rw [(exists_section q x (g * h)).choose_spec, map_mul, (exists_section q x g).choose_spec,
      (exists_section q x h).choose_spec]
    exact map_mul _ _ _

theorem localLiftMap_spec (g : localLifts q x) :
    localCentralizerInclusion x (localLiftMap q x g) = q.pointsAt S j g.val :=
  (exists_section q x g).choose_spec

theorem localLiftMap_surjective : Function.Surjective (localLiftMap q x) := by
  intro b
  obtain ⟨g, hg⟩ := q.pointsAt_surjective S j (localCentralizerInclusion x b)
  refine ⟨⟨g, b, hg.symm⟩, localCentralizerInclusion_injective x ?_⟩
  exact (localLiftMap_spec q x _).trans hg

/-- The finite rational component represented by a conjugating tuple upstairs. -/
def localLiftProjection : localLifts q x →* LocalRationalComponents x :=
  (localComponentProjection x).comp (localLiftMap q x)

theorem localLiftProjection_surjective : Function.Surjective (localLiftProjection q x) :=
  (localComponentProjection_surjective x).comp (localLiftMap_surjective q x)

theorem mem_ker_localLiftProjection (g : localLifts q x) :
    g ∈ (localLiftProjection q x).ker ↔
      ∀ v : S, g.val v ∈ (rationalPoints.map (descendantι
        ((Q.localGroup v.val).component (q.indicesAt S j v)).reductive (x v)
        ((q.localExtension v.val).map (j v)))).range := by
  change localLiftMap q x g ∈ (localComponentProjection x).ker ↔ _
  rw [mem_ker_localComponentProjection]
  exact forall_congr' fun v => (mem_descendant_iff_neutral _ _ _ _ _
    (congrFun (localLiftMap_spec q x g) v)).symm

/-- The acting group is obtained by dividing the lifts by the descendant points. -/
def localLiftQuotient : (localLifts q x ⧸ (localLiftProjection q x).ker) ≃*
    LocalRationalComponents x :=
  QuotientGroup.quotientKerEquivOfSurjective (localLiftProjection q x)
    (localLiftProjection_surjective q x)

/-- Conjugation by the lift acts on the full preimage of the neutral centralizer. -/
def localLiftConjugation : localLifts q x →* MulAut (localLiftProjection q x).ker :=
  MulAut.conjNormal

theorem localLiftConjugation_apply (g : localLifts q x) (a : (localLiftProjection q x).ker) :
    (localLiftConjugation q x g a).val.val = MulAut.conj g.val a.val.val := rfl

end Langlands.Stabilization.Geometric.Descent
