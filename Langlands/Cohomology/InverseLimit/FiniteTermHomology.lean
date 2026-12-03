import Langlands.Cohomology.InverseLimit.MittagLefflerShortExactLimit
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Homology of a countable inverse system with finite terms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex hiding forget

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Cohomology

universe u v w

variable {R : Type u} [Ring R]

private theorem liftSections_of_finite
    {F G : ℕᵒᵖ ⥤ ModuleCat.{v} R} (f : F ⟶ G)
    (y : (G ⋙ forget (ModuleCat.{v} R)).sections)
    (hfin : ∀ j, Finite (F.obj j)) (hy : ∀ j, ∃ x : F.obj j, f.app j x = y.val j) :
    ∃ x : (F ⋙ forget (ModuleCat.{v} R)).sections, ∀ j, f.app j (x.val j) = y.val j := by
  let P := MittagLefflerLimit.fiber f y
  have (j : ℕᵒᵖ) : Nonempty (P.obj j) := by
    obtain ⟨x, hx⟩ := hy j
    exact ⟨⟨x, hx⟩⟩
  have hP : P.IsMittagLeffler := by
    apply P.isMittagLeffler_of_exists_finite_range
    intro j
    let := hfin j
    have : Finite (P.obj j) := Subtype.finite
    exact ⟨j, 𝟙 j, Set.finite_range _⟩
  obtain ⟨x₀⟩ := P.toEventualRanges_nonempty hP (op 0)
  obtain ⟨s, hs, _⟩ := exists_mem_sections_of_surjective_map
    (fun n => P.surjective_toEventualRanges hP (homOfLE (Nat.le_succ n)).op) 0 x₀
  let x := P.toEventualRangesSectionsEquiv ⟨s, hs⟩
  exact ⟨⟨fun j => (x.val j).val, fun {_ _} a => congrArg Subtype.val (x.property a)⟩,
    fun j => (x.val j).property⟩

variable {ι : Type w} {c : ComplexShape ι}
variable (K : ℕᵒᵖ ⥤ HomologicalComplex (ModuleCat.{v} R) c)

set_option hygiene false in
local notation "C" => (ModuleCat.{v} R)
local notation "term(" i ")" => (K ⋙ HomologicalComplex.eval C c i)
local notation "cycles(" i ")" => (K ⋙ HomologicalComplex.cyclesFunctor C c i)
local notation "homology(" i ")" => (K ⋙ HomologicalComplex.homologyFunctor C c i)

private def termSectionEquiv (i : ι) :
    (limit K).X i ≃ (term(i) ⋙ forget C).sections :=
  Types.isLimitEquivSections (isLimitOfPreserves (forget C)
    (isLimitOfPreserves (HomologicalComplex.eval C c i) (limit.isLimit K)))

@[simp] private theorem termSectionEquiv_apply (i : ι) (x : (limit K).X i) (j : ℕᵒᵖ) :
    (termSectionEquiv K i x).val j = (limit.π K j).f i x := rfl

@[simp] private theorem termSectionEquiv_symm_apply (i : ι)
    (s : (term(i) ⋙ forget C).sections) (j : ℕᵒᵖ) :
    (limit.π K j).f i ((termSectionEquiv K i).symm s) = s.val j :=
  congrArg (fun z : (term(i) ⋙ forget C).sections => z.val j)
    ((termSectionEquiv K i).apply_symm_apply s)

private theorem term_eq (i : ι) {x y : (limit K).X i}
    (h : ∀ j, (limit.π K j).f i x = (limit.π K j).f i y) : x = y :=
  (termSectionEquiv K i).injective (Subtype.ext (funext h))

private def cycleSection (i : ι) (z : (limit K).cycles i) :
    (cycles(i) ⋙ forget C).sections :=
  Types.sectionOfCone ((forget C).mapCone
    ((HomologicalComplex.cyclesFunctor C c i).mapCone (limit.cone K))) z

@[simp] private theorem cycleSection_val (i : ι) (z : (limit K).cycles i) (j : ℕᵒᵖ) :
    (cycleSection K i z).val j = cyclesMap (limit.π K j) i z := rfl

private theorem cycleSection_surjective (i : ι) : Function.Surjective (cycleSection K i) := by
  intro s
  let t : (term(i) ⋙ forget C).sections :=
    ⟨fun j => (K.obj j).iCycles i (s.val j), fun {j k} a => by
      change (K.map a).f i ((K.obj j).iCycles i (s.val j)) = _
      rw [← CategoryTheory.comp_apply, ← cyclesMap_i, CategoryTheory.comp_apply]
      exact congrArg ((K.obj k).iCycles i) (s.property a)⟩
  let x := (termSectionEquiv K i).symm t
  have hx : (limit K).d i (c.next i) x = 0 := by
    apply term_eq K (c.next i)
    intro j
    rw [map_zero, ← CategoryTheory.comp_apply, ← (limit.π K j).comm,
      CategoryTheory.comp_apply, termSectionEquiv_symm_apply]
    exact ConcreteCategory.congr_hom ((K.obj j).iCycles_d i (c.next i)) (s.val j)
  let z : (limit K).cycles i := ((limit K).sc i).moduleCatCyclesIso.inv ⟨x, hx⟩
  have hz : (limit K).iCycles i z = x :=
    ConcreteCategory.congr_hom ((limit K).sc i).moduleCatCyclesIso_inv_iCycles ⟨x, hx⟩
  refine ⟨z, Subtype.ext (funext fun j => ?_)⟩
  change cyclesMap (limit.π K j) i z = s.val j
  apply (ModuleCat.mono_iff_injective ((K.obj j).iCycles i)).mp inferInstance
  rw [← CategoryTheory.comp_apply, cyclesMap_i, CategoryTheory.comp_apply, hz,
    termSectionEquiv_symm_apply]

private theorem cycleSection_injective (i : ι) : Function.Injective (cycleSection K i) := by
  intro x y h
  apply (ModuleCat.mono_iff_injective ((limit K).iCycles i)).mp inferInstance
  apply term_eq K i
  intro j
  have hmap (z : (limit K).cycles i) :
      (K.obj j).iCycles i ((cycleSection K i z).val j) =
        (limit.π K j).f i ((limit K).iCycles i z) :=
    ConcreteCategory.congr_hom (cyclesMap_i (limit.π K j) i) z
  rw [← hmap x, ← hmap y, h]

private theorem homologyComparison_on_cycles (i : ι) (z : (limit K).cycles i) (j : ℕᵒᵖ) :
    limit.π (homology(i)) j
        (limit.post K (HomologicalComplex.homologyFunctor C c i) ((limit K).homologyπ i z)) =
      (K.obj j).homologyπ i ((cycleSection K i z).val j) := by
  calc
    _ = homologyMap (limit.π K j) i ((limit K).homologyπ i z) :=
      ConcreteCategory.congr_hom (limit.post_π K (HomologicalComplex.homologyFunctor C c i) j) _
    _ = _ := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (limit.π K j) i) z

set_option maxHeartbeats 600000 in
/-- The canonical homology comparison for a countable tower is invertible when
the two terms incident to the incoming differential are finite at each stage. -/
theorem isIso_limit_post_homology_of_finite_terms (i : ι)
    (hprev : ∀ j, Finite ((K.obj j).X (c.prev i)))
    (hcur : ∀ j, Finite ((K.obj j).X i)) :
    IsIso (limit.post K (HomologicalComplex.homologyFunctor C c i)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨z, rfl⟩ :=
      (ModuleCat.epi_iff_surjective ((limit K).homologyπ i)).mp inferInstance y
    let w := cycleSection K i z
    let d : (K ⋙ HomologicalComplex.eval C c (c.prev i)) ⟶ cycles(i) :=
      Functor.whiskerLeft (K ⋙ HomologicalComplex.shortComplexFunctor C c i)
        (ShortComplex.toCyclesNatTrans C)
    have hboundary (j : ℕᵒᵖ) : ∃ a : (K.obj j).X (c.prev i), d.app j a = w.val j := by
      let S := (K.obj j).sc i
      let T := ShortComplex.mk S.toCycles S.homologyπ S.toCycles_comp_homologyπ
      have hT : T.Exact := T.exact_of_g_is_cokernel S.homologyIsCokernel
      have hw : (K.obj j).homologyπ i (w.val j) = 0 := by
        rw [← homologyComparison_on_cycles K, hy, map_zero]
      exact (ShortComplex.moduleCat_exact_iff T).mp hT (w.val j) hw
    obtain ⟨s, hs⟩ := liftSections_of_finite d w hprev hboundary
    let a := (termSectionEquiv K (c.prev i)).symm s
    have haz : ((limit K).sc i).toCycles a = z := by
      apply cycleSection_injective K i
      refine Subtype.ext (funext fun j => ?_)
      change cyclesMap (limit.π K j) i (((limit K).sc i).toCycles a) = w.val j
      calc
        _ = ((K.obj j).sc i).toCycles ((limit.π K j).f (c.prev i) a) :=
          ConcreteCategory.congr_hom (ShortComplex.toCycles_naturality
            ((HomologicalComplex.shortComplexFunctor C c i).map (limit.π K j)))
            (show ((limit K).sc i).X₁ from a)
        _ = ((K.obj j).sc i).toCycles (s.val j) :=
          congrArg ((K.obj j).sc i).toCycles (termSectionEquiv_symm_apply K (c.prev i) s j)
        _ = _ := hs j
    change ((limit K).sc i).homologyπ z = 0
    rw [← haz]
    exact ConcreteCategory.congr_hom ((limit K).sc i).toCycles_comp_homologyπ a
  · intro y
    let p : cycles(i) ⟶ homology(i) :=
      Functor.whiskerLeft K (HomologicalComplex.natTransHomologyπ C c i)
    have hfin (j : ℕᵒᵖ) : Finite ((K.obj j).cycles i) := by
      let := hcur j
      exact Finite.of_injective ((K.obj j).iCycles i)
        ((ModuleCat.mono_iff_injective _).mp inferInstance)
    obtain ⟨s, hs⟩ := liftSections_of_finite p (MittagLefflerLimit.limitSection _ y) hfin
      (fun j => (ModuleCat.epi_iff_surjective ((K.obj j).homologyπ i)).mp inferInstance _)
    obtain ⟨z, rfl⟩ := cycleSection_surjective K i s
    refine ⟨(limit K).homologyπ i z, Concrete.limit_ext _ _ _ fun j => ?_⟩
    rw [homologyComparison_on_cycles K]
    exact hs j

/-- Homology commutes with the inverse limit under the finite term hypotheses.
The forward map is the canonical map induced by the projections. -/
def limitHomologyIsoOfFiniteTerms (i : ι)
    (hprev : ∀ j, Finite ((K.obj j).X (c.prev i)))
    (hcur : ∀ j, Finite ((K.obj j).X i)) :
    (limit K).homology i ≅ limit (homology(i)) :=
  letI := isIso_limit_post_homology_of_finite_terms K i hprev hcur
  asIso (limit.post K (HomologicalComplex.homologyFunctor C c i))

end Langlands.Cohomology
