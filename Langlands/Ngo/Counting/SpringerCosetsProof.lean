import Langlands.Ngo.Counting.SpringerCosets
import Langlands.GroupScheme.Loop.CosetComparisonProof

/-! # Realizing the twisting action by left multiplication -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/- The change of disc from the comparison of local Picard points works for
noncommutative ambient groups as well. -/
private theorem surjectiveSectionOfIso {S T : Scheme.{u}} (b : T ⟶ S) [IsIso b] (G : GroupScheme S) :
    Function.Surjective (baseChangeSectionHom b G) := by
  intro x
  let y := baseChangeBasePointsEquiv b G x
  let s : Over.mk (𝟙 S) ⟶ G.X := Over.homMk (inv b ≫ y.left) (by
    rw [Category.assoc, Over.w]
    exact IsIso.inv_hom_id b)
  refine ⟨s, (baseChangeBasePointsEquiv b G).injective ?_⟩
  apply Over.OverMorphism.ext
  rw [baseChangeBasePointsEquiv_left, baseChangeSectionHom_fst]
  change b ≫ inv b ≫ y.left = y.left
  rw [IsIso.hom_inv_id_assoc]

/-- An isomorphism of bases preserving the generic point preserves the integral subgroup. -/
theorem integralPoints_baseChangeModel_iso {R A L : Type u} [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] [Field L] [Algebra R L] [IsFractionRing R L]
    [Algebra A L] [IsFractionRing A L] {G : GroupScheme (Spec (CommRingCat.of L))}
    (M : IntegralModel R L G) (b : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R))
    [IsIso b] (hb : Spec.algebraMap A L ≫ b = Spec.algebraMap R L) :
    (M.baseChangeModel b hb).integralPoints = M.integralPoints := by
  have h (x : M.integralSections) :
      (M.baseChangeModel b hb).integralPointMap (baseChangeSectionHom b M.group x) =
        M.integralPointMap x := by
    let q := Spec.algebraMap A L
    let r := Spec.algebraMap R L
    have he : baseChangeSectionHom q ((baseChange b).obj M.group)
        (baseChangeSectionHom b M.group x) ≫
        (Descent.pullbackComparison b q r hb M.group).hom.hom.hom =
        baseChangeSectionHom r M.group x := by
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · rw [Over.comp_left, Category.assoc, Descent.pullbackComparison_hom_fst,
          ← Category.assoc, baseChangeSectionHom_fst, Category.assoc,
          baseChangeSectionHom_fst, baseChangeSectionHom_fst, ← Category.assoc, hb]
      · exact (Over.w _).trans (Over.w _).symm
    change _ ≫ (Descent.pullbackComparison b q r hb M.group).hom.hom.hom ≫
      M.genericIso.hom.hom.hom = _
    rw [← Category.assoc]
    exact congrArg (fun t => t ≫ M.genericIso.hom.hom.hom) he
  ext z
  rw [IntegralModel.mem_integralPoints, IntegralModel.mem_integralPoints]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := surjectiveSectionOfIso b M.group y
    exact ⟨x, (h x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, h x⟩

section
variable {K : Type u} [Field K]
  {T G : GroupScheme (Spec (CommRingCat.of (LaurentSeries K)))}
  {M : IntegralModel (PowerSeries K) (LaurentSeries K) T}
  {B : IntegralModel (PowerSeries K) (LaurentSeries K) G}

/-- Naturality of the rational loop equivalence for a morphism of models. -/
theorem rationalLoopEquiv_map {f : T ⟶ G} (i : M.Hom B f) (a : rationalPoints T) :
    rationalLoopEquiv M a ≫ i.hom.hom.hom = rationalLoopEquiv B (rationalPoints.map f a) := by
  let q := Spec.algebraMap (PowerSeries K) (LaurentSeries K)
  have h : M.genericIso.inv ≫ (baseChange q).map i.hom = f ≫ B.genericIso.inv := by
    apply (cancel_mono B.genericIso.hom).mp
    rw [Category.assoc, i.generic_comm, Iso.inv_hom_id_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have he : baseChangeBasePointsEquiv q M.group (a ≫ M.genericIso.inv.hom.hom) ≫
      i.hom.hom.hom = baseChangeBasePointsEquiv q B.group
        (rationalPoints.map f a ≫ B.genericIso.inv.hom.hom) := by
    rw [← baseChangeBasePointsEquiv_comp, Category.assoc]
    change baseChangeBasePointsEquiv q B.group
      (a ≫ (M.genericIso.inv ≫ (baseChange q).map i.hom).hom.hom) =
      baseChangeBasePointsEquiv q B.group ((a ≫ f.hom.hom) ≫ B.genericIso.inv.hom.hom)
    rw [h, Category.assoc]
    rfl
  apply Over.OverMorphism.ext
  rw [Over.comp_left]
  change (𝟙 _ ≫ (baseChangeBasePointsEquiv q M.group (a ≫ M.genericIso.inv.hom.hom)).left) ≫
      i.hom.hom.hom.left = 𝟙 _ ≫
      (baseChangeBasePointsEquiv q B.group (rationalPoints.map f a ≫ B.genericIso.inv.hom.hom)).left
  rw [Category.assoc, ← Over.comp_left, he]

local notation "A₀" => CommAlgCat.of K K
local notation "k₀" => CommRingCat.of K

private lemma sectionsEquiv_comp {S : Scheme.{u}} {G H : GroupScheme S} {D Z : Over S}
    (j : Z ⟶ D) (f : G ⟶ H) (x : Over.mk j.left ⟶ ((baseChange D.hom).obj G).X) :
    sectionsEquiv H j (x ≫ ((baseChange D.hom).map f).hom.hom) =
      sectionsEquiv G j x ≫ f.hom.hom := by
  apply Over.OverMorphism.ext
  rw [sectionsEquiv_left, Over.comp_left, Over.comp_left, sectionsEquiv_left, Category.assoc]
  change x.left ≫ pullback.lift _ _ _ ≫ _ = _
  rw [pullback.lift_fst, Category.assoc]

private lemma referenceLoop_comp {k : CommRingCat.{u}}
    {J P : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
    {S : SpringerDatum (k := k) P} {C : Over (Spec (CommRingCat.of (PowerSeries k)))}
    {χ : S.V ⟶ C} (H : S.CentralizerFamily J χ) (A : CommAlgCat.{u} k) (j : (loop J).obj A) :
    H.referenceLoop A j = j ≫ H.hom.hom.hom := by
  exact (sectionsEquiv_comp (puncture A) H.hom ((loopEquiv J A).symm j)).trans
    (congrArg (· ≫ H.hom.hom.hom) ((loopEquiv J A).apply_symm_apply j))

private lemma inducedCosets (U : Subgroup (rationalPoints G)) (hU : B.integralPoints = U) :
    ∃ e : (rationalPoints G ⧸ U) ≃ Cosets (k := k₀) B.group A₀,
      ∀ g : rationalPoints G, e (QuotientGroup.mk g) = QuotientGroup.mk (rationalLoopEquiv B g) := by
  let r := rationalLoopEquiv B
  let V := integral (k := k₀) B.group A₀
  have hh : ∀ x y, QuotientGroup.leftRel U x y ↔ QuotientGroup.leftRel V (r x) (r y) := by
    intro x y
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, ← map_inv, ← map_mul,
      ← hU, rationalLoopEquiv_mem_integral_iff]
  exact ⟨Quotient.congr r.toEquiv hh, fun _ => rfl⟩

end

set_option maxHeartbeats 3200000 in
/-- Geometric fibre points embed in the cosets with the prescribed centralizer action. -/
theorem springerCosets : SpringerCosetsStatement.{u} := by
  intro K _ _ R _ _ _ _ b _ hb G N _ B A
  have : Smooth B.group.X.hom := N.smooth_baseChangeModel b hb
  obtain ⟨i, hi⟩ := inducedCosets (B := B) N.integralPoints
    (integralPoints_baseChangeModel_iso N b hb)
  let e := i.trans (Equiv.ofBijective (ofCoset (k := CommRingCat.of K) B.group A)
    (fieldCosetComparison (k := CommRingCat.of K) B.group K (Or.inl inferInstance)))
  have he (g : rationalPoints G) : e (QuotientGroup.mk g) =
      ofCoset (k := CommRingCat.of K) B.group A (QuotientGroup.mk (rationalLoopEquiv B g)) := by
    change ofCoset (k := CommRingCat.of K) B.group A (i (QuotientGroup.mk g)) = _
    rw [hi]
  refine ⟨e, he, ?_⟩
  intro S _ C _ χ T M _ _ H f hf D κ
  let := (H.functorAction Set.univ).action A
  refine ⟨fun x y h => Subtype.ext (e.symm.injective h), ?_⟩
  intro a z
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (D z)
  have hz := (e.apply_symm_apply z.val).symm.trans ((congrArg e hg.symm).trans (he g))
  have ht := H.functorAction_coset Set.univ (rationalLoopEquiv M a) (rationalLoopEquiv B g) z hz
  rw [referenceLoop_comp] at ht
  have hmap := rationalLoopEquiv_map (M := M) (B := B) (f := f) ⟨H.hom, hf⟩ a
  change rationalLoopEquiv M a ≫ H.hom.hom.hom = _ at hmap
  rw [hmap] at ht
  apply e.injective
  rw [← hg]
  change e (e.symm _) = e (QuotientGroup.mk (rationalPoints.map f a * g))
  rw [Equiv.apply_symm_apply, he, map_mul]
  exact ht

end Langlands.Ngo.Counting
