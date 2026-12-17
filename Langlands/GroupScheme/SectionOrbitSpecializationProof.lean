import Langlands.GroupScheme.SectionOrbitSpecialization
import Langlands.GroupScheme.SectionOrbitStabilizerProof
import Langlands.GroupScheme.SchemeActionRationalOrbit
import Langlands.GroupScheme.Absolute.FiniteIndexQuotientProperProof
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Pairs of transporters over a smooth parameter space -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G B : GroupScheme (Spec (CommRingCat.of k))} {T Y : Over (Spec (CommRingCat.of k))}

local notation "pt" => Functor.obj (algSpec (CommRingCat.of k)) (op (CommAlgCat.of k k))

/-- Test factorization into a closed subgroup on rational fibres over a dense family. -/
private theorem factor_of_dense (i : B ⟶ G) (hi : IsClosedSubgroup i)
    [Smooth T.hom] (p : Y ⟶ T) [Smooth p.left] (r : Y ⟶ G.X)
    (P : (pt ⟶ T) → Prop)
    (hd : ∀ U : T.left.Opens, (U : Set T.left).Nonempty →
      ∃ a : pt ⟶ T, a.left (IsLocalRing.closedPoint k) ∈ U ∧ P a)
    (hr : ∀ y : pt ⟶ Y, P (y ≫ p) → y ≫ r ∈ (SubgroupFunctor.range i).carrier _) :
    r ∈ (SubgroupFunctor.range i).carrier Y := by
  let : IsClosedImmersion i.hom.hom.left := hi
  let : Smooth Y.hom := by rw [← Over.w p]; infer_instance
  let : IsReduced Y.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ Y.hom
  have hsub : Set.range r.left ⊆ Set.range i.hom.hom.left := by
    rintro _ ⟨y, rfl⟩
    by_contra hy
    let V : Y.left.Opens := ⟨r.left ⁻¹' (Set.range i.hom.hom.left)ᶜ,
      i.hom.hom.left.isClosedEmbedding.isClosed_range.isOpen_compl.preimage r.left.continuous⟩
    let U : T.left.Opens := ⟨p.left '' V, p.left.isOpenMap _ V.2⟩
    obtain ⟨a, ⟨v, hv, hva⟩, ha⟩ := hd U ⟨p.left y, y, hy, rfl⟩
    have hv' : v ∈ Set.range V.ι := by rw [Scheme.Opens.range_ι]; exact hv
    obtain ⟨w, rfl⟩ := hv'
    obtain ⟨z, hz⟩ := exists_rationalPoint_lift_of_mem_range (V.ι ≫ p.left) a.left ⟨w, hva⟩
    let z' : pt ⟶ Y := Over.homMk (z ≫ V.ι) (by
      rw [← Over.w p, ← Category.assoc (z ≫ V.ι), Category.assoc z V.ι, hz, Over.w])
    have he : z' ≫ p = a := by
      apply Over.OverMorphism.ext
      exact (Category.assoc z V.ι p.left).trans hz
    obtain ⟨h, hh⟩ := hr z' (he.symm ▸ ha)
    have hm : V.ι (z (IsLocalRing.closedPoint k)) ∈ V :=
      (z (IsLocalRing.closedPoint k)).property
    exact hm ⟨h.left (IsLocalRing.closedPoint k),
      congrArg (fun f => f.left (IsLocalRing.closedPoint k)) hh⟩
  obtain ⟨l, hl⟩ := FiniteIndexTransfer.exists_lift_of_range_subset i.hom.hom.left r.left hsub
  exact ⟨Over.homMk l (by rw [← Over.w i.hom.hom, ← Category.assoc, hl, Over.w]),
    Over.OverMorphism.ext hl⟩

private theorem smooth_snd {S : Scheme.{u}} {X Z W : Over S} (f : X ⟶ Z) (g : W ⟶ Z)
    (hf : Smooth f.left) : Smooth (pullback.snd f g).left := by
  have hp : IsPullback (pullback.fst f g).left (pullback.snd f g).left f.left g.left :=
    (IsPullback.of_hasPullback f g).map (Over.forget S)
  exact MorphismProperty.of_isPullback (P := @Smooth) hp hf

/-- The invariant determines the section value carried to `y` by the group coordinate. -/
private theorem transporter {S : Scheme.{u}} {H : GroupScheme S} {C Z W : Over S}
    (b : SchemeAction H Z) (χ : Z ⟶ C) (ε : C ⟶ Z)
    (hb : b.hom ≫ χ = snd H.X Z ≫ χ) (hε : ε ≫ χ = 𝟙 C)
    (u : W ⟶ H.X ⊗ C) (y : W ⟶ Z) (hu : u ≫ sectionOrbit b ε = y) :
    b.act (u ≫ fst H.X C) ((y ≫ χ) ≫ ε) = y := by
  rw [← hu, Category.assoc u (sectionOrbit b ε) χ, sectionOrbit_comp b χ ε hb hε,
    Category.assoc, sectionOrbit,
    SchemeAction.naturality]

/-- Specialize containment by factoring the ratio of two transporters through the subgroup. -/
theorem sectionOrbitSpecialization : SectionOrbitSpecializationStatement.{u} := by
  intro k _ _ G B i hi C Z T _ b χ ε x hb hε hs hd
  let f := sectionOrbit b ε
  let p := pullback.snd f x
  let a := pullback.fst f x
  -- Work over the fibre square of the transporter space over T.
  let u := pullback.fst p p ≫ a
  let v := pullback.snd p p ≫ a
  let π := pullback.snd p p ≫ p
  let r := (u ≫ fst G.X C) * (v ≫ fst G.X C)⁻¹
  have hu : u ≫ f = π ≫ x := by
    dsimp only [u, π, a]
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition]
  have hv : v ≫ f = π ≫ x := by
    dsimp only [v, π, a]
    rw [Category.assoc, pullback.condition, Category.assoc]
  have hfix : b.act r (π ≫ x) = π ≫ x := by
    have hl := transporter b χ ε hb hε u _ hu
    have hr := transporter b χ ε hb hε v _ hv
    unfold r
    rw [← hr, ← SchemeAction.act_mul, inv_mul_cancel_right, hl, hr]
  have hp : Smooth p.left := smooth_snd f x hs
  have hp' : Smooth (pullback.snd p p).left := smooth_snd p p hp
  have : Smooth π.left := by unfold π; rw [Over.comp_left]; infer_instance
  have hr : r ∈ (SubgroupFunctor.range i).carrier _ := by
    refine factor_of_dense i hi π r (fun y => ∀ g : _ ⟶ G.X,
      b.act g (y ≫ x) = y ≫ x → g ∈ (SubgroupFunctor.range i).carrier _) hd ?_
    intro y hy
    apply hy
    rw [Category.assoc, ← SchemeAction.naturality, hfix]
  intro W t q hq g hg
  have lift_point (z : W ⟶ G.X) (hz : b.act z (((t ≫ x) ≫ χ) ≫ ε) = t ≫ x) :
      ∃ d : W ⟶ pullback f x, d ≫ p = t ∧ d ≫ a ≫ fst G.X C = z := by
    have he : lift z ((t ≫ x) ≫ χ) ≫ f = t ≫ x := by
      rw [show f = sectionOrbit b ε by rfl, sectionOrbit, SchemeAction.naturality,
        lift_fst, lift_snd_assoc, Category.assoc, Category.assoc]
      simpa only [Category.assoc] using hz
    exact ⟨pullback.lift _ _ he, pullback.lift_snd _ _ _, by
      rw [← Category.assoc, pullback.lift_fst, lift_fst]⟩
  -- Every stabilizer element is the ratio of the transporters gq and q.
  obtain ⟨d, hd₁, hd₂⟩ := lift_point (g * q) (by rw [SchemeAction.act_mul, hq, hg])
  obtain ⟨e, he₁, he₂⟩ := lift_point q hq
  let w := pullback.lift d e (hd₁.trans he₁.symm)
  have hw : w ≫ r = g := by
    dsimp only [w, r, u, v]
    rw [MonObj.comp_mul, GrpObj.comp_inv, Category.assoc, Category.assoc,
      pullback.lift_fst_assoc, pullback.lift_snd_assoc, hd₂, he₂, mul_inv_cancel_right]
  rw [← hw]
  exact (SubgroupFunctor.range i).comp_mem w hr

end Langlands.GroupScheme.ActionStabilizer

#check @Langlands.GroupScheme.ActionStabilizer.sectionOrbitSpecialization
#print axioms Langlands.GroupScheme.ActionStabilizer.sectionOrbitSpecialization
