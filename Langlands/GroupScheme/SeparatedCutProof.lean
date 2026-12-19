import Langlands.GroupScheme.SeparatedCut
import Langlands.AlgebraicGeometry.StableSeparatedOpenProof
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.GroupScheme.Absolute.FiniteIndexQuotientProperProof

/-! # Equivariance of the canonical separated open and its reduced complement -/

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.SchemeAction

universe u

variable {S : Scheme.{u}} {G : GroupScheme S} {X : Over S} (a : SchemeAction G X)

/-- The action and the first projection present the product as a base change of `X`. -/
theorem isPullback_action_fst :
    IsPullback a.hom.left (fst G.X X).left X.hom G.X.hom := by
  let e : G.X ⊗ X ≅ G.X ⊗ X :=
    { hom := lift (fst _ _) (a.act (fst _ _) (snd _ _))
      inv := lift (fst _ _) (a.act (fst _ _)⁻¹ (snd _ _))
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · rw [Category.assoc, lift_snd, a.naturality, GrpObj.comp_inv, lift_fst, lift_snd,
              ← a.act_mul, inv_mul_cancel, a.act_one, Category.id_comp]
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · rw [Category.assoc, lift_snd, a.naturality, lift_fst, lift_snd, ← a.act_mul,
              mul_inv_cancel, a.act_one, Category.id_comp] }
  apply IsPullback.flip
  refine IsPullback.of_iso_pullback ⟨(Over.w _).trans (Over.w _).symm⟩
    ((Over.forget S).mapIso e) ?_ ?_
  · have h : e.hom ≫ fst G.X X = fst G.X X := lift_fst _ _
    exact congrArg (fun f => f.left) h
  · have h : e.hom ≫ snd G.X X = a.hom := by
      dsimp only [e]
      rw [lift_snd, act, lift_fst_snd, Category.id_comp]
    exact congrArg (fun f => f.left) h

/-- Invariance follows from the two presentations of the same base change over `G`. -/
theorem isInvariantOpen_stableSeparatedOpen [UniversallyOpen G.X.hom] :
    a.IsInvariantOpen (stableSeparatedOpen X.hom) := by
  have hp : IsPullback (snd G.X X).left (fst G.X X).left X.hom G.X.hom :=
    (IsPullback.of_hasPullback G.X.hom X.hom).flip
  exact (stableSeparatedOpen_eq_preimage a.isPullback_action_fst).symm.trans
    (stableSeparatedOpen_eq_preimage hp)

/-- A reduced locally Noetherian closed complement of an invariant open inherits the
smooth group's action, and its inclusion is equivariant on all test schemes. -/
theorem exists_action_on_reduced_compl [Smooth G.X.hom] {U : X.left.Opens}
    (hU : a.IsInvariantOpen U) {Z : Over S} (i : Z ⟶ X)
    [IsReduced Z.left] [IsLocallyNoetherian Z.left] [IsClosedImmersion i.left]
    (hi : Set.range i.left = (U : Set X.left)ᶜ) :
    ∃ b : SchemeAction G Z, ∀ (T : Over S) (g : T ⟶ G.X) (z : T ⟶ Z),
      b.act g z ≫ i = a.act g (z ≫ i) := by
  have : GeometricallyReduced G.X.hom :=
    SmoothReducedProof.geometricallyReduced_of_smooth G.X.hom
  have : IsReduced (G.X ⊗ Z).left :=
    inferInstanceAs (IsReduced (Limits.pullback G.X.hom Z.hom))
  let m := a.act (fst G.X Z) (snd G.X Z ≫ i)
  have hm : Set.range m.left ⊆ Set.range i.left := by
    rw [hi]
    rintro _ ⟨w, rfl⟩
    apply mt (hU.mem_act_iff (fst G.X Z) (snd G.X Z ≫ i) w).mp
    have hw : (snd G.X Z ≫ i).left w ∈ Set.range i.left := ⟨(snd G.X Z).left w, rfl⟩
    rw [hi] at hw
    exact hw
  obtain ⟨l, hl⟩ := FiniteIndexTransfer.exists_lift_of_range_subset i.left m.left hm
  let f : G.X ⊗ Z ⟶ Z := Over.homMk l (by
    rw [← Over.w i, ← Category.assoc, hl, Over.w])
  have hf : f ≫ i = m := Over.OverMorphism.ext hl
  have equiv : ∀ {T : Over S} (g : T ⟶ G.X) (z : T ⟶ Z),
      (lift g z ≫ f) ≫ i = a.act g (z ≫ i) := by
    intro T g z
    rw [Category.assoc, hf]
    dsimp only [m]
    rw [a.naturality, lift_fst, lift_snd_assoc]
  have : Mono i := Over.mono_of_mono_left i
  refine ⟨schemeActionOfPointLaws (H := G) f ?_ ?_, fun _ g z => equiv g z⟩
  · intro T z
    apply (cancel_mono i).mp
    rw [equiv, a.act_one]
  · intro T g g' z
    apply (cancel_mono i).mp
    rw [equiv, equiv, equiv, a.act_mul]

/-- The canonical separated cut is equivariant over any field. -/
theorem separatedCut : SeparatedCutStatement.{u} := by
  intro k _ G X _ _ a U
  have hU : a.IsInvariantOpen U := a.isInvariantOpen_stableSeparatedOpen
  refine ⟨hU, ?_⟩
  intro _ Z i _ _ hi
  have : LocallyOfFiniteType Z.hom := by
    rw [← Over.w i]
    infer_instance
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  exact a.exists_action_on_reduced_compl hU i hi

end Langlands.GroupScheme.SchemeAction
