import Langlands.GroupScheme.ConnectedTorsionTriviality
import Langlands.GroupScheme.SchematicHomEquality
import Langlands.Endoscopy.Weighted.CurvePowerBounds

/-! # Rigidity of a marked point with bounded generic character powers -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Weighted.CurvePowerBounds

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X]
  [Smooth G.X.hom] [IsSeparated G.X.hom]

/-- The unit can be tested along any nonempty marking of a connected test scheme.
This is the clopen argument of `eq_one_of_pow_eq_one_of_connected_test`. -/
theorem eq_one_of_marked_torsion {m : ℕ} (hm : IsUnit (m : Γ(S, ⊤)))
    {T W : Over S} [ConnectedSpace T.left] [Nonempty W.left]
    (y : T ⟶ G.X) (hy : y ^ m = 1) (a : W ⟶ T) (ha : a ≫ y = 1) : y = 1 := by
  let E := torsion G (m : ℤ)
  let incl := (torsionι G (m : ℤ)).hom.hom
  have : Etale E.X.hom := torsion_etale_of_smooth G m hm
  have hsE : η[E.X].left ≫ E.X.hom = 𝟙 S := (Over.w η[E.X]).trans rfl
  have : IsOpenImmersion η[E.X].left := isOpenImmersion_of_etale_section E.X.hom _ hsE
  have : IsSeparated E.X.hom := by
    rw [← Over.w incl]
    infer_instance
  have : IsClosedImmersion η[E.X].left := by
    have : IsClosedImmersion (η[E.X].left ≫ E.X.hom) := by
      rw [hsE]
      exact MorphismProperty.id_mem @IsClosedImmersion _
    exact IsClosedImmersion.of_comp η[E.X].left E.X.hom
  obtain ⟨σ, hσ⟩ := (exists_torsion_lift_iff_pow G m y).mpr hy
  have haσ : a ≫ σ = 1 := by
    apply (cancel_mono incl).mp
    rw [Category.assoc, hσ, ha, MonObj.one_comp]
  let U : Set E.X.left := Set.range η[E.X].left
  have hU : IsClopen (σ.left ⁻¹' U) :=
    ⟨η[E.X].left.isClosedEmbedding.isClosed_range.preimage σ.left.continuous,
      η[E.X].left.isOpenEmbedding.isOpen_range.preimage σ.left.continuous⟩
  obtain ⟨w⟩ : Nonempty W.left := inferInstance
  have hmem : a.left w ∈ σ.left ⁻¹' U := by
    change σ.left (a.left w) ∈ U
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, haσ, Hom.one_def]
    exact ⟨_, rfl⟩
  have huniv := hU.eq_univ ⟨_, hmem⟩
  have hσ1 : σ = 1 := by
    apply eq_one_of_range_subset_unit
    rintro _ ⟨p, rfl⟩
    have hp : p ∈ σ.left ⁻¹' U := by
      rw [huniv]
      trivial
    exact hp
  rw [← hσ, hσ1, MonObj.one_comp]
/-- A map on a family of frames is unchanged under replacement of a frame
by another over the same point. -/
def FrameInvariant {R : Scheme.{u}} (b : R ⟶ S) {T : Over R} {A : Over S}
    (y : (Over.map b).obj T ⟶ A) : Prop :=
  ∀ {Z : Over R} (p q : Z ⟶ T), (Over.map b).map p ≫ y = (Over.map b).map q ≫ y

omit [Smooth G.X.hom] in
/-- An invariant point on a flat family is detected on one lift of a schematically
dense test. In particular the lift itself need not have dense image. -/
theorem eq_one_of_invariant {R : Scheme.{u}} {b : R ⟶ S} {T D : Over R}
    [Flat T.hom] [IsSchemeTheoreticallyDominant D.hom] [QuasiCompact D.hom]
    (y : (Over.map b).obj T ⟶ G.X)
    (hi : FrameInvariant b y)
    (f : D ⟶ T) (hf : (Over.map b).map f ≫ y = 1) : y = 1 := by
  let Z := Over.mk (pullback.fst T.hom D.hom ≫ T.hom)
  let p : Z ⟶ T := Over.homMk (pullback.fst T.hom D.hom) rfl
  let q : Z ⟶ D := Over.homMk (pullback.snd T.hom D.hom) pullback.condition.symm
  have h : (Over.map b).map p ≫ y = (Over.map b).map p ≫ 1 := by
    rw [hi p (q ≫ f), Functor.map_comp, Category.assoc, hf, MonObj.comp_one, MonObj.comp_one]
  exact SchematicHomEquality.over_hom_ext y 1 (pullback.fst T.hom D.hom)
    (congrArg CommaMorphism.left h)

/-- A marked point invariant under changes of frame is trivial if its values on a
single generic frame have bounded character powers over a curve field. -/
theorem eq_one_of_marked_bounded {k L : Type u} [Field k] [Finite k] [Field L] [Algebra k L]
    (ιk : k →+* Γ(S, ⊤)) (hd : Algebra.trdeg k L ≤ 1)
    {R : Scheme.{u}} {b : R ⟶ S} {T W D : Over R}
    [Flat T.hom] [ConnectedSpace T.left] [Nonempty W.left]
    [IsSchemeTheoreticallyDominant D.hom] [QuasiCompact D.hom]
    (y : (Over.map b).obj T ⟶ G.X)
    (hi : FrameInvariant b y)
    (a : W ⟶ T) (ha : (Over.map b).map a ≫ y = 1)
    (f : D ⟶ T) {I : Type*} [Finite I] (χ : ((Over.map b).obj D ⟶ G.X) →* (I → Lˣ))
    (hχ : Function.Injective χ) (hb : ∀ i, BoundedPowers k (χ ((Over.map b).map f ≫ y) i : L)) :
    y = 1 := by
  obtain ⟨m, hm, he⟩ := exists_exponent χ hχ hb hd
  have hu : IsUnit (m : Γ(S, ⊤)) := by simpa only [map_natCast] using hm.map ιk
  have : ConnectedSpace ((Over.map b).obj T).left := inferInstanceAs (ConnectedSpace T.left)
  have : Nonempty ((Over.map b).obj W).left := inferInstanceAs (Nonempty W.left)
  refine eq_one_of_marked_torsion G hu y ?_ ((Over.map b).map a) ha
  refine eq_one_of_invariant G (y ^ m) ?_ f ?_
  · intro Z p q
    rw [MonObj.comp_pow, MonObj.comp_pow, hi p q]
  · rw [MonObj.comp_pow, he]

end Langlands.Endoscopy.Weighted.CurvePowerBounds
