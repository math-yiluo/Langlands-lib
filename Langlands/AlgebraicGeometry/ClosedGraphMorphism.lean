import Langlands.AlgebraicGeometry.RationalPointFiniteIso
import Langlands.AlgebraicGeometry.ReducedSubscheme
import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeProducts
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # Morphisms with Zariski-closed graphs on rational points -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.AlgebraicGeometry

open PointTopology

variable {K : Type u} [Field K] [IsAlgClosed K]

omit [IsAlgClosed K] in
/-- A morphism from the spectrum of a field is quasi-compact. -/
theorem quasiCompact_of_rationalPoint {T : Scheme.{u}} (q : Spec (CommRingCat.of K) ⟶ T) :
    QuasiCompact q :=
  have : Subsingleton (Spec (CommRingCat.of K)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  quasiCompact_iff_forall_isAffineOpen.mpr fun _ _ =>
    Set.subsingleton_of_subsingleton.isCompact

/-- **Closed graph theorem on rational points.** Let `X` be smooth and `Y` proper over an
algebraically closed field `K` of characteristic zero, and let `f` be a map from the rational
points of `X` to those of `Y`. If the rational points of `X × Y` lying in some closed subset `C`
of `X × Y` are exactly the points `(p, f p)`, then `f` is induced by a morphism `X ⟶ Y`. -/
theorem exists_hom_of_isClosed_graph [CharZero K] {X Y : Over (Spec (CommRingCat.of K))}
    [Smooth X.hom] [IsProper Y.hom] (f : RationalPoint K X → RationalPoint K Y)
    (C : Set (X ⊗ Y).left) (hC : IsClosed C)
    (hCf : ∀ q : RationalPoint K (X ⊗ Y),
      q.left (IsLocalRing.closedPoint K) ∈ C ↔ ∃ p, q = lift p (f p)) :
    ∃ g : X ⟶ Y, ∀ p : RationalPoint K X, p ≫ g = f p := by
  classical
  let T := X ⊗ Y
  let Cl : TopologicalSpace.Closeds T.left := ⟨C, hC⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Cl
  let ι := I.subschemeι
  have hrange : Set.range ι = C := ReducedSubscheme.range_subschemeι_vanishingIdeal Cl
  let Zo : Over (Spec (CommRingCat.of K)) := Over.mk (ι ≫ T.hom)
  let ιo : Zo ⟶ T := Over.homMk ι rfl
  let πo : Zo ⟶ X := ιo ≫ fst X Y
  have : IsReduced Zo.left := ReducedSubscheme.isReduced_vanishingIdeal_subscheme Cl
  -- rational points of `T` lying in `C` lift to the reduced subscheme
  have hlift : ∀ q : RationalPoint K T, q.left (IsLocalRing.closedPoint K) ∈ C →
      ∃ z : RationalPoint K Zo, z ≫ ιo = q := by
    intro q hq
    have : QuasiCompact q.left := quasiCompact_of_rationalPoint q.left
    have : Subsingleton (Over.mk (𝟙 (Spec (CommRingCat.of K)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum K))
    have : IsReduced (Over.mk (𝟙 (Spec (CommRingCat.of K)))).left :=
      inferInstanceAs (IsReduced (Spec (CommRingCat.of K)))
    have hr : Set.range q.left ⊆ (Cl : Set T.left) := by
      rintro _ ⟨y, rfl⟩
      rwa [Subsingleton.elim y (IsLocalRing.closedPoint K)]
    obtain ⟨l, hl⟩ := ReducedSubscheme.exists_lift_vanishingIdeal q.left Cl hr
    refine ⟨Over.homMk l ?_, Over.OverMorphism.ext hl⟩
    change l ≫ ι ≫ T.hom = 𝟙 _
    rw [← Category.assoc, hl]
    exact Over.w q
  have hmemC : ∀ z : RationalPoint K Zo, (z ≫ ιo).left (IsLocalRing.closedPoint K) ∈ C := by
    intro z
    rw [← hrange]
    exact ⟨_, rfl⟩
  have hfst : ∀ (z : RationalPoint K Zo) (p : RationalPoint K X),
      z ≫ ιo = lift p (f p) → z ≫ πo = p := by
    intro z p h
    change z ≫ ιo ≫ fst X Y = p
    rw [← Category.assoc, h, lift_fst]
  have hbij : Function.Bijective fun z : RationalPoint K Zo => z ≫ πo := by
    constructor
    · intro z z' h
      obtain ⟨p, hp⟩ := (hCf (z ≫ ιo)).mp (hmemC z)
      obtain ⟨p', hp'⟩ := (hCf (z' ≫ ιo)).mp (hmemC z')
      have hpp : p = p' := ((hfst z p hp).symm.trans h).trans (hfst z' p' hp')
      have h2 : z ≫ ιo = z' ≫ ιo := by rw [hp, hp', hpp]
      apply Over.OverMorphism.ext
      exact (cancel_mono ι).mp (congrArg (fun r => r.left) h2)
    · intro p
      obtain ⟨z, hz⟩ := hlift (lift p (f p)) ((hCf _).mpr ⟨p, rfl⟩)
      exact ⟨z, hfst z p hz⟩
  -- the projection from the reduced subscheme to `X` is finite
  have hp : IsPullback (fst X Y).left (snd X Y).left X.hom Y.hom :=
    Over.isPullback_of_binaryFan_isLimit
      (BinaryFan.mk (fst X Y) (snd X Y)) (tensorProductIsBinaryProduct X Y)
  have : IsProper (fst X Y).left :=
    MorphismProperty.of_isPullback (P := @IsProper) hp.flip ‹IsProper Y.hom›
  have : IsProper πo.left := inferInstanceAs (IsProper (ι ≫ (fst X Y).left))
  have : LocallyQuasiFinite πo.left := locallyQuasiFinite_of_injective_rationalPoints πo hbij.1
  have : IsFinite πo.left := IsFinite.of_isProper_of_locallyQuasiFinite πo.left
  have : IsIso πo.left := isIso_of_isFinite_of_bijective_rationalPoints πo hbij
  -- the morphism
  let gl : X.left ⟶ Y.left := inv πo.left ≫ ι ≫ (snd X Y).left
  have hgw : gl ≫ Y.hom = X.hom := by
    simp only [gl, Category.assoc, Over.w (snd X Y)]
    rw [IsIso.inv_comp_eq]
    change ι ≫ T.hom = (ι ≫ (fst X Y).left) ≫ X.hom
    rw [Category.assoc, Over.w (fst X Y)]
  have hπg : πo ≫ Over.homMk gl hgw = ιo ≫ snd X Y := by
    apply Over.OverMorphism.ext
    change πo.left ≫ inv πo.left ≫ ι ≫ (snd X Y).left = ι ≫ (snd X Y).left
    rw [IsIso.hom_inv_id_assoc]
  refine ⟨Over.homMk gl hgw, fun p => ?_⟩
  obtain ⟨z, hz⟩ := hbij.2 p
  have hz' : z ≫ πo = p := hz
  obtain ⟨p', hp'⟩ := (hCf (z ≫ ιo)).mp (hmemC z)
  have hpp : p = p' := hz'.symm.trans (hfst z p' hp')
  calc p ≫ Over.homMk gl hgw = (z ≫ πo) ≫ Over.homMk gl hgw := by rw [hz']
    _ = z ≫ ιo ≫ snd X Y := by rw [Category.assoc, hπg]
    _ = lift p' (f p') ≫ snd X Y := by rw [← Category.assoc, hp']
    _ = f p' := lift_snd _ _
    _ = f p := by rw [hpp]

/-- The morphism `X ⟶ Y` induced by a map of rational points whose graph is the set of rational
points of a closed subset of `X × Y` (`exists_hom_of_isClosed_graph`). -/
noncomputable def homOfIsClosedGraph [CharZero K] {X Y : Over (Spec (CommRingCat.of K))}
    [Smooth X.hom] [IsProper Y.hom] (f : RationalPoint K X → RationalPoint K Y)
    (C : Set (X ⊗ Y).left) (hC : IsClosed C)
    (hCf : ∀ q : RationalPoint K (X ⊗ Y),
      q.left (IsLocalRing.closedPoint K) ∈ C ↔ ∃ p, q = lift p (f p)) : X ⟶ Y :=
  (exists_hom_of_isClosed_graph f C hC hCf).choose

/-- `homOfIsClosedGraph` induces the given map on rational points. -/
theorem comp_homOfIsClosedGraph [CharZero K] {X Y : Over (Spec (CommRingCat.of K))}
    [Smooth X.hom] [IsProper Y.hom] (f : RationalPoint K X → RationalPoint K Y)
    (C : Set (X ⊗ Y).left) (hC : IsClosed C)
    (hCf : ∀ q : RationalPoint K (X ⊗ Y),
      q.left (IsLocalRing.closedPoint K) ∈ C ↔ ∃ p, q = lift p (f p))
    (p : RationalPoint K X) : p ≫ homOfIsClosedGraph f C hC hCf = f p :=
  (exists_hom_of_isClosed_graph f C hC hCf).choose_spec p

end Langlands.AlgebraicGeometry
