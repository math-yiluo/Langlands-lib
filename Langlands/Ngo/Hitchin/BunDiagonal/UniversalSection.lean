import Langlands.Ngo.Hitchin.BunDiagonal.Parameters

/-! # The universal section over an affine base -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1300000

namespace Langlands.Ngo.Hitchin.BunDiagonal

variable {k C D : Type u} [Field k] [CommRing C] [Algebra k C] [CommRing D] [Algebra k D]
  {X T : Over (Spec (.of k))} [IsAffine T.left] {Y : Over (curve X T).left}
  [IsAffineHom Y.hom] [LocallyOfFinitePresentation Y.hom]
  {S : Over T.left} [IsAffine S.left] (P : Test T S C)
  {U : X.left.Opens} {d : Coord T ⊤ →ₐ[k] D}

abbrev Test.value (s : Parameter (curve X T) Y S) (hu : IsAffineOpen U) :=
  Grid.read ((P.change X).toX_eq (Y := Y) (s := s.left) (Over.w s)) hu

omit [IsAffine T.left] [IsAffineHom Y.hom] [LocallyOfFinitePresentation Y.hom] in
private lemma read_of_comp {G : Grid X (Coord T ⊤)} {H : Grid X D} {K : Grid X C}
    {Z : Over G.Z} {s : H.Z ⟶ Z.left} {t : K.Z ⟶ Z.left} (e : s ≫ G.toX Z = H.g)
    (et : t ≫ G.toX Z = K.g) {φ : D →ₐ[k] C} (a : Grid.Change K H φ)
    (h : t = a.u ≫ s) (hu : IsAffineOpen U) (b : SectionsOver (G.toX Z) U) :
    Grid.read et hu b = push (Coord X U) φ (Grid.read e hu b) := by
  subst t
  exact Grid.read_change e a hu b

omit [IsAffineHom Y.hom] [LocallyOfFinitePresentation Y.hom] in
lemma Test.specialize (t : Parameter (curve X T) Y (realize T d)) (f : S ⟶ realize T d)
    {φ : D →ₐ[k] C} (h : CommRingCat.ofHom φ.toRingHom ≫ P.e.hom =
      (specTest T d).e.hom ≫ f.left.appTop)
    (hu : IsAffineOpen U) (b : SectionsOver ((mainGrid X T).toX Y) U) :
    P.value ((Over.pullback (curve X T).hom).map f ≫ t) hu b =
      push (Coord X U) φ ((specTest T d).value t hu b) :=
  read_of_comp (G := mainGrid X T) (H := (specTest T d).grid X) (K := P.grid X) (Z := Y)
    (((specTest T d).change X).toX_eq (Y := Y) (s := t.left) (Over.w t))
    ((P.change X).toX_eq (Y := Y) (s := ((Over.pullback (curve X T).hom).map f ≫ t).left)
      (Over.w ((Over.pullback (curve X T).hom).map f ≫ t))) (P.map X d f h)
      (Over.comp_left _ _ _ ((Over.pullback (curve X T).hom).map f) t) hu b

variable (A : Charts X)

omit [LocallyOfFinitePresentation Y.hom] in
lemma Test.ext_section (s t : Parameter (curve X T) Y S)
    (h : ∀ i b, P.value s (A.affine i) b = P.value t (A.affine i) b) : s = t := by
  exact Over.OverMorphism.ext (Grid.read_ext A
    ((P.change X).toX_eq (Y := Y) (s := s.left) (Over.w s))
    ((P.change X).toX_eq (Y := Y) (s := t.left) (Over.w t)) h)

omit [IsAffine S.left] in
include P in
lemma Test.ext_parameter {f g : S ⟶ realize T d} {φ : D →ₐ[k] C}
    (h : CommRingCat.ofHom φ.toRingHom ≫ P.e.hom = (specTest T d).e.hom ≫ f.left.appTop)
    (l : CommRingCat.ofHom φ.toRingHom ≫ P.e.hom = (specTest T d).e.hom ≫ g.left.appTop) : f = g :=
  Over.OverMorphism.ext (ext_of_isAffine ((cancel_epi (specTest T d).e.hom).mp (h.symm.trans l)))

variable [X.left.IsSeparated]

include P in
lemma Test.assemble (p : ∀ i, ((mainGrid X T).charts Y A i).Point P.c)
    (h : ((mainGrid X T).overlaps Y A).Matches p) :
    ∃ s : Parameter (curve X T) Y S, ∀ i b, P.value s (A.affine i) b = (p i).val b := by
  obtain ⟨s, e, he⟩ := Grid.Change.glue A (P.change X) p h
  exact ⟨Over.homMk s e, he⟩

variable (M : ∀ i, ((mainGrid X T).charts Y A i).B → Submodule k (Coord X (A.U i)))
  (B : ChartRing.Universal ((mainGrid X T).charts Y A) M
    (fun p => ((mainGrid X T).overlaps Y A).Matches p))

private lemma injectivity (t : Parameter (curve X T) Y (realize T B.d))
    (ht : ∀ i b, (specTest T B.d).value t (A.affine i) b = (B.point i).val b) :
    Function.Injective (fun f : S ⟶ realize T B.d => (Over.pullback (curve X T).hom).map f ≫ t) := by
  intro f g h
  let Q := standard T S
  obtain ⟨φ, hφ, eφ⟩ := Q.pull B.d f
  obtain ⟨ψ, hψ, eψ⟩ := Q.pull B.d g
  have he : φ = ψ := by
    apply B.unique _ _ (hφ.trans hψ.symm)
    intro i b
    exact ((congrArg (push _ φ) (ht i b).symm).trans (Q.specialize t f eφ (A.affine i) b).symm).trans
      ((congrArg (fun s => Q.value s (A.affine i) b) h).trans
        ((Q.specialize t g eψ (A.affine i) b).trans (congrArg (push _ ψ) (ht i b))))
  subst ψ
  exact Q.ext_parameter eφ eψ

private lemma surjectivity (t : Parameter (curve X T) Y (realize T B.d))
    (ht : ∀ i b, (specTest T B.d).value t (A.affine i) b = (B.point i).val b)
    (hm : ∀ i b (q : Projection ((mainGrid X T).toX Y)), q.get _ (A.affine i) b ∈ M i b) :
    Function.Surjective (fun f : S ⟶ realize T B.d => (Over.pullback (curve X T).hom).map f ≫ t) := by
  intro s
  let Q := standard T S
  let a := Q.change X
  have es : s.left ≫ Y.hom = a.u := Over.w s
  let p : ∀ i, ((mainGrid X T).charts Y A i).Point Q.c := fun i => a.point es (A.affine i)
  obtain ⟨φ, hφ, h⟩ := B.classify Q.c p (a.compatible A es)
    (fun i b l => hm i b (Grid.projection (a.toX_eq es) l))
  obtain ⟨f, e⟩ := Q.lift B.d φ hφ
  refine ⟨f, Q.ext_section A _ s ?_⟩
  intro i b
  exact (Q.specialize t f e (A.affine i) b).trans
    ((congrArg (push _ φ) (ht i b)).trans (h i b))

variable (X T Y) [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]

omit [X.left.IsSeparated] in
theorem universal_section :
    ∃ (I : Over T.left) (t : Parameter (curve X T) Y I),
      IsAffineHom I.hom ∧ LocallyOfFinitePresentation I.hom ∧
      ∀ S : Over T.left, IsAffine S.left → Function.Bijective
        (fun f : S ⟶ I => (Over.pullback (curve X T).hom).map f ≫ t) := by
  have : X.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from X.hom]
    infer_instance
  obtain ⟨A⟩ := charts_nonempty X
  let G := mainGrid X T
  have hg : IsAffineHom G.g :=
    isAffineHom_isStableUnderBaseChange.of_isPullback G.pb inferInstance
  have : IsAffineHom (G.toX Y) := MorphismProperty.comp_mem (@IsAffineHom) Y.hom G.g
    ‹IsAffineHom Y.hom› hg
  choose M hM hm using fun (i : A.I) (b : SectionsOver (G.toX Y) (A.U i)) =>
    Charts.uniform_bound (G.toX Y) A i b
  obtain ⟨B, hB⟩ := ChartRing.Overlaps.universal_matching (G.overlaps Y A) M hM
  obtain ⟨t, ht⟩ := (specTest T B.d).assemble A (Y := Y) B.point hB
  refine ⟨realize T B.d, t, ?_, realize_fp T B.d B.fp, fun S hS =>
    ⟨injectivity A M B t ht, surjectivity A M B t ht hm⟩⟩
  infer_instance

end Langlands.Ngo.Hitchin.BunDiagonal
