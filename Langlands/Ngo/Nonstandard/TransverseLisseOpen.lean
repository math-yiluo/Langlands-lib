import Langlands.Ngo.Nonstandard.DenseTransverse
import Langlands.Ngo.Nonstandard.ColumnStratum
import Langlands.Ngo.Nonstandard.PointwiseDefectComparison

/-! # Simultaneous lissity on transverse parameters -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z v' w' z' g c g' c'
open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Nonstandard.CameralChartData
open Geometry.Perverse Support Hitchin Hitchin.JetFlat Counting

attribute [local instance 30000] adicDerived
attribute [local instance] finiteI characters cocharacters group

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type u} [Field K] [Fintype K]
  {Z : Over (sp K)} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]

private theorem shrink_lisse {Y : Scheme.{u}} {U V : Y.Opens} (h : U ≤ V) {C : Db ℓ Y}
    (hl : LisseCohomology ℓ ((pull ℓ V.ι).obj C)) :
    LisseCohomology ℓ ((pull ℓ U.ι).obj C) := by
  intro q
  let a := Y.homOfLE h
  have ha : a ≫ V.ι = U.ι := Y.homOfLE_ι h
  have hp := ProEtale.IsLocallyFree.upperStar (Profinite.padicAlgClRingObj ℓ) a (hl q)
  refine hp.of_iso (pullOrdinaryIso ℓ a _ q ≪≫ (columnPullPair a V.ι C q).symm ≪≫ ?_)
  rw [ha]

variable {k : Type u} [Field k] {X : Over (sp k)} [SmoothOfRelativeDimension 1 X.hom]
  (H : CameralChartData.{u,v,w,z} X) (H' : CameralChartData.{u,v',w',z'} X)

section
variable [Finite k] [IsProper X.hom] [GeometricallyConnected X.hom]

/-- A single nonempty affine smooth open where both families have simple
geometric discriminants and both complexes have lisse cohomology. -/
theorem lisseTransverseThreshold :
    ∃ m : ℤ, ∀ D : LineBundle X.left, m ≤ Curve.degree X D →
      ∀ {A A' : Type u} [CommRing A] [CommRing A'] [IsLocallyNoetherian (sp A)]
        [IsLocallyNoetherian (sp A')] {s : sp A ⟶ sp k} {s' : sp A' ⟶ sp k}
        (e : (schemeYoneda (sp k)).obj (Over.mk s) ≅ base X (H.E.twistedBase D))
        (e' : (schemeYoneda (sp k)).obj (Over.mk s') ≅ base X (H'.E.twistedBase D))
        {ℓ : ℕ} [Fact ℓ.Prime] {K : Type u} [Field K] [Fintype K] (Z : Over (sp K))
        [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [AlgebraicGeometry.IsReduced Z.left]
        [IrreducibleSpace Z.left] (π : Z.left ⟶ sp A) (π' : Z.left ⟶ sp A')
        [Flat π] [Flat π'] (C F : Db ℓ Z.left),
        ∃ (U : Z.left.Opens) (d : ℕ), IsAffineOpen U ∧ IrreducibleSpace U.toScheme ∧
          SmoothOfRelativeDimension d (U.ι ≫ Z.hom) ∧
          LisseCohomology ℓ ((pull ℓ U.ι).obj C) ∧ LisseCohomology ℓ ((pull ℓ U.ι).obj F) ∧
          H.SimpleOn e (U.ι ≫ π) ∧ H'.SimpleOn e' (U.ι ≫ π') := by
  obtain ⟨m, hm⟩ := H.affineTransverseThreshold
  obtain ⟨m', hm'⟩ := H'.affineTransverseThreshold
  refine ⟨max m m', ?_⟩
  intro D hD A A' _ _ _ _ s s' e e' ℓ _ K _ _ Z _ _ _ _ π π' _ _ C F
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  have : CompactSpace Z.left := QuasiCompact.compactSpace_of_compactSpace Z.hom
  have : IsNoetherian Z.left := ⟨⟩
  obtain ⟨V, d, _, hi, hs, hl⟩ := genericLissity K ℓ Z.left Z.hom C
  obtain ⟨W, hw, hn, _, hf⟩ := exists_affine_lisse ℓ F V (isIrreducible_iff_irreducibleSpace.mpr hi).nonempty
  obtain ⟨T, ht, _, hir, right⟩ := hm' D (by omega) e' π' W hn
  have hne : (T : Set Z.left).Nonempty := by
    obtain ⟨t⟩ := (inferInstance : Nonempty T.toScheme)
    exact ⟨t.val, t.property⟩
  obtain ⟨U, hu, ha, hi', left⟩ := hm D (by omega) e π T hne
  have hUV := hu.trans (ht.trans hw)
  refine ⟨U, d, ha, hi', ?_, shrink_lisse hUV hl, shrink_lisse (hu.trans ht) hf, left, ?_⟩
  · simpa only [zero_add, Scheme.homOfLE_ι_assoc] using
      (inferInstance : SmoothOfRelativeDimension (0 + d) (Z.left.homOfLE hUV ≫ V.ι ≫ Z.hom))
  · have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
    rw [simpleOn_iff] at right ⊢
    rintro _ ⟨x, rfl⟩
    exact right ⟨⟨x.val, hu x.property⟩, rfl⟩

end

variable {D : LineBundle X.left} {A : Type u} [CommRing A] {s : sp A ⟶ sp k}
    (e : (schemeYoneda (sp k)).obj (Over.mk s) ≅ base X (H.E.twistedBase D))

/-- The geometric condition at the lift used to compute the lisse stalk. -/
def SimpleAtLift {Y : Scheme.{u}} (p : Y ⟶ sp K) (π : Y ⟶ sp A) (y : Y.finitePoints) : Prop :=
  let b := finitePointLift p y ≫ π
  ∀ x : sp (AlgebraicClosure K) ⟶ X.left, x ≫ X.hom = b ≫ s →
    H.SimpleAt (pointSection e b rfl) x

variable [Fact (ringChar K ≠ ℓ)]

/-- Realize the two lisse stalks as torsor invariants with isogenous neutral
components at points where the two geometric sections are simple. -/
def HasSimpleTorsors {A' : Type u} [CommRing A'] {s' : sp A' ⟶ sp k}
    (e' : (schemeYoneda (sp k)).obj (Over.mk s') ≅ base X (H'.E.twistedBase D))
    (π : Z.left ⟶ sp A) (π' : Z.left ⟶ sp A') (C F : Db ℓ Z.left) : Prop :=
  ∀ (U : Z.left.Opens) [IsAffine U.toScheme] [IrreducibleSpace U.toScheme] (d : ℕ)
    [SmoothOfRelativeDimension d (U.ι ≫ Z.hom)]
    (lc : LisseCohomology ℓ ((pull ℓ U.ι).obj C)) (lf : LisseCohomology ℓ ((pull ℓ U.ι).obj F)),
    letI : Smooth (U.ι ≫ Z.hom) := SmoothOfRelativeDimension.smooth d _
    letI : QuasiCompact (U.ι ≫ Z.hom) :=
      HasAffineProperty.iff_of_isAffine.mpr (inferInstanceAs (CompactSpace U.toScheme))
    ∀ y, H.SimpleAtLift e (U.ι ≫ Z.hom) (U.ι ≫ π) y → H'.SimpleAtLift e' (U.ι ≫ Z.hom) (U.ι ≫ π') y →
      TransverseAt (U.ι ≫ Z.hom) y (smoothMonodromy (U.ι ≫ Z.hom) ℓ)
        (ordinaryLisse _ lc) (ordinaryLisse _ lf)

attribute [local instance] FlatNeighborhood.lft FlatNeighborhood.qc FlatNeighborhood.flat

/-- Given the simple-fibre torsor and marked neighbourhood inputs, the
comparison data exist uniformly for sufficiently positive twists. -/
theorem simplePointwiseThreshold [Finite k] [IsProper X.hom] [GeometricallyConnected X.hom] :
    ∃ m : ℤ, ∀ D : LineBundle X.left, m ≤ Curve.degree X D →
      ∀ {A A' : Type u} [CommRing A] [CommRing A'] [IsLocallyNoetherian (sp A)]
        [IsLocallyNoetherian (sp A')] {s : sp A ⟶ sp k} {s' : sp A' ⟶ sp k}
        (e : (schemeYoneda (sp k)).obj (Over.mk s) ≅ base X (H.E.twistedBase D))
        (e' : (schemeYoneda (sp k)).obj (Over.mk s') ≅ base X (H'.E.twistedBase D))
        {ℓ : ℕ} [Fact ℓ.Prime] {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ ℓ)]
        (Z : Over (sp K)) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
        [AlgebraicGeometry.IsReduced Z.left] [IrreducibleSpace Z.left]
        (π : Z.left ⟶ sp A) (π' : Z.left ⟶ sp A') [Flat π] [Flat π'] (C F : Db ℓ Z.left)
        (b b' : ℕ) (E : Type u) [Field E] (_ : IsFiniteOrGeometric E) (_ : ringChar E ≠ ℓ),
        H.HasSimpleTorsors H' e e' (Z := Z) π π' C F →
        (∀ x : Z.left, ∃ (N : FlatNeighborhood ℓ E x) (m : H.Marked D) (m' : H'.Marked D)
          (r : N.Y ⟶ m.Q.toScheme) (r' : N.Y ⟶ m'.Q.toScheme),
          m.defect (r N.y) ≤ b ∧ m'.defect (r' N.y) ≤ b' ∧
          m.Realizes.{u,v,w,z,g,c} r
            (fun i => (restrictHeart ℓ N.p N.hp).obj (perverseGrading Z.hom C i)) ∧
          m'.Realizes.{u,v',w',z',g',c'} r'
            (fun i => (restrictHeart ℓ N.p N.hp).obj (perverseGrading Z.hom F i))) →
        HasPointwiseData.{u,v,w,z,v',w',z',g,c,g',c'} H H' b b' D Z C F := by
  obtain ⟨m, hm⟩ := H.lisseTransverseThreshold H'
  refine ⟨m, ?_⟩
  intro D hD A A' _ _ _ _ s s' e e' ℓ _ K _ _ _ Z _ _ _ _ _ π π' _ _ C F b b' E _ hE diff tor marks
  obtain ⟨U, d, ha, hi, hs, lc, lf, left, right⟩ := hm D hD e e' Z π π' C F
  have : IsAffine U.toScheme := ha
  refine ⟨inferInstance, U.toScheme, U.ι, inferInstance, hi, this, d, hs, E, inferInstance, hE,
    diff, lc, lf, ?_, marks⟩
  intro y
  exact tor U d lc lf y (left _ (finitePointLift (U.ι ≫ Z.hom) y))
    (right _ (finitePointLift (U.ι ≫ Z.hom) y))

end Langlands.Ngo.Nonstandard.CameralChartData
