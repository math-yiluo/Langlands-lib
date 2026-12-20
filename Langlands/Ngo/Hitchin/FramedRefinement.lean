import Langlands.Ngo.Hitchin.MarkedRefinement
import Langlands.Ngo.Hitchin.MarkedSplitCameralProof
import Langlands.Ngo.Hitchin.PointedSmoothLocusProof
import Langlands.AlgebraicGeometry.NormalizationQuotient.Support
import Langlands.AlgebraicGeometry.NormalizationActionProof

/-! # Lifting a framed square to a component of the normalized split cover -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry
universe u

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {B : Scheme.{u}} {X : Over B} {A : Over B} {T C P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {a : Parameter X C A}
  {V W : Over (family X A).left}

namespace RegularTorusFrame

variable (X) (a) (F : RegularTorusFrame rs π P ((Over.map a.left).obj V))

private theorem split_exists :
    ∃ b, IsSplitMark X a π (V.hom ≫ projection X A) F.b F.w b ∧
      b ≫ (splitCameralCover X P π a).hom = V.hom ∧
      ∀ b', IsSplitMark X a π (V.hom ≫ projection X A) F.b F.w b' → b' = b := by
  apply MarkedSplitCameralProof.split_mark X a π V.hom F.b F.w F.toral
  change F.w ≫ P.hom = V.hom ≫ (family X A).hom
  rw [show F.w ≫ P.hom = (V.hom ≫ a.left) ≫ C.hom from F.outer, Category.assoc, Over.w]

/-- The two coordinates of a frame give a point of the split cameral cover. -/
def splitPoint : V.left ⟶ (splitCameralCover X P π a).left :=
  (F.split_exists X a).choose

theorem splitPoint_spec :
    IsSplitMark X a π (V.hom ≫ projection X A) F.b F.w (F.splitPoint X a) :=
  (F.split_exists X a).choose_spec.1

@[reassoc] theorem splitPoint_base : (F.splitPoint X a) ≫ (splitCameralCover X P π a).hom = V.hom :=
  (F.split_exists X a).choose_spec.2.1

theorem splitPoint_restrict (f : W ⟶ V) :
    (F.restrict ((Over.map a.left).map f)).splitPoint X a = f.left ≫ F.splitPoint X a := by
  symm
  apply ((F.restrict ((Over.map a.left).map f)).split_exists X a).choose_spec.2.2
  obtain ⟨h, ht, hr⟩ := F.splitPoint_spec X a
  unfold IsSplitMark
  rw [Category.assoc, h, ← Category.assoc, Over.w, Category.assoc, ht, Category.assoc, hr]
  exact ⟨rfl, rfl, rfl⟩

end RegularTorusFrame

namespace FramedModification

variable {x : A ⟶ X} {t : A.left ⟶ T.left} {r : A.left ⟶ P.left}
  (M : FramedModification X rs π P a x t r)

/-- The chosen split lift specializes to the marked pair of coordinates. -/
theorem splitPoint_mark :
    IsSplitMark X a π (𝟙 _) t r (M.D.d ≫ M.E.splitPoint X a) := by
  obtain ⟨h, ht, hr⟩ := M.E.splitPoint_spec X a
  have hd : M.D.d ≫ M.Q.D.hom = mark X x := M.D.cartesian.w.trans (Category.id_comp _)
  unfold IsSplitMark
  rw [Category.assoc, h, ← Category.assoc, hd, mark_projection, Category.assoc, ht, M.toral,
    Category.assoc, hr, M.outer]
  exact ⟨rfl, rfl, rfl⟩

theorem splitPoint_unique {b : A.left ⟶ (splitCameralCover X P π a).left}
    (hb : IsSplitMark X a π (𝟙 _) t r b) : b = M.D.d ≫ M.E.splitPoint X a := by
  let f : Over.mk (mark X x) ⟶ M.Q.D := Over.homMk M.D.d (M.D.cartesian.w.trans (Category.id_comp _))
  rw [show M.D.d = f.left from rfl, ← M.E.splitPoint_restrict X a f]
  apply ((M.E.restrict ((Over.map a.left).map f)).split_exists X a).choose_spec.2.2
  change IsSplitMark X a π (mark X x ≫ projection X A) (M.D.d ≫ M.E.b) (M.D.d ≫ M.E.w) b
  rwa [M.toral, M.outer, mark_projection]

theorem regular_range : Set.range M.Q.D.hom ⊆ (regularOpen X rs a : Set _) := by
  rintro _ ⟨y, rfl⟩
  exact M.E.regular ⟨y, rfl⟩

/-- Over the regular locus an open part of a normalization is an open
part of the split cover. This suffices to lift any framed modification
after shrinking around the prescribed point. -/
theorem lift_open_part [IsClosedImmersion (mark X x)]
    {Z : Scheme.{u}} (ν : Z ⟶ (splitCameralCover X P π a).left)
    [IsOpenImmersion (ν ∣_ ((splitCameralCover X P π a).hom ⁻¹ᵁ regularOpen X rs a))]
    (b : A.left ⟶ Z) (hb : IsSplitMark X a π (𝟙 _) t r (b ≫ ν)) :
    ∃ (U : M.D.Refinement) (l : U.square.D.left ⟶ Z),
      l ≫ ν = U.etaleMap.left ≫ M.E.splitPoint X a ∧ U.marked.d ≫ l = b ∧
      l ≫ ν ≫ (splitCameralCover X P π a).hom = U.square.D.hom := by
  let R := (splitCameralCover X P π a).hom ⁻¹ᵁ regularOpen X rs a
  let O := ν ⁻¹ᵁ R
  have he := M.splitPoint_unique hb
  have hh : Set.range b ⊆ Set.range O.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    apply M.regular_range
    refine ⟨M.D.d y, ?_⟩
    change M.Q.D.hom (M.D.d y) = (splitCameralCover X P π a).hom ((b ≫ ν) y)
    rw [he, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Category.assoc, M.E.splitPoint_base]
  let c := IsOpenImmersion.lift O.ι b hh
  have hc : c ≫ O.ι = b := IsOpenImmersion.lift_fac _ _ _
  have ho : IsOpenImmersion (O.ι ≫ ν) := by
    rw [← morphismRestrict_ι]
    infer_instance
  obtain ⟨U, l, hl, hm, -⟩ := M.D.lift_open (O.ι ≫ ν) (M.E.splitPoint X a) c
    (by rw [← Category.assoc, hc, he])
  refine ⟨U, l ≫ O.ι, (Category.assoc _ _ _).trans hl, ?_, ?_⟩
  · rw [← Category.assoc, hm, hc]
  · rw [← Category.assoc, Category.assoc l O.ι ν, hl, Category.assoc, M.E.splitPoint_base, Over.w]

end FramedModification

namespace FramedModification

variable {x : A ⟶ X} {t : A.left ⟶ T.left} {r : A.left ⟶ P.left}
  (M : FramedModification X rs π P a x t r) {Z : Scheme.{u}}

/-- A lift on the refined étale piece, extending the prescribed point of
an open part of the normalization and giving an open sheet. -/
structure ComponentLift (ν : Z ⟶ (splitCameralCover X P π a).left) (b : A.left ⟶ Z) where
  refinement : M.D.Refinement
  lift : refinement.square.D.left ⟶ Z
  split : lift ≫ ν = refinement.etaleMap.left ≫ M.E.splitPoint X a
  marked : refinement.marked.d ≫ lift = b
  base : lift ≫ ν ≫ (splitCameralCover X P π a).hom = refinement.square.D.hom
  openSheet : IsOpenImmersion (MarkedModification.sheet base)

variable {ν : Z ⟶ (splitCameralCover X P π a).left} {b : A.left ⟶ Z}

/-- The lifted overlap point still gives precisely the original two frame
coordinates restricted to the smaller overlap. -/
theorem ComponentLift.overlap (L : M.ComponentLift ν b) :
    (L.refinement.square.j.left ≫ L.lift) ≫ ν =
      ((M.E.restrict ((Over.map a.left).map M.Q.j)).restrict
        ((Over.map a.left).map L.refinement.overlapMap)).splitPoint X a := by
  rw [Category.assoc, L.split, ← Category.assoc, RegularTorusFrame.splitPoint_restrict,
    RegularTorusFrame.splitPoint_restrict, ← Category.assoc]
  exact congrArg (fun f => Over.Hom.left f ≫ M.E.splitPoint X a) L.refinement.right

end FramedModification

section Normalization

variable {k : Type u} [Field k] {s : Spec (.of k) ⟶ B}
  {a : Parameter X C (Over.mk s)} [Smooth X.hom] [Etale (π.left ∣_ rs)] [Etale P.hom]
  [IsNoetherian (splitCameralCover X P π a).left]
  {N Z : Scheme.{u}} {ξ : N ⟶ (splitCameralCover X P π a).left}

/-- The normalization of the split cover is unchanged over the regular locus. -/
theorem split_normalization_regular (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
    (hξ : IsCurveNormalization ξ) :
    IsIso (ξ ∣_ ((splitCameralCover X P π a).hom ⁻¹ᵁ regularOpen X rs a)) := by
  let U := regularOpen X rs a
  let f := (splitCameralCover X P π a).hom
  have : Etale (f ∣_ U) := MarkedSplitCameralProof.split_etale X rs a π
  let p : (f ⁻¹ᵁ U).toScheme ⟶ Spec (.of k) := f ∣_ U ≫ U.ι ≫ pullback.fst s X.hom
  have : Smooth p := by unfold p; infer_instance
  have : IsNormal (f ⁻¹ᵁ U).toScheme := isNormal_of_isRegular _ (isRegular_of_smooth_over_field p)
  exact hξ.isIso_morphismRestrict (f ⁻¹ᵁ U)

/-- On a smooth separated curve every framed square lifts locally to
any open part of the normalization containing the indicated split mark. -/
theorem FramedModification.lift_normalized [IsSeparated X.hom]
    {x : Over.mk s ⟶ X} {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
    (M : FramedModification X rs π P a x t r)
    (hξ : IsCurveNormalization ξ) (i : Z ⟶ N) [IsOpenImmersion i]
    (b : Spec (.of k) ⟶ Z) (hb : IsSplitMark X a π (𝟙 _) t r (b ≫ i ≫ ξ)) :
    Nonempty (M.ComponentLift (i ≫ ξ) b) := by
  have : IsClosedImmersion (mark X x ≫ projection X (Over.mk s)) := by
    rw [mark_projection]
    infer_instance
  have : IsClosedImmersion (mark X x) := IsClosedImmersion.of_comp _ (projection X (Over.mk s))
  let U := regularOpen X rs a
  let f := (splitCameralCover X P π a).hom
  have : IsIso (ξ ∣_ (f ⁻¹ᵁ U)) := split_normalization_regular rs hξ
  have : IsOpenImmersion ((i ≫ ξ) ∣_ (f ⁻¹ᵁ U)) := by
    rw [morphismRestrict_comp]
    infer_instance
  obtain ⟨V, l, he, hm, hl⟩ := M.lift_open_part (i ≫ ξ) b hb
  refine ⟨⟨V, l, he, hm, hl, ?_⟩⟩
  have : Etale (f ∣_ U) := MarkedSplitCameralProof.split_etale X rs a π
  have : Etale (((i ≫ ξ) ≫ f) ∣_ U) := by
    rw [morphismRestrict_comp]
    infer_instance
  have hV : Set.range V.square.D.hom ⊆ (U : Set _) := by
    rw [← Over.w V.etaleMap]
    rintro _ ⟨y, rfl⟩
    exact M.regular_range ⟨V.etaleMap.left y, rfl⟩
  have : Etale (pullback.fst V.square.D.hom ((i ≫ ξ) ≫ f)) :=
    PointedSmoothLocus.etale_of_range (IsPullback.of_hasPullback _ _).flip U hV
  exact MarkedModification.sheet_open hl

end Normalization
end Langlands.Ngo.Hitchin
