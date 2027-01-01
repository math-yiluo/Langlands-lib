import Langlands.Geometry.Perverse.PunctureTwist

/-! # The compact bound on a smooth test through the puncture -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {X Y U S : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]

omit [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] in
lemma existsChange (j : U ⟶ Y) (g : X ⟶ Y) :
    ∃ (V : Over (Spec (.of k))) (_ : LocallyOfFiniteType V.hom) (_ : QuasiCompact V.hom)
      (_ : IsSeparated V.hom) (a : V ⟶ U) (i : V ⟶ X), IsPullback a i j g := by
  let V := Over.mk (pullback.fst j.left g.left ≫ U.hom)
  let a : V ⟶ U := Over.homMk (pullback.fst j.left g.left) rfl
  let i : V ⟶ X := Over.homMk (pullback.snd j.left g.left) (by
    change _ ≫ X.hom = _ ≫ U.hom
    rw [← g.w, ← Category.assoc, ← pullback.condition, Category.assoc, j.w])
  have d : IsPullback a.left i.left j.left g.left := IsPullback.of_hasPullback _ _
  have : LocallyOfFiniteType (g.left ≫ Y.hom) := by rw [g.w]; infer_instance
  have : QuasiCompact (g.left ≫ Y.hom) := by rw [g.w]; infer_instance
  have : IsSeparated (g.left ≫ Y.hom) := by rw [g.w]; infer_instance
  have : LocallyOfFiniteType a.left := MorphismProperty.of_isPullback d.flip
    (locallyOfFiniteType_of_comp g.left Y.hom)
  have : QuasiCompact a.left := MorphismProperty.of_isPullback d.flip (QuasiCompact.of_comp g.left Y.hom)
  have : IsSeparated a.left := MorphismProperty.of_isPullback d.flip (IsSeparated.of_comp g.left Y.hom)
  exact ⟨V, by rw [← a.w]; infer_instance, by rw [← a.w]; infer_instance,
    by rw [← a.w]; infer_instance, a, i, IsPullback.of_map (Over.forget _) (Over.OverMorphism.ext d.w) d⟩

variable [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

lemma le_tensor_trivial {A P : Db ℓ X.left} (h : le ℓ X.left 0 A) (ht : TrivialOnCover P) :
    le ℓ X.left 0 (A ⊗ P) := fun x i hi ↦
  h x i (fun hz ↦ hi (zero_stalk_tensor_trivial (X := X) ht x i hz))

variable [Fact (ringChar k).Prime] {E : Type u} [Field E] [Fintype E]
    [Fact (ringChar E ≠ ℓ)] [Fact (ringChar E).Prime]

set_option maxHeartbeats 1800000 in
lemma le_puncturedPush (f : Spec (.of E) ⟶ Spec (.of k)) [IsFinite f]
    (s : S.left ⟶ Spec (.of E)) [Smooth s] (hs : s ≫ f = S.hom)
    (p : X ⟶ S) (g : X ⟶ Y) (q : Y.left ⟶ affineLine E)
    (c : IsPullback p.left (g.left ≫ q) s (affineLine E ↘ Spec (.of E)))
    (j : U ⟶ Y) [IsOpenImmersion j.left] [IsAffineHom j.left]
    (b : U.left ⟶ (fourierPuncturedLine E).left)
    (cj : IsPullback j.left b q (puncturedLineInclusion E))
    (n : ℕ) [NeZero n] {ζ : E} (hζ : IsPrimitiveRoot ζ n)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (hχ : χ ≠ 1)
    (A : Db ℓ Y.left) (ha : le ℓ X.left 0 ((pull ℓ g.left).obj A))
    (P : Db ℓ X.left) (ht : TrivialOnCover P) (hd : IsDualizable P.obj)
    (W : X.left.Opens) (hc : ∀ x, q (g.left x) ∉ Set.range (puncturedLineInclusion E) → x ∈ W)
    (hl : IsDualizable ((pull ℓ W.ι).obj ((pull ℓ g.left).obj A)).obj) :
    le ℓ S.left 0 ((boundedConstructibleLowerShriek ℓ p).obj
      ((pull ℓ g.left).obj ((boundedConstructibleLowerShriek ℓ j).obj
        ((pull ℓ j.left).obj A ⊗ (pull ℓ b).obj (boundedConstructibleKummerLine E ℓ n hζ χ))) ⊗ P)) := by
  obtain ⟨V, _, _, _, a, i, sq⟩ := existsChange j g
  have d : IsPullback a.left i.left j.left g.left := sq.map (Over.forget _)
  have : IsOpenImmersion i.left := MorphismProperty.of_isPullback d ‹IsOpenImmersion j.left›
  have : IsAffineHom i.left := MorphismProperty.of_isPullback d ‹IsAffineHom j.left›
  have ci := d.flip.paste_vert cj
  let K := boundedConstructibleKummerLine E ℓ n hζ χ
  let B := (pull ℓ g.left).obj A ⊗ P
  let C := (pull ℓ i.left).obj B ⊗ (pull ℓ (a.left ≫ b)).obj K
  let e := (boundedConstructibleLowerShriekComp_padicAlgCl ℓ i p).app C ≪≫
    (boundedConstructibleLowerShriek ℓ p).mapIso (openTwistIso sq b A K P).symm
  apply (le ℓ S.left 0).prop_of_iso e
  apply le_kummerShriek_over f s hs p _ c i _ ci n hζ χ hχ B W _
    (dualizable_pair (Y := X) W.ι hl hd)
  · exact le_tensor_trivial (X := V) (le_pull ℓ i.left B 0 (le_tensor_trivial (X := X) ha ht))
      ((kummerTrivialOnCover E ℓ n hζ χ).pull (a.left ≫ b))
  · rw [Scheme.range_snd_of_isPullback ci.flip]
    exact Set.eq_univ_of_forall fun x ↦ or_iff_not_imp_left.mpr (hc x)

end Langlands.Geometry.Perverse.WeightAmplification
