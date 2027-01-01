import Langlands.Geometry.Perverse.SmoothShriek
import Langlands.Correspondence.Laumon.ArithmeticKummerClean
import Langlands.AlgebraicGeometry.ProEtaleLisseCohomologyDualizable
import WeilConjectures.TraceFormula.Specialization.GenericDivisorConstantCase
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenClosed

/-! # Vanishing at the zero section for Kummer twists -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
set_option backward.isDefEq.respectTransparency false

lemma liftOverOpen {k : Type u} [Field k] {Y U V : Over (Spec (.of k))}
    (w : U ⟶ Y) [IsOpenImmersion w.left] (i : V ⟶ Y)
    (h : Set.range i.left.base ⊆ Set.range w.left.base) : ∃ a : V ⟶ U, a ≫ w = i := by
  let f := IsOpenImmersion.lift w.left i.left h
  have he : f ≫ w.left = i.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨Over.homMk f ?_, Over.OverMorphism.ext he⟩
  rw [← w.w, ← Category.assoc, he, i.w]

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar k).Prime]
local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "P" => boundedConstructibleUpperStar Λ ℓ
local notation "R" => boundedConstructibleLowerStar ℓ
local notation "J" => fourierPuncturedInclusion k

omit [Fact (ringChar k).Prime] in
private def cleanIso (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (hχ : χ ≠ 1) :
    ((R) J).obj (boundedConstructibleKummerLine k ℓ n hζ₀ χ) ≅
      (boundedConstructibleLowerShriek ℓ J).obj (boundedConstructibleKummerLine k ℓ n hζ₀ χ) := by
  let K := boundedConstructibleKummerLine k ℓ n hζ₀ χ
  let c := Compactification.ofIsOpenImmersion (puncturedLineInclusion k)
  refine ObjectProperty.isoMk _ ((boundedConstructibleLowerStarCompatibility ℓ J).app K ≪≫
    arithmeticKummerCleanIso k ℓ n hζ₀ χ hχ ≪≫
    ((boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ (f := J) c).app K).symm) ≪≫ ?_
  exact (boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl ℓ
    (compactificationOverField J) c).symm.app K

variable {Y U : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
  [IsSeparated Y.hom] [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]

private def dualizableProjection (j : U ⟶ Y) (A : Db ℓ Y.left) (hl : IsDualizable A.obj)
    (B : Db ℓ U.left) :
    ((R) j).obj (((P) j).obj A ⊗ B) ≅ A ⊗ ((R) j).obj B := by
  have ha : IsDualizable A := (isDualizable_iff_isDualizable_obj ℓ (Z := Y) A).2
    hl
  let adj := boundedConstructibleUpperStarLowerStarAdjunction ℓ j
  have := adj.isIso_leftProjectionMorphism_of_isDualizable ha B
  exact (asIso (adj.leftProjectionMorphism A B)).symm

variable {V T : Over (Spec (.of k))} [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
  [IsSeparated V.hom] [LocallyOfFiniteType T.hom] [QuasiCompact T.hom] [IsSeparated T.hom]

omit [Fact (ringChar k).Prime] in
/-- Smooth base change on the bounded constructible category. -/
def smoothBaseChangeIso {u : T ⟶ U} {a : T ⟶ V} {j : U ⟶ Y} {w : V ⟶ Y}
    (c : IsPullback u a j w) [Smooth w.left] (F : Db ℓ U.left) :
    ((P) w).obj (((R) j).obj F) ≅ ((R) a).obj (((P) u).obj F) := by
  have := isIso_boundedConstructibleBaseChange_of_smooth ℓ c F
  exact asIso ((boundedConstructibleBaseChange ℓ c.toCommSq).app F)

private def localTensor (A : Db ℓ Y.left) (B : Db ℓ (fourierPuncturedLine k).left)
    {j : U ⟶ Y} {b : U ⟶ fourierPuncturedLine k} {q : Y ⟶ fourierLine k}
    (c : IsPullback b j J q) [Smooth q.left]
    {u : T ⟶ U} {a : T ⟶ V} {w : V ⟶ Y} (s : IsPullback u a j w) [Smooth w.left]
    (hl : IsDualizable (((P) w).obj A).obj) :
    ((P) w).obj (((R) j).obj (((P) j).obj A ⊗ ((P) b).obj B)) ≅
      ((P) w).obj A ⊗ ((P) (w ≫ q)).obj (((R) J).obj B) := by
  have : Smooth (w ≫ q).left := by rw [Over.comp_left]; infer_instance
  let d := s.paste_horiz c
  let e : ((P) u).obj (((P) j).obj A) ≅ ((P) a).obj (((P) w).obj A) :=
    (boundedConstructibleUpperStarComp Λ ℓ u j).symm.app A ≪≫
      eqToIso (by rw [s.w]) ≪≫ (boundedConstructibleUpperStarComp Λ ℓ a w).app A
  let g := (boundedConstructibleUpperStarComp Λ ℓ u b).symm.app B
  exact smoothBaseChangeIso s _ ≪≫ ((R) a).mapIso
    ((Functor.Monoidal.μIso ((P) u) _ _).symm ≪≫ tensorIso e g) ≪≫
    dualizableProjection a _ hl _ ≪≫ whiskerLeftIso _ (smoothBaseChangeIso d B).symm

omit [Fintype k] in
/-- Extension by zero vanishes after restriction to a disjoint image. -/
lemma zeroPullExtension (j : U ⟶ Y) [IsOpenImmersion j.left] (g : V ⟶ Y)
    (hd : Disjoint (Set.range j.left.base) (Set.range g.left.base)) (A : Db ℓ U.left) :
    IsZero (((P) g).obj ((boundedConstructibleLowerShriek ℓ j).obj A)) := by
  exact (isZero_boundedConstructibleUpperStar_obj_openImmersionLowerShriek Λ ℓ j g hd A).of_iso
    (((P) g).mapIso ((boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek_padicAlgCl ℓ j).app A))

set_option maxHeartbeats 1200000 in
/-- A Kummer twist of a complex dualizable near the zero section has vanishing direct
image there. The test map `i` may be any map with image in the complement. -/
lemma zeroPullKummerStar (j : U ⟶ Y) (b : U ⟶ fourierPuncturedLine k) (q : Y ⟶ fourierLine k)
    (c : IsPullback b j J q) [Smooth q.left]
    (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (hχ : χ ≠ 1)
    (A : Db ℓ Y.left) (W : Y.left.Opens) (hc : Set.range j.left.base ∪ (W : Set Y.left) = Set.univ)
    (hl : IsDualizable ((pull ℓ W.ι).obj A).obj) (i : V ⟶ Y)
    (hi : Disjoint (Set.range j.left.base) (Set.range i.left.base)) :
    IsZero (((P) i).obj (((R) j).obj (((P) j).obj A ⊗
      ((P) b).obj (boundedConstructibleKummerLine k ℓ n hζ₀ χ)))) := by
  let w := overRestrictι Y W
  have hw : Set.range i.left.base ⊆ Set.range w.left.base := by
    change Set.range i.left.base ⊆ Set.range W.ι.base
    rw [W.range_ι]
    intro x hx
    have h : x ∈ Set.range j.left.base ∪ (W : Set Y.left) := by rw [hc]; trivial
    exact h.resolve_left fun h' ↦ Set.disjoint_left.mp hi h' hx
  obtain ⟨a, ha⟩ := liftOverOpen w i hw
  have hd : Disjoint (Set.range (J).left.base) (Set.range (a ≫ w ≫ q).left.base) := by
    rw [← Category.assoc, ha, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp]
    have h := Scheme.range_snd_of_isPullback (f := (J).left) (c.map (Over.forget _))
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨z, rfl⟩
    apply Set.disjoint_left.mp hi _ (Set.mem_range_self z)
    change Set.range j.left.base = q.left ⁻¹' Set.range (J).left.base at h
    rw [h]
    exact hx
  let B := boundedConstructibleKummerLine k ℓ n hζ₀ χ
  have hz : IsZero (((P) a).obj (((P) (w ≫ q)).obj (((R) J).obj B))) :=
    (zeroPullExtension (J) _ hd B).of_iso
      ((boundedConstructibleUpperStarComp Λ ℓ a (w ≫ q)).symm.app _ ≪≫
        ((P) (a ≫ w ≫ q)).mapIso (cleanIso n hζ₀ χ hχ))
  let e := localTensor A B c (isPullback_overRestrictMap j W) hl
  rw [← ha]
  exact (isZero_tensorObj_of_isZero_right _ hz).of_iso
    ((boundedConstructibleUpperStarComp Λ ℓ a w).app _ ≪≫ ((P) a).mapIso e ≪≫
      (Functor.Monoidal.μIso ((P) a) _ _).symm)

end Langlands.Geometry.Perverse.WeightAmplification
