import Langlands.AlgebraicGeometry.Picard.FieldCubeParameterPullback
import Langlands.AlgebraicGeometry.Picard.OpenImmersionLineBundleExtensionProof
import Langlands.CommutativeAlgebra.RegularLocalFactorialProof
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Smooth_isRegularLocalRing_stalk
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_mem_of_isSeparated_of_forall_smoothProperCurve_opens_mem
import Langlands.AlgebraicGeometry.SmoothPointedGeometricConnectedness
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints

/-! # The field cube comparison on opens of proper parameter factors -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.AlgebraicGeometry.Picard.FieldCubeParameter

open LineBundle

local notation "pullClass" => pullbackHom pullbackTensorComparisonIsIso

private theorem isOpenImmersion_prod_map {S : Scheme.{u}} {A B C D : Over S}
    (f : A ⟶ C) (g : B ⟶ D) [IsOpenImmersion f.left] [IsOpenImmersion g.left] :
    IsOpenImmersion (prod.map f g).left := by
  let h := Over.isPullback_of_binaryFan_isLimit
    (BinaryFan.mk (prod.fst (X := A) (Y := B)) (prod.snd (X := A) (Y := B))) (prodIsProd A B)
  let h' := Over.isPullback_of_binaryFan_isLimit
    (BinaryFan.mk (prod.fst (X := C) (Y := D)) (prod.snd (X := C) (Y := D))) (prodIsProd C D)
  let m := pullback.map A.hom B.hom C.hom D.hom f.left g.left (𝟙 S)
    (by rw [Category.comp_id, Over.w]) (by rw [Category.comp_id, Over.w])
  have hm : IsOpenImmersion m := inferInstanceAs (IsOpenImmersion (pullback.map ..))
  have hfac : h.isoPullback.hom ≫ m = (prod.map f g).left ≫ h'.isoPullback.hom := by
    apply pullback.hom_ext
    · have hm₁ : m ≫ pullback.fst C.hom D.hom = pullback.fst A.hom B.hom ≫ f.left :=
        pullback.lift_fst ..
      rw [Category.assoc, hm₁, ← Category.assoc, IsPullback.isoPullback_hom_fst,
        Category.assoc, IsPullback.isoPullback_hom_fst]
      exact congrArg Over.Hom.left (prod.map_fst f g).symm
    · have hm₂ : m ≫ pullback.snd C.hom D.hom = pullback.snd A.hom B.hom ≫ g.left :=
        pullback.lift_snd ..
      rw [Category.assoc, hm₂, ← Category.assoc, IsPullback.isoPullback_hom_snd,
        Category.assoc, IsPullback.isoPullback_hom_snd]
      exact congrArg Over.Hom.left (prod.map_snd f g).symm
  have : IsOpenImmersion (h.isoPullback.hom ≫ m) := inferInstance
  exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsOpenImmersion)
    _ h'.isoPullback.hom).mp (hfac ▸ this)

private theorem smooth_prod {S : Scheme.{u}} (A B : Over S) [Smooth A.hom] [Smooth B.hom] :
    Smooth (A ⨯ B).hom := by
  let p := prod.fst (X := A) (Y := B)
  have h := Over.isPullback_of_binaryFan_isLimit
    (BinaryFan.mk p (prod.snd (X := A) (Y := B))) (prodIsProd A B)
  have : Smooth p.left := MorphismProperty.of_isPullback h.flip ‹Smooth B.hom›
  rw [← p.w]
  infer_instance

private theorem parameterFibre_prod_map {S : Scheme.{u}} {A B C D Z : Over S}
    (f : A ⟶ C) (g : B ⟶ D) (a : Over.mk (𝟙 S) ⟶ A) (b : Over.mk (𝟙 S) ⟶ B) :
    parameterFibre A B Z a b ≫ prod.map f (prod.map g (𝟙 Z)) =
      parameterFibre C D Z (a ≫ f) (b ≫ g) := by
  apply prod.hom_ext
  · simp [parameterFibre]
  · apply prod.hom_ext <;> simp [parameterFibre]

/-- The four-fibre comparison applies to a line bundle after pulling back the
two parameters from opens of smooth proper geometrically connected schemes. -/
theorem parameterFibreClass_div_eq_of_properOpenParameters (k : Type u) [Field k]
    (X Y Z C D : Over (Spec (CommRingCat.of k)))
    [Smooth C.hom] [IsProper C.hom] [GeometricallyConnected C.hom]
    [Smooth D.hom] [IsProper D.hom] [GeometricallyConnected D.hom]
    [Smooth Z.hom] [GeometricallyConnected Z.hom]
    (U : C.left.Opens) (V : D.left.Opens)
    (f : Over.mk (U.ι ≫ C.hom) ⟶ X) (g : Over.mk (V.ι ≫ D.hom) ⟶ Y)
    (a₀ a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk (U.ι ≫ C.hom))
    (b₀ b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk (V.ι ≫ D.hom))
    (z₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z)
    (L : LineBundle (X ⨯ (Y ⨯ Z)).left) :
    let c := isoClass pullbackTensorComparisonIsIso L
    pullClass (parameterFibre X Y Z (a ≫ f) (b ≫ g)).left c /
      pullClass (parameterFibre X Y Z (a₀ ≫ f) (b ≫ g)).left c =
    pullClass (parameterFibre X Y Z (a ≫ f) (b₀ ≫ g)).left c /
      pullClass (parameterFibre X Y Z (a₀ ≫ f) (b₀ ≫ g)).left c := by
  let S := Spec (CommRingCat.of k)
  let C' := Over.mk (U.ι ≫ C.hom)
  let D' := Over.mk (V.ι ≫ D.hom)
  let i : C' ⟶ C := Over.homMk U.ι rfl
  let j : D' ⟶ D := Over.homMk V.ι rfl
  let q := prod.map i (prod.map j (𝟙 Z))
  let r := prod.map f (prod.map g (𝟙 Z))
  have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion V.ι)
  have : IsOpenImmersion (𝟙 Z : Z ⟶ Z).left := inferInstanceAs (IsOpenImmersion (𝟙 Z.left))
  have : IsOpenImmersion (prod.map j (𝟙 Z)).left := isOpenImmersion_prod_map j (𝟙 Z)
  have : IsOpenImmersion q.left := isOpenImmersion_prod_map i (prod.map j (𝟙 Z))
  have : Smooth (D ⨯ Z).hom := smooth_prod D Z
  let P := C ⨯ (D ⨯ Z)
  have hP : Smooth P.hom := smooth_prod C (D ⨯ Z)
  have : LocallyOfFiniteType P.hom := inferInstance
  have : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian P.hom
  let M := (LineBundle.pullback r.left).obj L
  obtain ⟨E, ⟨e⟩⟩ := openImmersionLineBundleExtension P.left (C' ⨯ (D' ⨯ Z)).left q.left
    (fun x _ ↦ Langlands.CommutativeAlgebra.regularLocalFactorial _
      (@Smooth.isRegularLocalRing_stalkFLT k _ _ P.hom hP x)) M
  have e' : (LineBundle.pullback q.left).obj E ≅ M := ObjectProperty.isoMk _ e
  have he := isoClass_eq_of_iso (preservation := pullbackTensorComparisonIsIso) e'
  have hpair (p : Over.mk (𝟙 S) ⟶ C') (s : Over.mk (𝟙 S) ⟶ D') :
      pullClass (parameterFibre C D Z (p ≫ i) (s ≫ j)).left (isoClass pullbackTensorComparisonIsIso E) =
        pullClass (parameterFibre X Y Z (p ≫ f) (s ≫ g)).left (isoClass pullbackTensorComparisonIsIso L) := by
    let w := (parameterFibre C' D' Z p s).left
    have hq := congrArg Over.Hom.left (parameterFibre_prod_map (Z := Z) i j p s)
    have hr := congrArg Over.Hom.left (parameterFibre_prod_map (Z := Z) f g p s)
    exact (pullbackHom_comp_eq pullbackTensorComparisonIsIso w q.left hq
      (isoClass pullbackTensorComparisonIsIso E)).symm.trans
      ((congrArg (pullClass w) he).trans
      (pullbackHom_comp_eq pullbackTensorComparisonIsIso w r.left hr
        (isoClass pullbackTensorComparisonIsIso L)))
  have h := parameterFibreClass_div_eq k C D Z (a₀ ≫ i) (a ≫ i) (b₀ ≫ j) (b ≫ j) z₀
    (isoClass pullbackTensorComparisonIsIso E)
  rw [hpair a b, hpair a₀ b, hpair a b₀, hpair a₀ b₀] at h
  exact h

/-- A function on rational points is constant if it is constant along the
images of opens in smooth proper integral curves. -/
theorem rationalPoint_value_eq_of_curveInvariant
    (k : Type u) [Field k] [IsAlgClosed k] (W : Over (Spec (CommRingCat.of k)))
    [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [IsIntegral W.left]
    {T : Type*} (v : RationalPoint k W → T)
    (hcurve : ∀ (C : Scheme.{u}) (c : C ⟶ Spec (CommRingCat.of k))
      [IsProper c] [SmoothOfRelativeDimension 1 c] [IsIntegral C] (U : C.Opens)
      (f : Over.mk (U.ι ≫ c) ⟶ W) (p q : RationalPoint k (Over.mk (U.ι ≫ c))),
      v (p ≫ f) = v (q ≫ f))
    (a b : RationalPoint k W) : v a = v b := by
  let S := Spec (CommRingCat.of k)
  let E : Set (S ⟶ W.left) := {p | ∃ hp : p ≫ W.hom = 𝟙 S,
    v (Over.homMk p hp) = v b}
  have hb : b.left ∈ E := by
    refine ⟨Over.w b, ?_⟩
    have he : (Over.homMk b.left (Over.w b) : RationalPoint k W) = b :=
      Over.OverMorphism.ext rfl
    rw [he]
  have ha : a.left ∈ E := by
    apply mem_of_isSeparated_of_forall_smoothProperCurve_opens_mem W.hom E b.left (Over.w b) hb
      _ a.left (Over.w a)
    intro C c _ _ _ U f hf p q hp hq ⟨hp', hval⟩
    let g : Over.mk (U.ι ≫ c) ⟶ W := Over.homMk f hf
    let p' : RationalPoint k (Over.mk (U.ι ≫ c)) := Over.homMk p hp
    let q' : RationalPoint k (Over.mk (U.ι ≫ c)) := Over.homMk q hq
    have hq' : (q ≫ f) ≫ W.hom = 𝟙 S := by rw [Category.assoc, hf, hq]
    exact ⟨hq', (hcurve C c U g p' q').symm.trans hval⟩
  obtain ⟨ha', hv⟩ := ha
  have he : (Over.homMk a.left ha' : RationalPoint k W) = a := Over.OverMorphism.ext rfl
  rwa [he] at hv

/-- Over an algebraically closed field the four-fibre comparison holds for
separated integral parameters of locally finite type. -/
theorem parameterFibreClass_div_eq_of_algebraicallyClosed
    (k : Type u) [Field k] [IsAlgClosed k] (X Y Z : Over (Spec (CommRingCat.of k)))
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [IsIntegral X.left]
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [IsIntegral Y.left]
    [Smooth Z.hom] [GeometricallyConnected Z.hom]
    (x₀ x : RationalPoint k X) (y₀ y : RationalPoint k Y) (z₀ : RationalPoint k Z)
    (L : LineBundle (X ⨯ (Y ⨯ Z)).left) :
    let c := isoClass pullbackTensorComparisonIsIso L
    pullClass (parameterFibre X Y Z x y).left c / pullClass (parameterFibre X Y Z x₀ y).left c =
      pullClass (parameterFibre X Y Z x y₀).left c / pullClass (parameterFibre X Y Z x₀ y₀).left c := by
  let S := Spec (CommRingCat.of k)
  let F (a : RationalPoint k X) (b : RationalPoint k Y) :=
    pullClass (parameterFibre X Y Z a b).left (isoClass pullbackTensorComparisonIsIso L)
  have h (C : Scheme.{u}) (c : C ⟶ S) [IsProper c] [SmoothOfRelativeDimension 1 c]
      [IsIntegral C] (U : C.Opens) (f : Over.mk (U.ι ≫ c) ⟶ X)
      (p q : RationalPoint k (Over.mk (U.ι ≫ c))) :
      F (p ≫ f) y / F (q ≫ f) y = F (p ≫ f) y₀ / F (q ≫ f) y₀ := by
    have hp : (p.left ≫ U.ι) ≫ c = 𝟙 S := (Category.assoc _ _ _).trans (Over.w p)
    have hc : Smooth c := SmoothOfRelativeDimension.smooth 1 c
    have : Smooth (Over.mk c).hom := hc
    have : IsProper (Over.mk c).hom := ‹IsProper c›
    have : GeometricallyConnected (Over.mk c).hom :=
      Langlands.AlgebraicGeometry.geometricallyConnected_of_smooth_connected_section c _ hp
    apply rationalPoint_value_eq_of_curveInvariant k Y (fun b ↦ F (p ≫ f) b / F (q ≫ f) b)
      _ y y₀
    intro D d _ _ _ V g r s
    have hr : (r.left ≫ V.ι) ≫ d = 𝟙 S := (Category.assoc _ _ _).trans (Over.w r)
    have hd : Smooth d := SmoothOfRelativeDimension.smooth 1 d
    have : Smooth (Over.mk d).hom := hd
    have : IsProper (Over.mk d).hom := ‹IsProper d›
    have : GeometricallyConnected (Over.mk d).hom :=
      Langlands.AlgebraicGeometry.geometricallyConnected_of_smooth_connected_section d _ hr
    exact parameterFibreClass_div_eq_of_properOpenParameters k X Y Z
      (Over.mk c) (Over.mk d) U V f g q p s r z₀ L
  have he := rationalPoint_value_eq_of_curveInvariant k X (fun a ↦ F a y / F a y₀)
    (fun C c _ _ _ U f p q ↦ div_eq_div_iff_div_eq_div.mp (h C c U f p q)) x x₀
  exact div_eq_div_iff_div_eq_div.mp he

end Langlands.AlgebraicGeometry.Picard.FieldCubeParameter
