import Langlands.AbelianScheme.Pinching.Nodal
import Langlands.AbelianScheme.Pinching.Equalizer
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The pinching equalizer after base change -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TensorProduct

namespace Langlands.AbelianScheme.NodalNormalization

private def coefficients {A B C : CommRingCat.{u}} {J : Type u}
    (l : A ⟶ C) (r : B ⟶ C) (b : J → B) (a : J →₀ A) : C :=
  a.sum fun j x ↦ l x * r (b j)

private theorem coefficients_map {A B C A' C' : CommRingCat.{u}} {J : Type u}
    {l : A ⟶ C} {r : B ⟶ C} {l' : A' ⟶ C'} {r' : B ⟶ C'}
    (g : A ⟶ A') (h : C ⟶ C') (hl : l ≫ h = g ≫ l') (hr : r ≫ h = r')
    (b : J → B) (a : J →₀ A) :
    h (coefficients l r b a) = coefficients l' r' b (a.mapRange g.hom (map_zero g.hom)) := by
  rw [coefficients, coefficients, map_finsuppSum, Finsupp.sum_mapRange_index]
  · apply Finset.sum_congr rfl
    intro j _
    change h.hom (l (a j) * r (b j)) = l' (g (a j)) * r' (b j)
    rw [map_mul h.hom]
    change (l ≫ h) (a j) * (r ≫ h) (b j) = (g ≫ l') (a j) * r' (b j)
    rw [hl, hr]
  · intro j
    simp

private theorem coefficients_bijective {R A B C : CommRingCat.{u}} {J : Type u}
    {f : R ⟶ A} {g : R ⟶ B} {l : A ⟶ C} {r : B ⟶ C} (H : IsPushout f g l r)
    (b : letI : Algebra R B := g.hom.toAlgebra; Module.Basis J R B) :
    Function.Bijective (coefficients l r b) := by
  classical
  let : Algebra R A := f.hom.toAlgebra
  let : Algebra R B := g.hom.toAlgebra
  let H₀ := CommRingCat.isPushout_tensorProduct R A B
  let e : A ⊗[R] B ≃+* C := (H₀.isoIsPushout A B H).commRingCatIsoToRingEquiv
  have hl (a : A) : e (a ⊗ₜ[R] (1 : B)) = l a := by
    exact congrArg (fun h : A ⟶ C ↦ h a) (H₀.inl_isoIsPushout_hom A B H)
  have hr (b : B) : e ((1 : A) ⊗ₜ[R] b) = r b := by
    exact congrArg (fun h : B ⟶ C ↦ h b) (H₀.inr_isoIsPushout_hom A B H)
  have he (a : A) (b : B) : e (a ⊗ₜ[R] b) = l a * r b := by
    rw [← hl, ← hr, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  convert e.bijective.comp (TensorProduct.equivFinsuppOfBasisRight (M := A) b).symm.bijective
    using 1
  funext a
  simp only [Function.comp_apply, TensorProduct.equivFinsuppOfBasisRight_symm_apply,
    map_finsuppSum, he, coefficients]

private theorem affineOpen_of_field {k : Type u} [Field k] (V : (Spec (.of k)).Opens) :
    IsAffineOpen V := by
  by_cases h : (default : Spec (.of k)) ∈ V
  · have he : V = ⊤ := top_unique fun x _ ↦ (Subsingleton.elim default x) ▸ h
    rw [he]
    exact isAffineOpen_top _
  · have he : V = ⊥ := bot_unique fun x hx ↦ (h ((Subsingleton.elim x default) ▸ hx)).elim
    rw [he]
    exact isAffineOpen_bot _

private theorem affineRectangle_pushout
    {S X T Y : Scheme.{u}} {p : X ⟶ S} {q : T ⟶ S} {l : Y ⟶ X} {r : Y ⟶ T}
    (H : IsPullback l r p q) (hS : IsAffine S) {V : X.Opens} {W : T.Opens} {U : Y.Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (hU : U = l ⁻¹ᵁ V ⊓ r ⁻¹ᵁ W) :
    IsPushout (p.appLE ⊤ V le_top) (q.appLE ⊤ W le_top)
      (l.appLE V U (hU.trans_le inf_le_left)) (r.appLE W U (hU.trans_le inf_le_right)) :=
  (isIso_pushoutSection_iff H le_top le_top hU).mp
    (isIso_pushoutSection_of_isAffineOpen H le_top le_top hU (isAffineOpen_top _) hW hV)

private theorem affineRectangle_isAffineOpen
    {S X T Y : Scheme.{u}} {p : X ⟶ S} {q : T ⟶ S} {l : Y ⟶ X} {r : Y ⟶ T}
    (H : IsPullback l r p q) [IsAffine S] {V : X.Opens} {W : T.Opens} {U : Y.Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (hU : U = l ⁻¹ᵁ V ⊓ r ⁻¹ᵁ W) :
    IsAffineOpen U := by
  have : IsAffine (⊤ : S.Opens) := isAffineOpen_top S
  have : IsAffine V := hV
  have : IsAffine W := hW
  exact .of_isIso (Scheme.Hom.isPullback_resLE H (US := ⊤)
    (by rw [Scheme.Hom.preimage_top]; exact le_top)
    (by rw [Scheme.Hom.preimage_top]; exact le_top) hU).isoPullback.hom

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
  (D : NodalNormalization p) (T : Over (Spec (.of k)))

/-- The intersection of the inverse images of two opens in the product over the field. -/
abbrev rectangle (V : X.Opens) (W : T.left.Opens) : (pullback p T.hom).Opens :=
  pullback.fst p T.hom ⁻¹ᵁ V ⊓ pullback.snd p T.hom ⁻¹ᵁ W

private theorem preimage_rectangle (i : Fin D.numComponents) (V : X.Opens) (W : T.left.Opens) :
    (D.pinching T).π i ⁻¹ᵁ rectangle T V W =
      rectangle T (p := D.c i) (D.ν i ⁻¹ᵁ V) W := by
  change D.baseChange i T ⁻¹ᵁ _ = _
  simp only [rectangle, Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, baseChange_fst,
    baseChange_snd]

private theorem node_rectangle (e : Fin D.numNodes) (V : X.Opens) (W : T.left.Opens) :
    (D.pinching T).N e (rectangle T V W) = T.hom ⁻¹ᵁ D.pinchingOverField.N e V ⊓ W := by
  simp only [rectangle, Pinching.N, Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage,
    pinching_τ_fst, pinching_τ_snd]
  rfl

private theorem affine_preimage (i : Fin D.numComponents) {V : X.Opens} (hV : IsAffineOpen V) :
    IsAffineOpen (D.ν i ⁻¹ᵁ V) := by
  let : IsFinite (D.ν i) := D.isFinite i
  exact hV.preimage _

/-- The equalizer description of functions on an affine rectangle, by expanding in a basis
of the section ring on its second factor. -/
theorem isPinchingOn_rectangle {V : X.Opens} {W : T.left.Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) :
    (D.pinching T).IsPinchingOn (rectangle T V W) := by
  classical
  let U := rectangle (p := p) T V W
  change (D.pinching T).IsPinchingOn U
  let l := (pullback.fst p T.hom).appLE V U inf_le_left
  let r := (pullback.snd p T.hom).appLE W U inf_le_right
  let lC (i : Fin D.numComponents) := (pullback.fst (D.c i) T.hom).appLE (D.ν i ⁻¹ᵁ V)
    ((D.pinching T).π i ⁻¹ᵁ U) ((D.preimage_rectangle T i V W).trans_le inf_le_left)
  let rC (i : Fin D.numComponents) := (pullback.snd (D.c i) T.hom).appLE W
    ((D.pinching T).π i ⁻¹ᵁ U) ((D.preimage_rectangle T i V W).trans_le inf_le_right)
  let lN (e : Fin D.numNodes) := T.hom.appLE (D.pinchingOverField.N e V)
    ((D.pinching T).N e U) ((D.node_rectangle T e V W).trans_le inf_le_left)
  let rN (e : Fin D.numNodes) := (𝟙 T.left : T.left ⟶ T.left).appLE W
    ((D.pinching T).N e U) ((D.node_rectangle T e V W).trans_le inf_le_right)
  let : Field Γ(Spec (.of k), ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField
      (Field.toIsField k)).toField
  let : Algebra Γ(Spec (.of k), ⊤) Γ(T.left, W) := (T.hom.appLE ⊤ W le_top).hom.toAlgebra
  let B := Module.Basis.ofVectorSpace Γ(Spec (.of k), ⊤) Γ(T.left, W)
  have hY : Function.Bijective (coefficients l r B) := coefficients_bijective
    (affineRectangle_pushout (IsPullback.of_hasPullback p T.hom) inferInstance hV hW rfl) B
  have hC (i : Fin D.numComponents) : Function.Bijective (coefficients (lC i) (rC i) B) :=
    coefficients_bijective (affineRectangle_pushout (IsPullback.of_hasPullback (D.c i) T.hom)
      inferInstance (D.affine_preimage i hV) hW (D.preimage_rectangle T i V W)) B
  have hN (e : Fin D.numNodes) : Function.Bijective (coefficients (lN e) (rN e) B) :=
    coefficients_bijective (affineRectangle_pushout (IsPullback.id_vert T.hom)
      inferInstance (affineOpen_of_field _) hW (D.node_rectangle T e V W)) B
  have hlC (i : Fin D.numComponents) : l ≫ ((D.pinching T).π i).app U =
      (D.ν i).app V ≫ lC i := by
    dsimp only [l, lC, pinching]
    rw [(D.baseChange i T).app_eq_appLE, (D.ν i).app_eq_appLE,
      Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact Pinching.Map.appLE_eq_of_eq (D.baseChange_fst T i) _ _
  have hrC (i : Fin D.numComponents) : r ≫ ((D.pinching T).π i).app U = rC i := by
    dsimp only [r, rC, pinching]
    rw [(D.baseChange i T).app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact Pinching.Map.appLE_eq_of_eq (D.baseChange_snd i T) _ _
  have hlN (b : Bool) (e : Fin D.numNodes) :
      lC (D.branch b e) ≫ (D.pinching T).ev b e U = D.pinchingOverField.ev b e V ≫ lN e := by
    dsimp only [lC, lN, Pinching.ev, pinching, pinchingOverField]
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact Pinching.Map.appLE_eq_of_eq (D.branchSection_fst T b e) _ _
  have hrN (b : Bool) (e : Fin D.numNodes) :
      rC (D.branch b e) ≫ (D.pinching T).ev b e U = rN e := by
    dsimp only [rC, rN, Pinching.ev, pinching]
    rw [Scheme.Hom.appLE_comp_appLE]
    exact Pinching.Map.appLE_eq_of_eq (D.branchSection_snd T b e) _ _
  have hV' := D.isPinching_overField V
  refine ⟨?_, ?_⟩
  · intro f f' hf
    obtain ⟨a, rfl⟩ := hY.surjective f
    obtain ⟨a', rfl⟩ := hY.surjective f'
    congr 1
    ext j
    apply hV'.app_injective
    funext i
    have hi := congrFun hf i
    change ((D.pinching T).π i).app U (coefficients l r B a) =
      ((D.pinching T).π i).app U (coefficients l r B a') at hi
    rw [coefficients_map _ _ (hlC i) (hrC i), coefficients_map _ _ (hlC i) (hrC i)] at hi
    exact DFunLike.congr_fun ((hC i).injective hi) j
  · intro g hg
    choose a ha using fun i ↦ (hC i).surjective (g i)
    have he (e : Fin D.numNodes) (j : Module.Basis.ofVectorSpaceIndex
        Γ(Spec (.of k), ⊤) Γ(T.left, W)) :
        D.pinchingOverField.ev false e V (a _ j) = D.pinchingOverField.ev true e V (a _ j) := by
      have hh := hg e
      rw [← ha (D.branch false e), ← ha (D.branch true e),
        coefficients_map _ _ (hlN false e) (hrN false e),
        coefficients_map _ _ (hlN true e) (hrN true e)] at hh
      exact DFunLike.congr_fun ((hN e).injective hh) j
    choose f hf using fun j ↦ hV'.exists_app_eq (fun i ↦ a i j) (fun e ↦ he e j)
    let m : _ →₀ Γ(X, V) := Finsupp.onFinset (Finset.univ.biUnion fun i ↦ (a i).support) f (by
      intro j hj
      contrapose! hj
      apply hV'.app_injective
      funext i
      change (D.ν i).app V (f j) = (D.ν i).app V 0
      rw [hf]
      have hji : j ∉ (a i).support := fun hm ↦ hj (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩)
      simpa only [map_zero] using Finsupp.notMem_support_iff.mp hji)
    refine ⟨coefficients l r B m, fun i ↦ ?_⟩
    rw [coefficients_map _ _ (hlC i) (hrC i), ← ha i]
    congr 1
    ext j
    exact hf j i

/-- The pinching equalizer holds on every open after arbitrary base change over the field. -/
theorem isPinching : (D.pinching T).IsPinching := by
  apply Pinching.isPinching_of_basis
  intro U x
  obtain ⟨V, hV, hxV, _⟩ := exists_isAffineOpen_mem_and_subset
    (show pullback.fst p T.hom x.1 ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨W, hW, hxW, _⟩ := exists_isAffineOpen_mem_and_subset
    (show pullback.snd p T.hom x.1 ∈ (⊤ : T.left.Opens) from trivial)
  have hR : IsAffineOpen (rectangle T V W) :=
    affineRectangle_isAffineOpen (IsPullback.of_hasPullback p T.hom) hV hW rfl
  have hC (i : Fin D.numComponents) :
      IsAffineOpen ((D.pinching T).π i ⁻¹ᵁ rectangle T V W) :=
    affineRectangle_isAffineOpen (IsPullback.of_hasPullback (D.c i) T.hom)
      (D.affine_preimage i hV) hW (D.preimage_rectangle T i V W)
  have hN (e : Fin D.numNodes) : IsAffineOpen ((D.pinching T).N e (rectangle T V W)) :=
    affineRectangle_isAffineOpen (IsPullback.id_vert T.hom)
      (affineOpen_of_field _) hW (D.node_rectangle T e V W)
  obtain ⟨d, hdU, hxd⟩ := hR.exists_basicOpen_le x (show x.1 ∈ rectangle T V W from ⟨hxV, hxW⟩)
  exact ⟨_, hdU, hxd, (D.pinching T).isPinchingOn_basicOpen
    (D.isPinchingOn_rectangle T hV hW) hR hC hN d⟩

end Langlands.AbelianScheme.NodalNormalization
