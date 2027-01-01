import Langlands.GroupScheme.Lie.CentralDerivedSumStatement
import Langlands.GroupScheme.Lie.SmoothIsogenyDimension
import Langlands.GroupScheme.Lie.SmoothDifferential
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.AntiAffineQuotientAssembly
import Langlands.GroupScheme.Reductive.MaximalCentralTorusFieldMultiplication

/-! # Commuting tangent summands of a reductive group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Lie

open scoped FieldLie

variable {K : Type u} [Field K] {G H Z D : GroupScheme (Spec (CommRingCat.of K))}

set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-- In characteristic zero the actual differential of an isogeny onto a smooth
    affine group is bijective. -/
theorem targetMapLinear_bijective_of_isogeny [CharZero K]
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (q : H ⟶ G) (hq : IsIsogeny q) : Function.Bijective (targetMapLinear q K) := by
  have : IsFinite q.hom.hom.left := hq.1
  have : Flat q.hom.hom.left := hq.2.1
  have : Surjective q.hom.hom.left := hq.2.2
  have : IsFinite (kernel q).X.hom :=
    MorphismProperty.of_isPullback (kernel_isPullback_scheme q) hq.1
  have : Smooth (kernel q).X.hom := affineCartierSmooth K _ inferInstance inferInstance
  have hsm := FpqcHomDescent.smooth_of_smooth_kernel q
  have : Smooth H.X.hom := by rw [← Over.w q.hom.hom]; infer_instance
  have hs := targetMapLinear_surjective_of_smooth q K hsm
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_kernel_eq_of_isogeny q hq)).mpr hs, hs⟩

/-- The full center and the actual derived subgroup multiply by a central isogeny. -/
theorem centralIsogeny_center_derived (z : Z ⟶ G) (d : D ⟶ G)
    (hz : IsSchemeTheoreticCenter z) (hd : IsDerivedSubgroup d)
    (hG : IsConnectedReductive G) (hD : HasFiniteCenter D) :
    IsCentralIsogeny (commutingSubgroupMultiplicationHom z d (hz.isCentral.commute_values d)) := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  have : IsClosedImmersion d.hom.hom.left := hd.1
  have : Mono d.hom.hom := Over.mono_of_mono_left _
  obtain ⟨T, t, _, _, _, _, ht, hs⟩ := reductiveCentralTorusSurjectivity K G D d hG hd
  have ht' := (isCentral_iff_range_le_center t).mp ht
  have hsurj := surjective_subgroupMultiplication_of_factors z d t d
    (hz.isRepresentedBy.factorHom t ht') (𝟙 D)
    (hz.isRepresentedBy.factorHom_comp _ _) (Category.id_comp d) hs
  exact isCentralIsogeny_commutingSubgroupMultiplicationHom_of_finite_kernel
    z d hz.1 hd.1 (hz.isCentral.commute_values d) hsurj
    (kernel_commutingSubgroupMultiplicationHom_isFinite_of_right_finiteCenter
      z d (hz.isCentral.commute_values d) hz.1 hD)

namespace CentralDerived

theorem map_bracket [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
    (q : H ⟶ G) (x y : Additive (lieKernel H K)) :
    targetMapLinear q K ⁅x, y⁆ = ⁅targetMapLinear q K x, targetMapLinear q K y⁆ :=
  targetMapLinear_lie (R := CommRingCat.of K) (A := K) q x y

section Binary

variable [IsAffineHom Z.X.hom] [IsAffineHom D.X.hom] [hZD : IsAffineHom (Z ⊗ D).X.hom]

theorem proj_bijective : Function.Bijective (fun x : Additive (lieKernel (Z ⊗ D) K) =>
    (targetMapLinear (fst Z D) K x, targetMapLinear (snd Z D) K x)) := by
  constructor
  · intro x y h
    refine Additive.toMul.injective (Subtype.ext ?_)
    apply (productPointsEquiv Z D _).injective
    exact Prod.ext (congrArg (fun v => v.1.toMul.val) h) (congrArg (fun v => v.2.toMul.val) h)
  · rintro ⟨x, y⟩
    let w := (productPointsEquiv Z D _).symm (x.toMul.val, y.toMul.val)
    have hw := (productPointsEquiv Z D _).apply_symm_apply (x.toMul.val, y.toMul.val)
    have hx : w ≫ (fst Z D).hom.hom = x.toMul.val := congrArg Prod.fst hw
    have hy : w ≫ (snd Z D).hom.hom = y.toMul.val := congrArg Prod.snd hw
    have h : reduction (Z ⊗ D) w = 1 := by
      apply (productPointsEquiv Z D _).injective
      rw [map_one]
      apply Prod.ext
      · change reduction (Z ⊗ D) w ≫ (fst Z D).hom.hom = 1
        rw [← reduction_comp_hom, hx]
        exact x.toMul.property
      · change reduction (Z ⊗ D) w ≫ (snd Z D).hom.hom = 1
        rw [← reduction_comp_hom, hy]
        exact y.toMul.property
    exact ⟨Additive.ofMul ⟨w, h⟩, Prod.ext (Additive.toMul.injective (Subtype.ext hx))
      (Additive.toMul.injective (Subtype.ext hy))⟩

variable [IsAffineHom G.X.hom]

theorem product_differential (z : Z ⟶ G) (d : D ⟶ G)
    (hz : IsSchemeTheoreticCenter z) (v : Additive (lieKernel (Z ⊗ D) K)) :
    targetMapLinear (commutingSubgroupMultiplicationHom z d (hz.isCentral.commute_values d)) K v =
      targetMapLinear z K (targetMapLinear (fst Z D) K v) +
      targetMapLinear d K (targetMapLinear (snd Z D) K v) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change v.toMul.val ≫ subgroupMultiplication z d =
    ((v.toMul.val ≫ fst Z.X D.X) ≫ z.hom.hom) * ((v.toMul.val ≫ snd Z.X D.X) ≫ d.hom.hom)
  rw [subgroupMultiplication, MonObj.comp_mul, Category.assoc, Category.assoc]

include hZD in
theorem product_commute (z : Z ⟶ G) (d : D ⟶ G) (hz : IsSchemeTheoreticCenter z)
    (x : Additive (lieKernel D K)) (y : Additive (lieKernel Z K)) :
    ⁅targetMapLinear d K x, targetMapLinear z K y⁆ = 0 := by
  let m := commutingSubgroupMultiplicationHom z d (hz.isCentral.commute_values d)
  have hb := proj_bijective (Z := Z) (D := D)
  obtain ⟨u, hu⟩ := hb.2 (0, x)
  obtain ⟨v, hv⟩ := hb.2 (y, 0)
  obtain ⟨hu₁, hu₂⟩ := Prod.mk.inj hu
  obtain ⟨hv₁, hv₂⟩ := Prod.mk.inj hv
  have he : ⁅u, v⁆ = 0 := by
    apply hb.1
    dsimp only
    rw [map_bracket, map_bracket, hu₁, hv₂, zero_lie, lie_zero,
      map_zero, map_zero]
  have hx : targetMapLinear m K u = targetMapLinear d K x := by
    rw [product_differential z d hz, hu₁, hu₂, map_zero, zero_add]
  have hy : targetMapLinear m K v = targetMapLinear z K y := by
    rw [product_differential z d hz, hv₁, hv₂, map_zero, add_zero]
  rw [← hx, ← hy, ← map_bracket, he, map_zero]

include hZD in
theorem sum_bijective [CharZero K] [Smooth G.X.hom]
    (z : Z ⟶ G) (d : D ⟶ G) (hz : IsSchemeTheoreticCenter z)
    (hm : IsIsogeny (commutingSubgroupMultiplicationHom z d (hz.isCentral.commute_values d))) :
    Function.Bijective ((targetMapLinear z K).coprod (targetMapLinear d K)) := by
  apply (Function.Bijective.of_comp_iff _ (proj_bijective (Z := Z) (D := D))).mp
  let m := commutingSubgroupMultiplicationHom z d (hz.isCentral.commute_values d)
  convert targetMapLinear_bijective_of_isogeny m hm using 1
  funext v
  exact (product_differential z d hz v).symm

end Binary

section Many

variable {I : Type u} [Fintype I] (C : I → GroupScheme (Spec (CommRingCat.of K)))
  [∀ i, IsAffineHom (C i).X.hom] [IsAffineHom (pi C).X.hom]

theorem proj_injective : Function.Injective (fun (v : Additive (lieKernel (pi C) K)) i =>
    targetMapLinear (Limits.Pi.π C i) K v) := by
  intro x y h
  refine Additive.toMul.injective (Subtype.ext ?_)
  apply (piPointsEquiv C _).injective
  funext i
  exact congrArg (fun v => v.toMul.val) (congrFun h i)

theorem proj_self (i : I) (x : Additive (lieKernel (C i) K)) :
    targetMapLinear (Limits.Pi.π C i) K (targetMapLinear (piFactorInclusionHom C i) K x) = x := by
  refine Additive.toMul.injective (Subtype.ext ?_)
  exact piFactorInclusionHom_points_self C i x.toMul.val

theorem proj_ne (i j : I) (h : i ≠ j) (x : Additive (lieKernel (C i) K)) :
    targetMapLinear (Limits.Pi.π C j) K (targetMapLinear (piFactorInclusionHom C i) K x) = 0 := by
  refine Additive.toMul.injective (Subtype.ext ?_)
  exact piFactorInclusionHom_points_ne C i j h x.toMul.val

theorem sum_factors_bijective : Function.Bijective
    (fun x : ∀ i, Additive (lieKernel (C i) K) => ∑ i, targetMapLinear (piFactorInclusionHom C i) K (x i)) := by
  classical
  have hj : Function.LeftInverse (fun (v : Additive (lieKernel (pi C) K)) i =>
      targetMapLinear (Limits.Pi.π C i) K v)
      (fun x : ∀ i, Additive (lieKernel (C i) K) => ∑ i, targetMapLinear (piFactorInclusionHom C i) K (x i)) := by
    intro x
    funext i
    dsimp only
    rw [map_sum, Finset.sum_eq_single i]
    · exact proj_self C i _
    · exact fun j _ hji => proj_ne C j i hji _
    · simp
  exact ⟨hj.injective, fun x => ⟨_, proj_injective C (hj (fun i => targetMapLinear (Limits.Pi.π C i) K x))⟩⟩

theorem factors_commute (i j : I) (h : i ≠ j) (x : Additive (lieKernel (C i) K))
    (y : Additive (lieKernel (C j) K)) :
    ⁅targetMapLinear (piFactorInclusionHom C i) K x, targetMapLinear (piFactorInclusionHom C j) K y⁆ = 0 := by
  apply proj_injective C
  funext k
  dsimp only
  rw [map_bracket, map_zero]
  by_cases hik : i = k
  · subst k
    rw [proj_ne C j i h.symm, lie_zero]
  · rw [proj_ne C i k hik, zero_lie]

theorem sum_equiv :
    ∃ e : (∀ i, Additive (lieKernel (C i) K)) ≃ₗ[K] Additive (lieKernel (pi C) K),
      ∀ x, e x = ∑ i, targetMapLinear (piFactorInclusionHom C i) K (x i) := by
  let f : (∀ i, Additive (lieKernel (C i) K)) →ₗ[K] Additive (lieKernel (pi C) K) :=
    ∑ i, (targetMapLinear (piFactorInclusionHom C i) K).comp (LinearMap.proj i)
  have hf (x : ∀ i, Additive (lieKernel (C i) K)) :
      f x = ∑ i, targetMapLinear (piFactorInclusionHom C i) K (x i) := by
    simp only [f, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  have hb : Function.Bijective f := by
    rw [funext hf]
    exact sum_factors_bijective C
  exact ⟨LinearEquiv.ofBijective f hb, hf⟩

end Many

theorem map_comp [IsAffineHom H.X.hom] [IsAffineHom D.X.hom] [IsAffineHom G.X.hom]
    (q : H ⟶ D) (d : D ⟶ G) (x : Additive (lieKernel H K)) :
    targetMapLinear (q ≫ d) K x = targetMapLinear d K (targetMapLinear q K x) := by
  refine Additive.toMul.injective (Subtype.ext ?_)
  exact (Category.assoc _ _ _).symm

end CentralDerived

open CentralDerived

/-- Tangent decomposition by the full center and the factors of the simply connected
    cover of the derived group, with the specified inclusion maps. -/
theorem centralDerivedSum : CentralDerivedSumStatement.{u} := by
  intro K _ _ G Z D _ _ I _ C _ z d p hz h
  have hD := h.isSimplyConnectedCover.isSemisimple
  have : IsAffineHom D.X.hom := hD.isConnectedReductive.isAffineHom
  have : Smooth D.X.hom := hD.isConnectedReductive.smooth
  have : Smooth G.X.hom := h.isConnectedReductive.smooth
  have : IsAffineHom (pi C).X.hom :=
    h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  have hd : IsClosedImmersion d.hom.hom.left := h.isDerivedSubgroup.1
  have : Mono d.hom.hom := Over.mono_of_mono_left _
  have hm := (centralIsogeny_center_derived z d hz h.isDerivedSubgroup
    h.isConnectedReductive hD.hasFiniteCenter).isIsogeny
  let m := commutingSubgroupMultiplicationHom z d (hz.isCentral.commute_values d)
  have : IsFinite m.hom.hom.left := hm.1
  have : IsAffineHom (Z ⊗ D).X.hom := by rw [← Over.w m.hom.hom]; infer_instance
  have hp := targetMapLinear_bijective_of_isogeny p
    h.isSimplyConnectedCover.isCentralIsogeny.isIsogeny
  have hb (i : I) (x : Additive (lieKernel (C i) K)) :
      targetMapLinear (piFactorInclusionHom C i ≫ p ≫ d) K x =
      targetMapLinear d K (targetMapLinear p K (targetMapLinear (piFactorInclusionHom C i) K x)) := by
    rw [map_comp, map_comp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨e, he⟩ := sum_equiv C
    let r := e.trans (LinearEquiv.ofBijective (targetMapLinear p K) hp)
    let s := LinearEquiv.ofBijective _ (sum_bijective z d hz hm)
    refine ⟨((LinearEquiv.refl K (Additive (lieKernel Z K))).prodCongr r).trans s, ?_⟩
    intro v
    change targetMapLinear z K v.1 + targetMapLinear d K (targetMapLinear p K (e v.2)) = _
    rw [he, map_sum, map_sum]
    simp only [hb]
  · intro i x y hxy
    rw [hb, hb] at hxy
    have he := hp.1 (targetMapLinear_injective d K hxy)
    exact (Function.LeftInverse.injective (proj_self C i)) he
  · intro i x y
    rw [hb]
    exact product_commute z d hz _ _
  · intro i j hij x y
    rw [hb, hb, ← map_bracket, ← map_bracket, factors_commute C i j hij, map_zero, map_zero]

end Langlands.GroupScheme.Lie
