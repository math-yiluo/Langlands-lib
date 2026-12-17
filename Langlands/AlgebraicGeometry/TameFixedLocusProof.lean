import Langlands.AlgebraicGeometry.TameFixedLocus
import Langlands.AbelianScheme.TorsionFiniteEtale
import Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.FieldPoints
import Mathlib.Tactic.LinearCombination

/-! # The fixed locus of a tame automorphism -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Langlands.AlgebraicGeometry
namespace TameFixedLocus

/-- A normalized sum of lifts across a square-zero ideal is again an algebra map. -/
private lemma average {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {n : ℕ} (hn : IsUnit (n : R))
    (I : Ideal B) (hI : I ^ 2 = ⊥) (f : A →ₐ[R] B ⧸ I) (g : ℕ → A →ₐ[R] B)
    (hg : ∀ i, (Ideal.Quotient.mkₐ R I).comp (g i) = f) :
    ∃ (c : B) (k : A →ₐ[R] B), (Ideal.Quotient.mkₐ R I).comp k = f ∧
      ∀ x, k x = c * ∑ i ∈ Finset.range n, g i x := by
  have hu : IsUnit (n : B) := by simpa using hn.map (algebraMap R B)
  let c : B := ↑hu.unit⁻¹
  have hc : c * (n : B) = 1 := hu.unit.inv_mul
  have hscale (v : B) : c * (n • v) = v := by
    rw [nsmul_eq_mul, ← mul_assoc, hc, one_mul]
  let k (x : A) := c * ∑ i ∈ Finset.range n, g i x
  let q := Ideal.Quotient.mkₐ R I
  have hred (x : A) : q (k x) = f x := by
    have hq (i : ℕ) : q (g i x) = f x := AlgHom.congr_fun (hg i) x
    simp only [k, map_mul, map_sum, hq, Finset.sum_const, Finset.card_range]
    rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast q, ← map_mul, hc, map_one, one_mul]
  have hprod {x y : A} {a b : B} (ha : q a = f x) (hb : q b = f y) :
      a * b = a * g 0 y + g 0 x * b - g 0 x * g 0 y := by
    have hd {t : A} {z : B} (h : q z = f t) : z - g 0 t ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change q (z - g 0 t) = 0
      rw [map_sub, h, sub_eq_zero]
      exact (AlgHom.congr_fun (hg 0) t).symm
    have he := SquareZero.mul_eq_zero I hI (hd ha) (hd hb)
    linear_combination he
  have hmul (x y : A) : k (x * y) = k x * k y := by
    have h (i : ℕ) : g i (x * y) =
        g i x * g 0 y + g 0 x * g i y - g 0 x * g 0 y := by
      rw [map_mul]
      exact hprod (AlgHom.congr_fun (hg i) x) (AlgHom.congr_fun (hg i) y)
    rw [hprod (hred x) (hred y)]
    simp only [k, h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, mul_sub, hscale, mul_add]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  refine ⟨c, { toFun := k
               map_one' := by simp [k, hc]
               map_zero' := by simp [k]
               map_add' := by intros; simp [k, Finset.sum_add_distrib, mul_add]
               map_mul' := hmul
               commutes' := by intro r; simp only [k, AlgHom.commutes, Finset.sum_const,
                 Finset.card_range, hscale] }, AlgHom.ext hred, fun _ => rfl⟩

variable {S : Scheme.{u}} {S₀ : S.Opens} (hS₀ : IsAffineOpen S₀) {Y : Over S}

/-- Express a morphism taking one chart into another by a map of their coordinate rings. -/
private lemma chartMap (U V : Chart S₀ Y) (a : Y ⟶ Y) (ha : U.U ≤ a.left ⁻¹ᵁ V.U) :
    ∃ β : V.Ring →ₐ[Γ(S, S₀)] U.Ring,
      ∀ {B : Type u} [CommRing B] [Algebra Γ(S, S₀) B] (g : U.Ring →ₐ[Γ(S, S₀)] B),
        V.pt hS₀ (g.comp β) = U.pt hS₀ g ≫ a := by
  let e := AlgHom.id Γ(S, S₀) U.Ring
  have hr : Set.range (U.pt hS₀ e ≫ a).left ⊆ V.U := by
    rintro _ ⟨z, rfl⟩
    rw [Over.comp_left, Scheme.Hom.comp_apply]
    exact ha (U.range_pt hS₀ e ⟨z, rfl⟩)
  obtain ⟨β, hβ⟩ := V.exists_pt hS₀ _ hr
  refine ⟨β, ?_⟩
  intro B _ _ g
  rw [← V.testHom_comp_pt, hβ, ← Category.assoc, U.testHom_comp_pt, AlgHom.comp_id]

/-- Lifts of the same point still take values in any chart containing its image. -/
private lemma liftInChart (U : Chart S₀ Y) {B : Type u} [CommRing B] [Algebra Γ(S, S₀) B]
    {I : Ideal B} (hI : I ^ 2 = ⊥) (f : U.Ring →ₐ[Γ(S, S₀)] B ⧸ I)
    (x : testObj hS₀ B ⟶ Y) (hx : testHom hS₀ (Ideal.Quotient.mkₐ Γ(S, S₀) I) ≫ x =
      U.pt hS₀ f) :
    ∃ g : U.Ring →ₐ[Γ(S, S₀)] B, U.pt hS₀ g = x ∧ (Ideal.Quotient.mkₐ Γ(S, S₀) I).comp g = f := by
  have hr : Set.range x.left ⊆ U.U := by
    rw [← range_testHom_comp hS₀ (Ideal.Quotient.mkₐ Γ(S, S₀) I)
      (Ideal.Quotient.mkₐ_surjective _ I) (SquareZero.isNilpotent_ker_mk hI) x, hx]
    exact U.range_pt hS₀ f
  obtain ⟨g, rfl⟩ := U.exists_pt hS₀ x hr
  exact ⟨g, rfl, U.pt_injective hS₀ (by rw [← U.testHom_comp_pt, hx])⟩

/-- Cyclic translation permutes the terms of the average. The comparison of the
translated point and the original one is made in the larger chart `V`. -/
private lemma fixedLift (σ : Aut Y) {n : ℕ} (hσ : σ ^ n = 1) (hn : IsUnit (n : Γ(S, S₀)))
    (U V : Chart S₀ Y) (hUV : U.U ≤ V.U) (hσV : U.U ≤ σ.asIso.hom.left ⁻¹ᵁ V.U)
    [Algebra.FormallySmooth Γ(S, S₀) U.Ring]
    {B : Type u} [CommRing B] [Algebra Γ(S, S₀) B] (I : Ideal B) (hI : I ^ 2 = ⊥)
    (f : U.Ring →ₐ[Γ(S, S₀)] B ⧸ I) (hf : U.pt hS₀ f ≫ σ.asIso.hom = U.pt hS₀ f) :
    ∃ y : testObj hS₀ B ⟶ Y, testHom hS₀ (Ideal.Quotient.mkₐ Γ(S, S₀) I) ≫ y =
      U.pt hS₀ f ∧ y ≫ σ.asIso.hom = y := by
  let q := Ideal.Quotient.mkₐ Γ(S, S₀) I
  obtain ⟨a, ha⟩ := Algebra.FormallySmooth.exists_lift I ⟨2, hI⟩ f
  let x (i : ℕ) := U.pt hS₀ a ≫ (σ ^ i).asIso.hom
  have hx (i : ℕ) : x (i + 1) = x i ≫ σ.asIso.hom := by
    simp only [x, pow_succ', Aut.mul_asIso, Iso.trans_hom, Category.assoc]
  have hred (i : ℕ) : testHom hS₀ q ≫ x i = U.pt hS₀ f := by
    induction i with
    | zero =>
      simp only [x, pow_zero, Aut.one_asIso, Iso.refl_hom, Category.comp_id, q]
      rw [U.testHom_comp_pt, ha]
    | succ i ih => rw [hx, ← Category.assoc, ih, hf]
  choose g hg hgq using fun i => liftInChart hS₀ U hI f (x i) (hred i)
  obtain ⟨c, k, hk, havg⟩ := average hn I hI f g hgq
  refine ⟨U.pt hS₀ k, by rw [U.testHom_comp_pt, hk], ?_⟩
  obtain ⟨β, hβ⟩ := chartMap hS₀ U V σ.asIso.hom hσV
  obtain ⟨γ, hγ⟩ := chartMap hS₀ U V (𝟙 Y) (by simpa using hUV)
  have hshift (i : ℕ) : (g i).comp β = (g (i + 1)).comp γ := by
    apply V.pt_injective hS₀
    rw [hβ, hγ, hg, hg, hx, Category.comp_id]
  have hperiod : g n = g 0 := by
    apply U.pt_injective hS₀
    rw [hg, hg]
    simp only [x, hσ, pow_zero]
  have he : k.comp β = k.comp γ := by
    apply AlgHom.ext
    intro t
    simp only [AlgHom.comp_apply, havg]
    congr 1
    have hs (i : ℕ) : g i (β t) = g (i + 1) (γ t) := AlgHom.congr_fun (hshift i) t
    simp only [hs]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun i => g i (γ t)), hperiod, sub_self]
  rw [← hβ, he, hγ, Category.comp_id]

variable (σ : Aut Y)

private lemma condition :
    equalizer.ι σ.asIso.hom (𝟙 Y) ≫ σ.asIso.hom = equalizer.ι σ.asIso.hom (𝟙 Y) := by
  rw [equalizer.condition, Category.comp_id]

include hS₀ in
private lemma chartFormallySmooth {n : ℕ} (hσ : σ ^ n = 1) (hn : IsUnit (n : Γ(S, S₀)))
    (U V : Chart S₀ Y) (hUV : U.U ≤ V.U) (hσV : U.U ≤ σ.asIso.hom.left ⁻¹ᵁ V.U)
    [Algebra.FormallySmooth Γ(S, S₀) U.Ring]
    (W : Chart S₀ (equalizer σ.asIso.hom (𝟙 Y)))
    (hWU : W.U ≤ (equalizer.ι σ.asIso.hom (𝟙 Y)).left ⁻¹ᵁ U.U) :
    Algebra.FormallySmooth Γ(S, S₀) W.Ring := by
  let j := equalizer.ι σ.asIso.hom (𝟙 Y)
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f => ?_
  have hr : Set.range (W.pt hS₀ f ≫ j).left ⊆ U.U := by
    rintro _ ⟨z, rfl⟩
    rw [Over.comp_left, Scheme.Hom.comp_apply]
    exact hWU (W.range_pt hS₀ f ⟨z, rfl⟩)
  obtain ⟨a, ha⟩ := U.exists_pt hS₀ _ hr
  have hfixed : U.pt hS₀ a ≫ σ.asIso.hom = U.pt hS₀ a := by
    rw [ha, Category.assoc, condition]
  obtain ⟨y, hy, hyσ⟩ := fixedLift hS₀ σ hσ hn U V hUV hσV I hI a hfixed
  let z := equalizer.lift y (hyσ.trans (Category.comp_id y).symm)
  have hz : testHom hS₀ (Ideal.Quotient.mkₐ Γ(S, S₀) I) ≫ z = W.pt hS₀ f := by
    apply (cancel_mono j).mp
    rw [Category.assoc, show z ≫ j = y from equalizer.lift_ι _ _, hy, ha]
  obtain ⟨g, -, hg⟩ := liftInChart hS₀ W hI f z hz
  exact ⟨g, hg⟩

/-- The inclusion is the base change of the diagonal of `Y` over `S`. -/
private lemma finitePresentation [Smooth Y.hom] :
    LocallyOfFinitePresentation (equalizer σ.asIso.hom (𝟙 Y)).hom := by
  have hdiag : LocallyOfFinitePresentation (pullback.diagonal Y.hom) := by
    have : LocallyOfFinitePresentation (pullback.diagonal Y.hom ≫ pullback.fst Y.hom Y.hom) := by
      rw [pullback.diagonal_fst]
      infer_instance
    exact locallyOfFinitePresentation_of_comp _ (pullback.fst Y.hom Y.hom)
  have : LocallyOfFinitePresentation (equalizer.ι σ.asIso.hom (𝟙 Y)).left := by
    refine MorphismProperty.of_isPullback
      ((isPullback_equalizer_prod σ.asIso.hom (𝟙 Y)).map (Over.forget _)).flip ?_
    refine @locallyOfFinitePresentation_of_comp _ _ _ _ (Over.prodLeftIsoPullback Y Y).hom
      ?_ inferInstance
    convert! hdiag
    ext1 <;> simp [← Over.comp_left]
  rw [← Over.w (equalizer.ι σ.asIso.hom (𝟙 Y))]
  infer_instance

private lemma smooth [Smooth Y.hom] {n : ℕ} (hσ : σ ^ n = 1) (hn : IsUnit (n : Γ(S, ⊤))) :
    Smooth (equalizer σ.asIso.hom (𝟙 Y)).hom := by
  let E := equalizer σ.asIso.hom (𝟙 Y)
  let j : E ⟶ Y := equalizer.ι σ.asIso.hom (𝟙 Y)
  rw [HasRingHomProperty.iff_exists_appLE (P := @Smooth)
    (RingHom.Smooth.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.Smooth.holdsForLocalizationAway).left]
  intro x
  obtain ⟨S₀, hS₀, hxS, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := E.hom x) (U := ⊤) trivial
  have hxY : j.left x ∈ Y.hom ⁻¹ᵁ S₀ := by
    change Y.hom (j.left x) ∈ S₀
    rwa [← Scheme.Hom.comp_apply, Over.w]
  obtain ⟨V, hV, hxV, hVS⟩ := exists_isAffineOpen_mem_and_subset hxY
  have hxσ : σ.asIso.hom.left (j.left x) = j.left x :=
    congrArg (fun f : E ⟶ Y => f.left x) (condition σ)
  obtain ⟨U, hU, hxU, hsub⟩ := exists_isAffineOpen_mem_and_subset
    (x := j.left x) (U := V ⊓ σ.asIso.hom.left ⁻¹ᵁ V)
    (TopologicalSpace.Opens.mem_inf.mpr ⟨hxV, show σ.asIso.hom.left (j.left x) ∈ V by rwa [hxσ]⟩)
  have hUV : U ≤ V := hsub.trans inf_le_left
  have hUS := hUV.trans hVS
  obtain ⟨W, hW, hxW, hWU⟩ :=
    exists_isAffineOpen_mem_and_subset (x := x) (U := j.left ⁻¹ᵁ U) hxU
  have hWS : W ≤ E.hom ⁻¹ᵁ S₀ := by
    intro w hw
    have h : Y.hom (j.left w) ∈ S₀ := hUS (hWU hw)
    rwa [← Scheme.Hom.comp_apply, Over.w] at h
  refine ⟨⟨S₀, hS₀⟩, ⟨W, hW⟩, hxW, hWS, ?_⟩
  let cU : Chart S₀ Y := ⟨U, hU, hUS⟩
  let cV : Chart S₀ Y := ⟨V, hV, hVS⟩
  let cW : Chart S₀ E := ⟨W, hW, hWS⟩
  have hn₀ : IsUnit (n : Γ(S, S₀)) := by
    simpa using hn.map (S.presheaf.map (homOfLE le_top).op).hom
  have : Algebra.Smooth Γ(S, S₀) cU.Ring := Y.hom.smooth_appLE hS₀ hU hUS
  have : LocallyOfFinitePresentation E.hom := finitePresentation σ
  have : Algebra.FinitePresentation Γ(S, S₀) cW.Ring := E.hom.finitePresentation_appLE hS₀ hW hWS
  have : Algebra.FormallySmooth Γ(S, S₀) cW.Ring :=
    chartFormallySmooth hS₀ σ hσ hn₀ cU cV hUV (hsub.trans inf_le_right) cW hWU
  exact (RingHom.smooth_algebraMap (R := Γ(S, S₀)) (S := cW.Ring)).mpr
    ⟨inferInstance, inferInstance⟩

end TameFixedLocus

/-- The fixed locus is smooth and proper and its clopen image detects fixed geometric lifts. -/
theorem tameFixedLocus : TameFixedLocusStatement.{u} := by
  intro S Y _ _ σ n _ hσ hn
  let E := equalizer σ.asIso.hom (𝟙 Y)
  let j : E ⟶ Y := equalizer.ι σ.asIso.hom (𝟙 Y)
  have hs : Smooth E.hom := TameFixedLocus.smooth σ hσ hn
  have hp : IsProper E.hom := by
    rw [← Over.w j]
    infer_instance
  refine ⟨hs, hp, ⟨E.hom.isClosedMap.isClosed_range, E.hom.isOpenMap.isOpen_range⟩, ?_⟩
  intro Ω _ _ s
  constructor
  · intro h
    obtain ⟨p, hp⟩ := LangWeil.SpaceFamily.exists_lift_of_mem_range E.hom s
      (h ⟨IsLocalRing.closedPoint Ω, rfl⟩)
    have hj : j.left ≫ σ.asIso.hom.left = j.left :=
      congrArg (fun f : E ⟶ Y => f.left) (TameFixedLocus.condition σ)
    exact ⟨p ≫ j.left, by rw [Category.assoc, Over.w, hp], by rw [Category.assoc, hj]⟩
  · rintro ⟨y, hy, hfix⟩
    let t : Over.mk s ⟶ Y := Over.homMk y hy
    have ht : t ≫ σ.asIso.hom = t ≫ 𝟙 Y := by
      rw [Category.comp_id]
      exact Over.OverMorphism.ext hfix
    let p := equalizer.lift t ht
    rintro _ ⟨w, rfl⟩
    exact ⟨p.left w, by rw [← Scheme.Hom.comp_apply, Over.w]; rfl⟩

end Langlands.AlgebraicGeometry
