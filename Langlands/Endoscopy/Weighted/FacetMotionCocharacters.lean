import Langlands.Endoscopy.Weighted.FacetMotionExtension
import Langlands.Endoscopy.Weighted.FacetNormalizerMotion
import Langlands.Endoscopy.Weighted.FacetProjectionProof
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.Rational.NormalizerPointsInfiniteFieldProof

/-! # Motion on the rational apartment from conjugation of split cocharacters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj RationalLie GeometricLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {R R₀ : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {g : rationalPoints C.G}
  {x y : ToralPoint D ℚ} {l l' : D.X →ₗ[ℤ] ℤ}

local notation "K" => SeparableClosure F
local notation "π" => Units.map (RingHom.toMonoidHom (algebraMap F K)) (ClassFieldTheory.Local.localUniformizer F)
local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))

/-- Evaluation of the indicated cocharacter at the ground field uniformizer. -/
def EvaluatesCocharacter (C : Chart R P) (l : D.X →ₗ[ℤ] ℤ)
    (a : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) : Prop :=
  ∀ χ, Lie.characterValue (C.L.weight χ) a = π ^ l χ

/-- Conjugation of cocharacters, tested on their values at a uniformizer.
The uniformizer has infinite order, so this test sees the integral weights. -/
def MovesCocharacter (C : Chart R P) (g : rationalPoints C.G) (l l' : D.X →ₗ[ℤ] ℤ) : Prop :=
  ∃ a b, C.EvaluatesCocharacter l a ∧ C.EvaluatesCocharacter l' b ∧
    geometricPoint C.G g * C.point a * (geometricPoint C.G g)⁻¹ = C.point b

private theorem geometricPoint_constant (C : Chart R P) (g : rationalPoints C.G) :
    geometricPoint C.G g = C.G.constantPoint g
      ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F K))) := by
  change Lie.affineMap C.G (Algebra.ofId F K) ((ringTestSelfIso F).hom ≫ g) = _
  rw [Lie.affineMap_apply, ← Category.assoc, comp_eq_constantPoint]

theorem map_geometricPoint (C : Chart R P) (C₀ : Chart R₀ P) (j : C.G ⟶ C₀.G)
    (g : rationalPoints C.G) :
    geometricPoint C₀.G (rationalPoints.map j g) = geometricPoint C.G g ≫ j.hom.hom := by
  rw [geometricPoint_constant, geometricPoint_constant, rationalPoints.map_apply]
  exact (Category.assoc _ _ _).symm

/-- Conjugation in a restricted chart induces the same action in the ambient chart. -/
theorem MovesCocharacter.map {C₀ : Chart R₀ P} {h : R ⊆ R₀} {j : C.G ⟶ C₀.G}
    (hm : C.MovesCocharacter g l l') (hj : C₀.Restricts C h j) :
    C₀.MovesCocharacter (rationalPoints.map j g) l l' := by
  obtain ⟨a, b, ha, hb, he⟩ := hm
  obtain ⟨a₀, ha₀, ha₀'⟩ := hj.torus_reverse a
  obtain ⟨b₀, hb₀, hb₀'⟩ := hj.torus_reverse b
  refine ⟨a₀, b₀, fun χ => (ha₀' χ).trans (ha χ), fun χ => (hb₀' χ).trans (hb χ), ?_⟩
  rw [← ha₀, ← hb₀, map_geometricPoint C C₀ j g, ← GrpObj.inv_comp, ← MonObj.mul_comp, ← MonObj.mul_comp, he]

/-- Every transport-fixed integral character pairing is carried by a
normalizer to another transport-fixed integral pairing. -/
theorem NormalizesSplitTorus.moves_cocharacter (hg : C.NormalizesSplitTorus g)
    (ht : C.Realizes t) (hl : ∀ τ χ, l (t.weight τ χ) = l χ) :
    ∃ l', (∀ τ χ, l' (t.weight τ χ) = l' χ) ∧ C.MovesCocharacter g l l' := by
  obtain ⟨T, hT, a, hmax, hsub, hnorm⟩ := hg
  have : Mono a.hom.hom.left := hmax.isSplitSubtorus.mono
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  obtain ⟨hN, -⟩ := normalizerPointsInfiniteField F C.G C.redG T a hmax.isSplitSubtorus
  let n : normalizerPoints a := ⟨g, (SetLike.ext_iff.mp hN _).mpr hnorm⟩
  let σ := normalizingAut a n
  obtain ⟨ψ, hψ⟩ := ht.exists_inApartment l hl
  obtain ⟨ν, hν⟩ := hψ.exists_cocharacter hmax hsub
  let ν' : cocharacterLattice T := Additive.ofMul (ν.toMul ≫ σ.hom)
  let l' := latticeCopairing T (C.restrict hmax hsub) ν'
  have h₁ : C.InApartment (CommGroupScheme.groupHom ν ≫ a) l := by
    rw [← hν]
    exact C.inApartment_restrict hmax hsub ν
  have h₂ : C.InApartment (CommGroupScheme.groupHom ν' ≫ a) l' :=
    C.inApartment_restrict hmax hsub ν'
  let s : Lie.AffinePoints (GmF).toGrp K :=
    (Gm.affinePointsEquiv ((algSpec (CommRingCat.of F)).obj
      (Opposite.op (CommAlgCat.of F K))).hom).symm π
  have hpow (m : ℤ) : Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of F)) m) s = π ^ m := by
    rw [SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom]
    exact congrArg (· ^ m) (MulEquiv.apply_symm_apply _ π)
  obtain ⟨z, hz, hz'⟩ := h₁ s
  obtain ⟨z', he, he'⟩ := h₂ s
  refine ⟨l', InApartment.weight_transport ht h₂, z, z', fun χ => (hz' χ).trans (hpow _),
    fun χ => (he' χ).trans (hpow _), ?_⟩
  have hc := (isNormalizingPoint_normalizingAut a n).conj_comp _
    (s ≫ (CommGroupScheme.groupHom ν).hom.hom)
  rw [← hz, ← he, geometricPoint_constant]
  have hcomp : CommGroupScheme.groupHom ν' =
      CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom σ.hom := rfl
  rw [hcomp]
  simpa only [Grp.comp_hom_hom, Category.assoc] using hc

theorem MovesCocharacter.character (hm : C.MovesCocharacter g l l')
    (χ : rationalCharacters C.G) :
    l' (LeviHeight.restrict C.p C.L χ) = l (LeviHeight.restrict C.p C.L χ) := by
  obtain ⟨a, b, ha, hb, he⟩ := hm
  apply injective_zpow_iff_not_isOfFinOrder.mpr (not_isOfFinOrder_uniformizer (F := F))
  change π ^ l' (LeviHeight.restrict C.p C.L χ) = π ^ l (LeviHeight.restrict C.p C.L χ)
  rw [← ha, ← hb, C.character_point, C.character_point, ← he, MonObj.mul_comp,
    MonObj.mul_comp, GrpObj.inv_comp, mul_comm (geometricPoint C.G g ≫ χ.toMul.hom.hom),
    mul_assoc, mul_inv_cancel, mul_one]

private def projectionEnd (C : Chart R P) (x : ToralPoint D ℚ) (q : ℚ) :
    Module.End K (Additive (lieKernel C.G K)) where
  toFun := C.directionProjection x q
  map_add' X Y := by
    unfold directionProjection
    rw [map_add, ← C.expand.map_add]
    apply congrArg C.expand
    refine Prod.ext ?_ (funext fun a => ?_)
    · by_cases hq : q = 0 <;> simp [weightSlice, hq]
    · by_cases ha : x (D.datum.root a) = q <;> simp [weightSlice, ha]
  map_smul' z X := by
    unfold directionProjection
    rw [map_smul, ← C.expand.map_smul]
    apply congrArg C.expand
    refine Prod.ext ?_ (funext fun a => ?_)
    · by_cases hq : q = 0 <;> simp [weightSlice, hq]
    · by_cases ha : x (D.datum.root a) = q <;> simp [weightSlice, ha]

private theorem pi_pow_inj {m n : ℤ} (h : ((π ^ m : Kˣ) : K) = ((π ^ n : Kˣ) : K)) : m = n :=
  injective_zpow_iff_not_isOfFinOrder.mpr not_isOfFinOrder_uniformizer (Units.ext h)

/-- On an eigenvector the weight projection is decided by the eigenvalue. -/
private theorem projectionEnd_eigen {a : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (ha : C.EvaluatesCocharacter l a) {M : ℕ} (hM : 0 < M)
    (hl : ∀ χ, (l χ : ℚ) = M * x χ) (q : ℚ) (n : ℤ) (X : Additive (lieKernel C.G K))
    (hX : adjoint C.G K (C.point a) X = ((π ^ n : Kˣ) : K) • X) :
    C.projectionEnd x q X = if (n : ℚ) = M * q then X else 0 := by
  obtain ⟨⟨H, z⟩, rfl⟩ := C.expand.surjective X
  rw [C.adjoint_point_expand, ← map_smul, C.expand.injective.eq_iff] at hX
  obtain ⟨hT, hR⟩ := Prod.ext_iff.mp hX
  have hn : H ≠ 0 → n = 0 := by
    intro h
    obtain ⟨χ, hχ⟩ : ∃ χ, H χ ≠ 0 := by
      by_contra! hh
      exact h (LinearMap.ext hh)
    have e : H χ = ((π ^ n : Kˣ) : K) * H χ := LinearMap.congr_fun hT χ
    apply pi_pow_inj (F := F)
    apply mul_right_cancel₀ hχ
    rw [← e, zpow_zero, Units.val_one, one_mul]
  have hr (b : R) (hb : z b ≠ 0) : n = l (D.datum.root b) := by
    have e : (Lie.characterValue (C.L.weight (D.datum.root b)) a : K) * z b =
        ((π ^ n : Kˣ) : K) * z b := congrFun hR b
    rw [ha] at e
    exact pi_pow_inj (F := F) (mul_right_cancel₀ hb e.symm)
  have hM' : (M : ℚ) ≠ 0 := by positivity
  change C.directionProjection x q (C.expand (H, z)) = _
  rw [directionProjection, LinearEquiv.symm_apply_apply, ← map_zero C.expand, ← apply_ite C.expand]
  apply congrArg C.expand
  refine Prod.ext ?_ (funext fun b => ?_)
  · by_cases h : H = 0
    · split_ifs <;> simp [weightSlice, h]
    · by_cases hq : q = 0 <;> simp [weightSlice, hn h, hM', hq]
  · by_cases hb : z b = 0
    · split_ifs <;> simp [weightSlice, hb]
    · have he : (n : ℚ) = M * q ↔ x (D.datum.root b) = q := by
        rw [hr b hb, hl]
        exact ⟨mul_left_cancel₀ hM', congrArg _⟩
      by_cases h : x (D.datum.root b) = q <;> simp [weightSlice, he, h]

/-- The action on an integral multiple of a direction determines the action
on the rational direction itself. -/
theorem MovesCocharacter.moves_direction (hm : C.MovesCocharacter g l l')
    {M : ℕ} (hM : 0 < M) (hl : ∀ χ, (l χ : ℚ) = M * x χ)
    (hl' : ∀ χ, (l' χ : ℚ) = M * y χ) : C.MovesDirection g x y where
  height χ := by
    apply mul_left_cancel₀ (show (M : ℚ) ≠ 0 by positivity)
    rw [← hl, ← hl', hm.character χ]
  project q X := by
    classical
    obtain ⟨a, b, ha, hb, he⟩ := hm
    have he' : geometricPoint C.G g * C.point a = C.point b * geometricPoint C.G g := by
      rw [← he, inv_mul_cancel_right]
    let s := C.geometricAdjoint g
    have onEigen (n : ℤ) (U : Additive (lieKernel C.G K))
        (hU : adjoint C.G K (C.point a) U = ((π ^ n : Kˣ) : K) • U) :
        s (C.projectionEnd x q U) = C.projectionEnd y q (s U) := by
      have hs : adjoint C.G K (C.point b) (s U) = ((π ^ n : Kˣ) : K) • s U := by
        change adjoint C.G K (C.point b) (adjoint C.G K (geometricPoint C.G g) U) =
          _ • adjoint C.G K (geometricPoint C.G g) U
        rw [← Module.End.mul_apply, ← map_mul, ← he', map_mul, Module.End.mul_apply, hU, map_smul]
      rw [projectionEnd_eigen ha hM hl q n U hU, projectionEnd_eigen hb hM hl' q n (s U) hs]
      split <;> simp
    change s (C.projectionEnd x q X) = C.projectionEnd y q (s X)
    obtain ⟨⟨H, z⟩, rfl⟩ := C.expand.surjective X
    rw [C.expand_eq_sum, map_add, map_add, map_add, map_add, map_sum, map_sum, map_sum, map_sum]
    apply congrArg₂ (· + ·)
    · apply onEigen 0
      rw [C.adjoint_point_expand, zpow_zero, Units.val_one, one_smul]
      simp
      rfl
    · refine Finset.sum_congr rfl fun c _ => ?_
      simp only [map_smul]
      apply congrArg (z c • ·)
      apply onEigen (l (D.datum.root c))
      rw [C.adjoint_point_expand, ← map_smul]
      refine congrArg C.expand (Prod.ext (by simp) (funext fun d => ?_))
      by_cases hd : d = c
      · subst d
        simp [ha (D.datum.root c)]
      · simp [hd]

omit [Finite k] in
/-- After clearing denominators a fixed rational direction comes from a
fixed integral pairing. -/
theorem _root_.Langlands.Endoscopy.Weighted.Facet.Transport.FixedDirection.exists_multiple
    (hx : t.FixedDirection x) : ∃ M : ℕ, 0 < M ∧ ∃ l : D.X →ₗ[ℤ] ℤ,
      (∀ τ χ, l (t.weight τ χ) = l χ) ∧ ∀ χ, (l χ : ℚ) = M * x χ := by
  obtain ⟨M, hM, l, hl⟩ := SpecialTame.exists_int_multiple x
  refine ⟨M, hM, l, ?_, hl⟩
  intro τ χ
  have h := hl (t.weight τ χ)
  rw [hx τ χ, ← hl χ] at h
  exact_mod_cast h

omit [Finite k] in
private theorem exists_divided_direction {M : ℕ} (hM : 0 < M)
    (hl : ∀ τ χ, l (t.weight τ χ) = l χ) :
    ∃ y, t.FixedDirection y ∧ ∀ χ, (l χ : ℚ) = M * y χ := by
  let u : ToralPoint D ℚ := (Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp l
  refine ⟨(M : ℚ)⁻¹ • u, ?_, ?_⟩
  · intro τ χ
    simp [u, hl]
  · intro χ
    have hm : (M : ℚ) ≠ 0 := by positivity
    rw [LinearMap.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hm]
    rfl

/-- Normalizers act on all rational directions in any enclosing chart. -/
theorem NormalizesSplitTorus.moves_direction_map (hg : C.NormalizesSplitTorus g)
    (ht : C.Realizes t) {C₀ : Chart R₀ P} {t₀ : Transport R₀ k}
    {h : R ⊆ R₀} {j : C.G ⟶ C₀.G} (hs : t₀.Restricts t h) (hj : C₀.Restricts C h j)
    (x : ToralPoint D ℚ) (hx : t₀.FixedDirection x) :
    ∃ y, t₀.FixedDirection y ∧ C₀.MovesDirection (rationalPoints.map j g) x y := by
  obtain ⟨M, hM, l, hl, he⟩ := hx.exists_multiple
  obtain ⟨l', hl', hm⟩ := hg.moves_cocharacter ht (l := l) (fun τ χ => by rw [hs.weight, hl])
  obtain ⟨y, hy, he'⟩ := exists_divided_direction hM hl'
  exact ⟨y, fun τ χ => by rw [← hs.weight, hy τ χ], (hm.map hj).moves_direction hM he he'⟩

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F']
  {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
  {E : Chart R P'} {g' : rationalPoints E.G}

/-- Matching actions on the cocharacters in the apartment. -/
def MatchingCocharacters (C : Chart R P) (E : Chart R P') (t : Transport R k)
    (g : rationalPoints C.G) (g' : rationalPoints E.G) : Prop :=
  ∀ l : D.X →ₗ[ℤ] ℤ, (∀ τ χ, l (t.weight τ χ) = l χ) →
    ∃ l' : D.X →ₗ[ℤ] ℤ, (∀ τ χ, l' (t.weight τ χ) = l' χ) ∧
      C.MovesCocharacter g l l' ∧ E.MovesCocharacter g' l l'

theorem MatchingCocharacters.map (hm : C.MatchingCocharacters E t g g')
    {C₀ : Chart R₀ P} {E₀ : Chart R₀ P'} {t₀ : Transport R₀ k}
    {h : R ⊆ R₀} {j : C.G ⟶ C₀.G} {j' : E.G ⟶ E₀.G}
    (hs : t₀.Restricts t h) (hj : C₀.Restricts C h j) (hj' : E₀.Restricts E h j') :
    C₀.MatchingCocharacters E₀ t₀ (rationalPoints.map j g) (rationalPoints.map j' g') := by
  intro l hl
  obtain ⟨l', hl', he, he'⟩ := hm l (fun τ χ => by rw [hs.weight, hl])
  exact ⟨l', fun τ χ => by rw [← hs.weight, hl'], he.map hj, he'.map hj'⟩

theorem MatchingCocharacters.directions (hm : C.MatchingCocharacters E t g g') :
    C.MatchingDirections E t g g' := by
  intro x hx
  obtain ⟨M, hM, l, hl, he⟩ := hx.exists_multiple
  obtain ⟨l', hl', hu, hu'⟩ := hm l hl
  obtain ⟨y, hy, he'⟩ := exists_divided_direction hM hl'
  exact ⟨y, hy, hu.moves_direction hM he he', hu'.moves_direction hM he he'⟩

end Langlands.Endoscopy.Weighted.Facet.Chart
