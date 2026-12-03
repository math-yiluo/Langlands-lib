import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeProducts
import Langlands.AlgebraicGeometry.Picard.TangentSpaceStalkDerivation

/-! # Analytic stalk evaluations of local sections on smooth scheme points -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

universe u

open CategoryTheory Set Filter Topology
open _root_.AlgebraicGeometry
open scoped Manifold ContDiff

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology AlgebraicSpace

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
variable {X : Over (Spec (CommRingCat.of K))} {n : ℕ}

attribute [local instance] rationalSchemeTopology

omit [CompleteSpace K] in
/-- Evaluation of a germ at a rational point is the pullback of the section to `Spec K`. -/
theorem pointEval_germ_eq_appLE (p : RationalPoint K X) (U : X.left.Opens)
    (hp : p.left (IsLocalRing.closedPoint K) ∈ U) (a : Γ(X.left, U)) :
    Picard.pointEval X p (X.left.presheaf.germ U _ hp a) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom (p.left.appLE U ⊤
        (Scheme.preimage_eq_top_of_closedPoint_mem p.left hp).ge a) :=
  ConcreteCategory.congr_hom (Scheme.germ_stalkClosedPointTo p.left U hp) a

omit [CompleteSpace K] in
theorem mem_of_openOverι (V : X.left.Opens) (r : RationalPoint K (openOver K X V)) :
    (r ≫ openOverι K X V).left (IsLocalRing.closedPoint K) ∈ V := by
  have h : (r ≫ openOverι K X V).left (IsLocalRing.closedPoint K) ∈ Set.range V.ι :=
    ⟨r.left (IsLocalRing.closedPoint K), rfl⟩
  rwa [Scheme.Opens.range_ι] at h

/-- On an affine open subscheme, stalk evaluation of a section is regular evaluation of its
restriction. -/
theorem pointEval_germ_openOver (V U : X.left.Opens) (hVU : V ≤ U)
    [IsAffine (openOver K X V).left] (r : RationalPoint K (openOver K X V)) (a : Γ(X.left, U))
    (hr : (r ≫ openOverι K X V).left (IsLocalRing.closedPoint K) ∈ U) :
    Picard.pointEval X (r ≫ openOverι K X V) (X.left.presheaf.germ U _ hr a) =
      Analytic.regularEvaluation (rationalPointEquiv K _ r)
        (V.ι.appLE U ⊤ ((Scheme.Opens.ι_preimage_self V).ge.trans (V.ι.preimage_mono hVU)) a) := by
  rw [pointEval_germ_eq_appLE]
  have hreg := congrArg
    (fun φ : AffineCoordinateRing K (openOver K X V) →+* K =>
      φ (V.ι.appLE U ⊤ ((Scheme.Opens.ι_preimage_self V).ge.trans (V.ι.preimage_mono hVU)) a))
    (Analytic.regularEvaluation_eq_pullback (rationalPointEquiv K _ r))
  refine Eq.trans ?_ hreg.symm
  rw [rationalPointEquiv_left]
  have e1 : r.left.appTop = r.left.appLE ⊤ (r.left ⁻¹ᵁ ⊤) le_rfl := Scheme.Hom.app_eq_appLE r.left
  change _ = (Scheme.ΓSpecIso (CommRingCat.of K)).hom
    ((V.ι.appLE U ⊤ ((Scheme.Opens.ι_preimage_self V).ge.trans (V.ι.preimage_mono hVU)) ≫
      r.left.appTop) a)
  rw [e1, Scheme.Hom.appLE_comp_appLE]
  rfl

/-- Points whose closed-point image lies in a given open form a neighbourhood. -/
theorem eventually_mem_open (hX : SmoothOfRelativeDimension n X.hom) (W : X.left.Opens)
    (p₀ : RationalPoint K X) (h₀ : p₀.left (IsLocalRing.closedPoint K) ∈ W) :
    ∀ᶠ p in 𝓝 p₀, p.left (IsLocalRing.closedPoint K) ∈ W := by
  letI := smoothSchemePointCharts hX
  letI := smoothSchemePointCharts (smoothOfRelativeDimension_openOver hX W)
  obtain ⟨q₀, rfl⟩ := exists_rationalPoint_lift W p₀ h₀
  have l := isLocalDiffeomorph_openOverι hX W q₀
  filter_upwards [l.localInverse_eventuallyEq_right] with p hp
  change l.localInverse p ≫ openOverι K X W = p at hp
  rw [← hp]
  exact mem_of_openOverι W _

/-- Two sections with the same germ at `p₀` have equal stalk evaluations near `p₀`. -/
theorem eventually_eq_of_germ_eq (hX : SmoothOfRelativeDimension n X.hom)
    {U U' : X.left.Opens} (a : Γ(X.left, U)) (a' : Γ(X.left, U'))
    (f f' : RationalPoint K X → K)
    (hf : ∀ p (hp : p.left (IsLocalRing.closedPoint K) ∈ U),
      f p = Picard.pointEval X p (X.left.presheaf.germ U _ hp a))
    (hf' : ∀ p (hp : p.left (IsLocalRing.closedPoint K) ∈ U'),
      f' p = Picard.pointEval X p (X.left.presheaf.germ U' _ hp a'))
    (p₀ : RationalPoint K X) (h₀ : p₀.left (IsLocalRing.closedPoint K) ∈ U)
    (h₀' : p₀.left (IsLocalRing.closedPoint K) ∈ U')
    (h : X.left.presheaf.germ U _ h₀ a = X.left.presheaf.germ U' _ h₀' a') :
    f =ᶠ[𝓝 p₀] f' := by
  obtain ⟨W, hW, iU, iU', hres⟩ := TopCat.Presheaf.germ_eq X.left.presheaf _ h₀ h₀' a a' h
  filter_upwards [eventually_mem_open hX W p₀ hW] with p hp
  rw [hf p (iU.le hp), hf' p (iU'.le hp), ← X.left.presheaf.germ_res_apply iU _ hp,
    ← X.left.presheaf.germ_res_apply iU' _ hp, hres]

/-- Stalk evaluations of a local section are analytic near each point of its open. -/
theorem contMDiffAt_of_pointEval (hX : SmoothOfRelativeDimension n X.hom) (U : X.left.Opens)
    (a : Γ(X.left, U)) (f : RationalPoint K X → K)
    (hf : ∀ p (hp : p.left (IsLocalRing.closedPoint K) ∈ U),
      f p = Picard.pointEval X p (X.left.presheaf.germ U _ hp a))
    (p₀ : RationalPoint K X) (hp₀ : p₀.left (IsLocalRing.closedPoint K) ∈ U) :
    letI := smoothSchemePointCharts hX
    ContMDiffAt 𝓘(K, Fin n → K) 𝓘(K, K) ω f p₀ := by
  letI := smoothSchemePointCharts hX
  obtain ⟨V, hV, hpV, hVU⟩ := exists_isAffineOpen_mem_and_subset hp₀
  haveI : IsAffine (openOver K X V).left := hV
  obtain ⟨q₀, rfl⟩ := exists_rationalPoint_lift V p₀ hpV
  let hXV := smoothOfRelativeDimension_openOver hX V
  letI := smoothSchemePointCharts hXV
  letI := Analytic.smoothAffineChartedSpace K (openOver K X V) n hXV
  have l := isLocalDiffeomorph_openOverι hX V q₀
  let b : AffineCoordinateRing K (openOver K X V) :=
    V.ι.appLE U ⊤ ((Scheme.Opens.ι_preimage_self V).ge.trans (V.ι.preimage_mono hVU)) a
  have key (r : RationalPoint K (openOver K X V)) :
      f (r ≫ openOverι K X V) = Analytic.regularEvaluation (rationalPointEquiv K _ r) b := by
    have hr : (r ≫ openOverι K X V).left (IsLocalRing.closedPoint K) ∈ U :=
      hVU (mem_of_openOverι V r)
    rw [hf _ hr]
    exact pointEval_germ_openOver V U hVU r a hr
  have hloc : f =ᶠ[𝓝 (q₀ ≫ openOverι K X V)] fun p =>
      Analytic.regularEvaluation (smoothAffineRationalPointDiffeomorph hXV (l.localInverse p)) b := by
    filter_upwards [l.localInverse_eventuallyEq_right] with p hp
    change l.localInverse p ≫ openOverι K X V = p at hp
    rw [smoothAffineRationalPointDiffeomorph_apply, ← key, hp]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hloc
  have hg : ContMDiff 𝓘(K, Fin n → K) 𝓘(K, K) ω
      (fun r => Analytic.regularEvaluation (smoothAffineRationalPointDiffeomorph hXV r) b) :=
    (Analytic.smoothAffine_contMDiff_regularEvaluation K (openOver K X V) n hXV b).comp
      (smoothAffineRationalPointDiffeomorph hXV).contMDiff
  exact (hg _).comp _ l.contMDiffAt_localInverse

end Langlands.AlgebraicGeometry.PointManifold
