import Langlands.Cohomology.ArtinComparison.ProperGAGAFrames
import Langlands.AlgebraicGeometry.PointManifold.Analytic.AffineOpenCoordinates
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Holomorphic germs on an affine open with polynomial coordinates

Let `W` be an affine open of a complex scheme `X` and `c : X(ℂ) → ℂ^ι` finitely many functions
such that, at the complex points of `W`, every regular function on `W` is a polynomial in `c`.
Then near a complex point `x` of `W` every holomorphic germ is `G ∘ c` with `G` analytic at
`c x`, and every neighbourhood of `x` contains the points `x' ∈ W(ℂ)` with `c x'` in some
neighbourhood of `c x`. Conversely, if each coordinate `c j` is, on `W(ℂ)`, the value of a regular
function on `W`, then `G ∘ c` is holomorphic at every `x ∈ W(ℂ)` at which `G` is analytic at
`c x`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Opposite Topology TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.PointManifold (localValue localValue_openOver)
open Langlands.AlgebraicGeometry.PointManifold.Analytic (regularEvaluation)

namespace Langlands.Cohomology.ArtinComparison

variable {X : Over (Spec (.of ℂ))}

/-- Evaluation at a complex point of `U`, as a ring homomorphism on the sections over `U`. -/
def complexValueHom (U : X.left.Opens) (x : complexPoints X)
    (hx : x ∈ complexZariskiOpen X U) : Γ(X.left, U) →+* ℂ :=
  ((Pi.evalRingHom (fun _ : complexZariskiOpen X U => ℂ) ⟨x, hx⟩).comp
    (complexHolomorphicSections X (complexZariskiOpen X U)).val.toRingHom).comp
    (complexAnalytification X U)

theorem complexValueHom_apply (U : X.left.Opens) (x : complexPoints X)
    (hx : x ∈ complexZariskiOpen X U) (a : Γ(X.left, U)) :
    complexValueHom U x hx a = complexLocalValue X U a x :=
  rfl

/-- A regular function does not vanish at the complex points of its basic open. -/
theorem complexLocalValue_ne_zero_of_mem_basicOpen' {U : X.left.Opens} (f : Γ(X.left, U))
    {x : complexPoints X} (hx : x ∈ complexZariskiOpen X (X.left.basicOpen f)) :
    complexLocalValue X U f x ≠ 0 := by
  have hu : IsUnit (X.left.presheaf.map (homOfLE (X.left.basicOpen_le f)).op f) :=
    RingedSpace.isUnit_res_basicOpen _ f
  have h := (hu.map (complexValueHom _ x hx)).ne_zero
  rwa [complexValueHom_apply, complexLocalValue_res _ _ hx] at h

private theorem rationalPointEquiv_symm_map' {Z : Over (Spec (.of ℂ))} (p : X ⟶ Z)
    (x : complexPoints X) :
    (rationalPointEquiv ℂ Z).symm ((schemePointTopCatFunctor ℂ ℂ).map p x) =
      (rationalPointEquiv ℂ X).symm x ≫ p := by
  change RingPoint ℂ X ℂ at x
  apply (rationalPointEquiv ℂ Z).injective
  change (rationalPointEquiv ℂ Z) ((rationalPointEquiv ℂ Z).symm (x ≫ p)) = _
  erw [Equiv.apply_symm_apply]

section PolyCoords

variable {W : X.left.Opens} {ι : Type} [Fintype ι] {c : complexPoints X → ι → ℂ}

omit [Fintype ι] in
/-- The coordinates `c` are continuous at the complex points of `W` when each of them is the value
of a regular function on `W`. -/
theorem continuousAt_coords
    (hcoord : ∀ j, ∃ s : Γ(X.left, W), ∀ x ∈ complexZariskiOpen X W,
      c x j = complexLocalValue X W s x)
    {x : complexPoints X} (hx : x ∈ complexZariskiOpen X W) : ContinuousAt c x := by
  refine continuousAt_pi.2 fun j => ?_
  obtain ⟨s, hs⟩ := hcoord j
  refine (continuousAt_complexLocalValue s hx).congr ?_
  filter_upwards [(complexZariskiOpen X W).isOpen.mem_nhds hx] with x' hx'
  exact (hs x' hx').symm

/-- **Normal form of holomorphic germs.** If every regular function on the affine open `W` is a
polynomial in `c` at the complex points of `W`, then every germ holomorphic at a complex point
`x` of `W` is `G ∘ c` near `x`, with `G` analytic at `c x`. -/
theorem exists_analyticAt_eventuallyEq_coords (hW : IsAffineOpen W)
    (hpoly : ∀ g : Γ(X.left, W), ∃ P : MvPolynomial ι ℂ, ∀ x ∈ complexZariskiOpen X W,
      complexLocalValue X W g x = MvPolynomial.eval (c x) P)
    {f : complexPoints X → ℂ} {x : complexPoints X} (hx : x ∈ complexZariskiOpen X W)
    (hf : IsComplexAnalyticAt f x) :
    ∃ G : (ι → ℂ) → ℂ, AnalyticAt ℂ G (c x) ∧ ∀ᶠ x' in 𝓝 x, f x' = G (c x') := by
  obtain ⟨U, hxU, m, a, F, hF, he⟩ := hf
  change f =ᶠ[𝓝 x] fun z => F (fun k => complexLocalValue X U (a k) z) at he
  change x ∈ complexZariskiOpen X U at hxU
  set p := ((rationalPointEquiv ℂ X).symm x).left (IsLocalRing.closedPoint ℂ)
  have hpU : p ∈ U := hxU
  have hpW : p ∈ W := hx
  obtain ⟨h, hhle, hph⟩ := hW.exists_basicOpen_le (V := U ⊓ W) ⟨p, hpU, hpW⟩ hpW
  set D := X.left.basicOpen h
  have hDU : D ≤ U := hhle.trans inf_le_left
  have hDW : D ≤ W := X.left.basicOpen_le h
  have hxD : x ∈ complexZariskiOpen X D := hph
  let := (X.left.presheaf.map (homOfLE hDW).op).hom.toAlgebra
  have hloc : IsLocalization.Away h Γ(X.left, D) := hW.isLocalization_basicOpen h
  choose e g hg using fun k =>
    IsLocalization.Away.surj h (X.left.presheaf.map (homOfLE hDU).op (a k))
  obtain ⟨Q, hQ⟩ := hpoly h
  choose P hP using fun k => hpoly (g k)
  -- the value of `a k` at the complex points of `D`
  have hval : ∀ x' ∈ complexZariskiOpen X D, ∀ k,
      complexLocalValue X U (a k) x' =
        MvPolynomial.eval (c x') (P k) / MvPolynomial.eval (c x') Q ^ e k := by
    intro x' hx' k
    have hx'W : x' ∈ complexZariskiOpen X W := hDW hx'
    have h1 := congrArg (complexValueHom D x' hx') (hg k)
    simp only [map_mul, map_pow, complexValueHom_apply, RingHom.algebraMap_toAlgebra] at h1
    rw [complexLocalValue_res _ _ hx', complexLocalValue_res _ _ hx',
      complexLocalValue_res _ _ hx', hQ x' hx'W, hP k x' hx'W] at h1
    have hne : MvPolynomial.eval (c x') Q ≠ 0 := by
      rw [← hQ x' hx'W]
      exact complexLocalValue_ne_zero_of_mem_basicOpen' h hx'
    rw [eq_div_iff (pow_ne_zero _ hne)]
    exact h1
  refine ⟨fun v => F (fun k => MvPolynomial.eval v (P k) / MvPolynomial.eval v Q ^ e k), ?_, ?_⟩
  · have hQx : MvPolynomial.eval (c x) Q ≠ 0 := by
      rw [← hQ x (hDW hxD)]
      exact complexLocalValue_ne_zero_of_mem_basicOpen' h hxD
    have hv : (fun k => MvPolynomial.eval (c x) (P k) / MvPolynomial.eval (c x) Q ^ e k) =
        fun k => complexLocalValue X U (a k) x := funext fun k => (hval x hxD k).symm
    refine AnalyticAt.comp (g := F) ?_ ?_
    · rw [hv]
      exact hF
    · refine analyticAt_pi_iff.2 fun k => ?_
      exact ((AnalyticOnNhd.eval_mvPolynomial (P k)) _ trivial).div
        (((AnalyticOnNhd.eval_mvPolynomial Q) _ trivial).pow _) (pow_ne_zero _ hQx)
  · filter_upwards [he, (complexZariskiOpen X D).isOpen.mem_nhds hxD] with x' h1 h2
    rw [h1]
    exact congrArg F (funext fun k => hval x' h2 k)

omit [Fintype ι] in
/-- **The coordinates cut out the neighbourhoods.** Under the same hypotheses, every
neighbourhood of a complex point `x` of `W` contains the complex points `x'` of `W` with `c x'`
in some neighbourhood of `c x`. -/
theorem exists_mem_nhds_coords (hW : IsAffineOpen W)
    (hpoly : ∀ g : Γ(X.left, W), ∃ P : MvPolynomial ι ℂ, ∀ x ∈ complexZariskiOpen X W,
      complexLocalValue X W g x = MvPolynomial.eval (c x) P)
    {x : complexPoints X} (hx : x ∈ complexZariskiOpen X W) {N : Set (complexPoints X)}
    (hN : N ∈ 𝓝 x) :
    ∃ O ∈ 𝓝 (c x), ∀ x' ∈ complexZariskiOpen X W, c x' ∈ O → x' ∈ N := by
  let : IsAffine (openOver ℂ X W).left := hW
  let : TopologicalSpace (RingPoint ℂ X ℂ) := schemePointTopology ℂ X ℂ
  let e := openPointMap ℂ X ℂ W
  have hemb := isOpenEmbedding_schemeAffineChart ℂ ℂ X ⟨W, hW⟩
  -- the regular functions on `W` as global functions on the open subscheme
  let A := AffineCoordinateRing ℂ (openOver ℂ X W)
  let gA : A → Γ(X.left, W) := fun a =>
    (Langlands.AlgebraicGeometry.PointManifold.sectionsCoordEquiv W).symm a
  choose P hP using fun a : A => hpoly (gA a)
  -- values of regular functions at chart points
  have hev : ∀ (q : RingPoint ℂ (openOver ℂ X W) ℂ) (a : A),
      regularEvaluation q a = MvPolynomial.eval (c (e q)) (P a) := by
    intro q a
    have hmap : (rationalPointEquiv ℂ X).symm ((schemePointTopCatFunctor ℂ ℂ).map
        (openOverι ℂ X W) q) = (rationalPointEquiv ℂ _).symm q ≫ openOverι ℂ X W :=
      rationalPointEquiv_symm_map' (openOverι ℂ X W)
        (show complexPoints (openOver ℂ X W) from q)
    have hqW : (e q : complexPoints X) ∈ complexZariskiOpen X W := by
      change ((rationalPointEquiv ℂ X).symm ((schemePointTopCatFunctor ℂ ℂ).map
        (openOverι ℂ X W) q)).left (IsLocalRing.closedPoint ℂ) ∈ W
      rw [hmap]
      exact Langlands.AlgebraicGeometry.PointManifold.mem_of_openOverι W _
    rw [← hP a (e q) hqW]
    have h := Langlands.AlgebraicGeometry.PointManifold.coordValue_comp W a
      ((rationalPointEquiv ℂ _).symm q)
    rw [Equiv.apply_symm_apply] at h
    rw [← h]
    change _ = localValue X W (gA a) ((rationalPointEquiv ℂ X).symm
      ((schemePointTopCatFunctor ℂ ℂ).map (openOverι ℂ X W) q))
    rw [hmap]
    rfl
  -- lift `x` to the chart
  change RingPoint ℂ X ℂ at x
  have hxr : Set.range x.left ⊆ W := by
    refine (range_subset_open_iff_closedPoint ℂ X ℂ W x).mpr ?_
    change ((rationalPointEquiv ℂ X).symm x).left (IsLocalRing.closedPoint ℂ) ∈ W at hx
    rwa [rationalPointEquiv_symm_left] at hx
  set q := openPointLift ℂ X ℂ W x hxr
  have hq : e q = x := openPointMap_lift ℂ X ℂ W x hxr
  have h1 : e ⁻¹' N ∈ 𝓝 q := by
    refine hemb.continuous.continuousAt.preimage_mem_nhds ?_
    change N ∈ 𝓝 (e q)
    rw [hq]
    exact hN
  let E : RingPoint ℂ (openOver ℂ X W) ℂ → (A → ℂ) := fun q a => regularEvaluation q a
  have hE : IsInducing E :=
    AlgPoint.isEmbedding_evaluation.isInducing.comp
      (affineSchemePointHomeomorph ℂ (openOver ℂ X W) ℂ).isInducing
  rw [hE.nhds_eq_comap] at h1
  obtain ⟨t, ht, hts⟩ := h1
  let Φ : (ι → ℂ) → (A → ℂ) := fun v a => MvPolynomial.eval v (P a)
  have hΦ : Continuous Φ := continuous_pi fun a => MvPolynomial.continuous_eval (P a)
  have hEΦ : ∀ q', E q' = Φ (c (e q')) := fun q' => funext fun a => hev q' a
  refine ⟨Φ ⁻¹' t, hΦ.continuousAt.preimage_mem_nhds ?_, fun x' hx' hcx' => ?_⟩
  · rw [← hq, ← hEΦ]
    exact ht
  · change RingPoint ℂ X ℂ at x'
    have hx'r : Set.range x'.left ⊆ W := by
      refine (range_subset_open_iff_closedPoint ℂ X ℂ W x').mpr ?_
      change ((rationalPointEquiv ℂ X).symm x').left (IsLocalRing.closedPoint ℂ) ∈ W at hx'
      rwa [rationalPointEquiv_symm_left] at hx'
    have hq' : e (openPointLift ℂ X ℂ W x' hx'r) = x' := openPointMap_lift ℂ X ℂ W x' hx'r
    have hmem := hts (show E (openPointLift ℂ X ℂ W x' hx'r) ∈ t by
      rw [hEΦ, hq']
      exact hcx')
    have h2 : e (openPointLift ℂ X ℂ W x' hx'r) ∈ N := hmem
    rwa [hq'] at h2

/-- The normal form on a ball: under the same hypotheses, for `f` holomorphic at a complex point
`x` of `W`, `f = G ∘ c` at the complex points `x'` of `W` with `c x'` in a ball about `c x` on
which `G` is analytic. -/
theorem exists_analyticOnNhd_ball_coords (hW : IsAffineOpen W)
    (hpoly : ∀ g : Γ(X.left, W), ∃ P : MvPolynomial ι ℂ, ∀ x ∈ complexZariskiOpen X W,
      complexLocalValue X W g x = MvPolynomial.eval (c x) P)
    {f : complexPoints X → ℂ} {x : complexPoints X} (hx : x ∈ complexZariskiOpen X W)
    (hf : IsComplexAnalyticAt f x) :
    ∃ G : (ι → ℂ) → ℂ, ∃ ε > 0, AnalyticOnNhd ℂ G (Metric.ball (c x) ε) ∧
      ∀ x' ∈ complexZariskiOpen X W, dist (c x') (c x) < ε → f x' = G (c x') := by
  obtain ⟨G, hG, hfG⟩ := exists_analyticAt_eventuallyEq_coords hW hpoly hx hf
  obtain ⟨r₁, hr₁, hG₁⟩ := hG.exists_ball_analyticOnNhd
  obtain ⟨O, hO, hON⟩ := exists_mem_nhds_coords hW hpoly hx hfG
  obtain ⟨r₂, hr₂, hr₂O⟩ := Metric.mem_nhds_iff.1 hO
  refine ⟨G, min r₁ r₂, lt_min hr₁ hr₂,
    hG₁.mono (Metric.ball_subset_ball (min_le_left _ _)), fun x' hx' hd => ?_⟩
  exact hON x' hx' (hr₂O (Metric.mem_ball.2 (hd.trans_le (min_le_right _ _))))

/-- Conversely, when each coordinate is, on `W(ℂ)`, the value of a regular function on `W`, a
function `G` analytic at `c x` gives a function `G ∘ c` holomorphic at every point `x ∈ W(ℂ)`
(the coordinates are unconstrained off `W(ℂ)`, so the point must lie in `W(ℂ)`). -/
theorem isComplexAnalyticAt_comp_coords
    (hcoord : ∀ j, ∃ s : Γ(X.left, W), ∀ x ∈ complexZariskiOpen X W,
      c x j = complexLocalValue X W s x)
    {G : (ι → ℂ) → ℂ} {x : complexPoints X} (hx : x ∈ complexZariskiOpen X W)
    (hG : AnalyticAt ℂ G (c x)) : IsComplexAnalyticAt (fun x' => G (c x')) x := by
  choose s hs using hcoord
  let eqv := Fintype.equivFin ι
  let L : (Fin (Fintype.card ι) → ℂ) →L[ℂ] (ι → ℂ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (eqv j)
  have hval : ∀ x' ∈ complexZariskiOpen X W,
      L (fun k => complexLocalValue X W (s (eqv.symm k)) x') = c x' := by
    intro x' hx'
    funext j
    simp only [L, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
      Equiv.symm_apply_apply]
    exact (hs j x' hx').symm
  refine ⟨W, hx, Fintype.card ι, fun k => s (eqv.symm k), fun v => G (L v), ?_, ?_⟩
  · refine AnalyticAt.comp (g := G) ?_ (L.analyticAt _)
    rw [hval x hx]
    exact hG
  · filter_upwards [(complexZariskiOpen X W).isOpen.mem_nhds hx] with x' hx'
    rw [hval x' hx']

end PolyCoords

end Langlands.Cohomology.ArtinComparison
