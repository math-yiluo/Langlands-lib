import Langlands.AlgebraicGeometry.PointManifold.Analytic.AffineOpenCoordinates
import Langlands.Analysis.SeveralComplex.FiniteProjectionZariskiClosed
import Langlands.CommutativeAlgebra.SeparableNoetherNormalization

/-! # The Zariski closure of a connected piece of an immersed compact manifold -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Set Filter Topology
open _root_.AlgebraicGeometry
open scoped Manifold ContDiff

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology Langlands.Analysis.SeveralComplex Langlands.CommutativeAlgebra

attribute [local instance] rationalSchemeTopology

variable {T : Over (Spec (CommRingCat.of ℂ))}

theorem coordValue_mul (W : T.left.Opens) (c c' : AffineCoordinateRing ℂ (openOver ℂ T W))
    (p : RationalPoint ℂ T) :
    coordValue W (c * c') p = coordValue W c p * coordValue W c' p := by
  rw [coordValue, map_mul, localValue_mul]
  rfl

/-- The `ℂ`-algebra of functions on a set `R` of complex points of an affine complex scheme
`X` given by its regular functions: the image of the coordinate ring of `X` under restriction
of regular evaluation to `R`. -/
def restrictedRegularFunctions {X : Over (Spec (CommRingCat.of ℂ))} [IsAffine X.left]
    (R : Set (RationalPoint ℂ X)) : Subalgebra ℂ (R → ℂ) :=
  (AlgHom.pi fun r : R => Analytic.regularEvaluation (rationalPointEquiv ℂ X r.1)).range

variable {N : ℕ} (hT : SmoothOfRelativeDimension N T.hom)
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M]

include hT in
/-- **Algebraicity of a connected piece over an affine open.** Let `s` be an analytic immersion
of a complex manifold of dimension `n` into the complex points of a smooth complex scheme `T`, and
let `M₀` be an open preconnected set of the source with closed image. Let `W` be an affine open
of `T` such that any `n + 1` sections over `W` satisfy a nonzero polynomial relation at the
images of all points of the source sent into `W`. Then every complex point over `W` whose closed
point lies in the Zariski closure of the closed points of `s(M₀)` is the image of a point
of `M₀`. -/
theorem mem_image_of_mem_closure_of_isPreconnected {s : M → RationalPoint ℂ T}
    (hs : letI := smoothSchemePointCharts hT
      ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) ω s)
    (himm : letI := smoothSchemePointCharts hT
      ∀ x, Function.Injective (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) s x))
    {M₀ : Set M} (hM₀o : IsOpen M₀) (hM₀p : IsPreconnected M₀) (hM₀c : IsClosed (s '' M₀))
    {W : T.left.Opens} (hW : IsAffineOpen W)
    (hdep : ∀ b : Fin (n + 1) → Γ(T.left, W), ∃ Q : MvPolynomial (Fin (n + 1)) ℂ, Q ≠ 0 ∧
      ∀ (x : M) (hx : (s x).left (IsLocalRing.closedPoint ℂ) ∈ W),
        MvPolynomial.eval
          (fun i => Picard.pointEval T (s x) (T.left.presheaf.germ W _ hx (b i))) Q = 0)
    {q : RationalPoint ℂ T} (hqW : q.left (IsLocalRing.closedPoint ℂ) ∈ W)
    (hq : q.left (IsLocalRing.closedPoint ℂ) ∈
      closure ((fun x => (s x).left (IsLocalRing.closedPoint ℂ)) '' M₀)) :
    q ∈ s '' M₀ := by
  classical
  let := smoothSchemePointCharts hT
  have : SmoothOfRelativeDimension N T.hom := hT
  have : Smooth T.hom := SmoothOfRelativeDimension.smooth N T.hom
  have : LocallyOfFiniteType T.hom := inferInstance
  have : IsAffine (openOver ℂ T W).left := hW
  have : LocallyOfFiniteType (openOver ℂ T W).hom :=
    inferInstanceAs (LocallyOfFiniteType (W.ι ≫ T.hom))
  -- generators of the coordinate ring of `W`
  obtain ⟨m, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℂ (AffineCoordinateRing ℂ (openOver ℂ T W)))
  let a : Fin m → AffineCoordinateRing ℂ (openOver ℂ T W) := fun j => f (MvPolynomial.X j)
  have hfa : (MvPolynomial.aeval a : MvPolynomial (Fin m) ℂ →ₐ[ℂ] _) = f :=
    (MvPolynomial.aeval_unique f).symm
  have hsurj : Function.Surjective
      (MvPolynomial.aeval a : MvPolynomial (Fin m) ℂ →ₐ[ℂ] AffineCoordinateRing ℂ _) := by
    rw [hfa]
    exact hf
  have hadj : Algebra.adjoin ℂ (Set.range a) = ⊤ :=
    (MvPolynomial.aeval_range a).symm.trans ((AlgHom.range_eq_top _).mpr hsurj)
  -- the pieces of the source and of the affine open
  let S : Set M := {x | x ∈ M₀ ∧ (s x).left (IsLocalRing.closedPoint ℂ) ∈ W}
  have hSo : IsOpen S := hM₀o.inter (isOpen_setOf_closedPoint_mem hT hs.continuous W)
  let R₀ : Set (RationalPoint ℂ (openOver ℂ T W)) := {r | r ≫ openOverι ℂ T W ∈ s '' M₀}
  let Ψ : RationalPoint ℂ (openOver ℂ T W) → Fin m → ℂ := fun r j =>
    Analytic.regularEvaluation (rationalPointEquiv ℂ _ r) (a j)
  let φ : M → Fin m → ℂ := fun x j => coordValue W (a j) (s x)
  have hΨemb : IsClosedEmbedding Ψ := isClosedEmbedding_coordinates W a hadj
  have hEaeval : ∀ (r : RationalPoint ℂ (openOver ℂ T W)) (F : MvPolynomial (Fin m) ℂ),
      Analytic.regularEvaluation (rationalPointEquiv ℂ _ r) (MvPolynomial.aeval a F) =
        MvPolynomial.eval (Ψ r) F := by
    intro r F
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  have hφΨ : ∀ (x : M) (r : RationalPoint ℂ (openOver ℂ T W)),
      r ≫ openOverι ℂ T W = s x → φ x = Ψ r := by
    intro x r hr
    funext j
    change coordValue W (a j) (s x) = _
    rw [← hr, coordValue_comp]
  have hlift : ∀ x ∈ S, ∃ r ∈ R₀, r ≫ openOverι ℂ T W = s x := by
    intro x hx
    obtain ⟨r, hr⟩ := exists_rationalPoint_lift W (s x) hx.2
    exact ⟨r, ⟨x, hx.1, hr.symm⟩, hr⟩
  have hR₀ : ∀ r ∈ R₀, ∃ x ∈ S, s x = r ≫ openOverι ℂ T W := by
    rintro r ⟨x, hx, hxr⟩
    refine ⟨x, ⟨hx, ?_⟩, hxr⟩
    rw [hxr]
    exact mem_of_openOverι W r
  -- the piece over `W` is nonempty
  obtain ⟨x₁, hx₁S⟩ : S.Nonempty := by
    obtain ⟨_, hpW, ⟨x, hx, rfl⟩⟩ := mem_closure_iff.mp hq W W.isOpen hqW
    exact ⟨x, hx, hpW⟩
  have hR₀ne : Nonempty R₀ := by
    obtain ⟨r, hr, -⟩ := hlift x₁ hx₁S
    exact ⟨⟨r, hr⟩⟩
  -- identity theorem for coordinate values
  have hprop : ∀ (c : AffineCoordinateRing ℂ (openOver ℂ T W)) (O : Set M), IsOpen O →
      O ⊆ S → O.Nonempty → (∀ y ∈ O, coordValue W c (s y) = 0) →
      ∀ y ∈ S, coordValue W c (s y) = 0 := by
    intro c O hO hOS hOne h0 y hy
    have hZ := closedPoint_mem_of_isPreconnected hT hs hM₀p hO
      (fun z hz => (hOS hz).1) hOne
      (Z := ((T.left.basicOpen ((sectionsCoordEquiv W).symm c) : Set T.left))ᶜ)
      (T.left.basicOpen _).isOpen.isClosed_compl
      (fun z hz hb => (mem_basicOpen_iff_localValue_ne_zero _ _).mp hb (h0 z hz)) y hy.1
    by_contra hne
    exact hZ ((mem_basicOpen_iff_localValue_ne_zero _ _).mpr hne)
  have hcont : ∀ (c : AffineCoordinateRing ℂ (openOver ℂ T W)) (y : M), y ∈ S →
      ContinuousAt (fun x => coordValue W c (s x)) y := fun c y hy =>
    ((contMDiffAt_coordValue W hT c hy.2).comp y (hs y)).continuousAt
  -- the algebra of coordinate values on the piece
  let E : R₀ → (AffineCoordinateRing ℂ (openOver ℂ T W) →ₐ[ℂ] ℂ) := fun r =>
    Analytic.regularEvaluation (rationalPointEquiv ℂ _ r.1)
  let Φ : AffineCoordinateRing ℂ (openOver ℂ T W) →ₐ[ℂ] (R₀ → ℂ) := AlgHom.pi E
  have hΦ : ∀ c (r : R₀), Φ c r = coordValue W c (r.1 ≫ openOverι ℂ T W) := by
    intro c r
    rw [coordValue_comp]
    rfl
  have hZ0 : ∀ c, (∀ y ∈ S, coordValue W c (s y) = 0) → Φ c = 0 := by
    intro c h
    funext r
    obtain ⟨y, hy, hyr⟩ := hR₀ r.1 r.2
    rw [hΦ, ← hyr]
    exact h y hy
  have hZ0' : ∀ c, Φ c = 0 → ∀ y ∈ S, coordValue W c (s y) = 0 := by
    intro c h y hy
    obtain ⟨r, hr, hry⟩ := hlift y hy
    rw [← hry, ← hΦ c ⟨r, hr⟩, h]
    rfl
  have hdom : ∀ c c' : AffineCoordinateRing ℂ (openOver ℂ T W),
      (∀ y ∈ S, coordValue W (c * c') (s y) = 0) →
        (∀ y ∈ S, coordValue W c (s y) = 0) ∨ (∀ y ∈ S, coordValue W c' (s y) = 0) := by
    intro c c' h
    by_cases hc : ∀ y ∈ S, coordValue W c (s y) = 0
    · exact Or.inl hc
    right
    push Not at hc
    obtain ⟨y₀, hy₀S, hy₀⟩ := hc
    let O : Set M := S ∩ {y | coordValue W c (s y) ≠ 0}
    have hO : IsOpen O := by
      rw [isOpen_iff_mem_nhds]
      intro y hy
      exact Filter.inter_mem (hSo.mem_nhds hy.1)
        ((hcont c y hy.1).eventually (isOpen_ne.mem_nhds hy.2))
    refine hprop c' O hO inter_subset_left ⟨y₀, hy₀S, hy₀⟩ fun y hy => ?_
    have h1 := h y hy.1
    rw [coordValue_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hy.2
  let B₀ := restrictedRegularFunctions R₀
  have : NoZeroDivisors B₀ := by
    refine ⟨fun {g₁ g₂} hg => ?_⟩
    obtain ⟨c, hc⟩ := (AlgHom.mem_range Φ).mp g₁.2
    obtain ⟨c', hc'⟩ := (AlgHom.mem_range Φ).mp g₂.2
    have hprod : Φ (c * c') = 0 := by
      rw [map_mul, hc, hc']
      exact congrArg Subtype.val hg
    rcases hdom c c' (hZ0' _ hprod) with h | h
    · left
      apply Subtype.ext
      rw [← hc]
      exact hZ0 c h
    · right
      apply Subtype.ext
      rw [← hc']
      exact hZ0 c' h
  have : IsDomain B₀ := NoZeroDivisors.to_isDomain B₀
  have : Algebra.FiniteType ℂ B₀ :=
    Algebra.FiniteType.of_surjective Φ.rangeRestrict Φ.rangeRestrict_surjective
  let b : Fin m → B₀ := fun j => Φ.rangeRestrict (a j)
  have hbaeval : ∀ F : MvPolynomial (Fin m) ℂ,
      MvPolynomial.aeval b F = Φ.rangeRestrict (MvPolynomial.aeval a F) := fun F =>
    (MvPolynomial.comp_aeval_apply a Φ.rangeRestrict F).symm
  have hb : Function.Surjective (MvPolynomial.aeval b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] B₀) := by
    intro t
    obtain ⟨c, rfl⟩ := Φ.rangeRestrict_surjective t
    obtain ⟨F, rfl⟩ := hsurj c
    exact ⟨F, hbaeval F⟩
  -- separable Noether normalization of the piece
  obtain ⟨r, P, μ, δ, hinj, hmonic, hroot, hδ, hsimple⟩ :=
    exists_noetherNormalization_separable b hb
  let g : MvPolynomial (Fin r) ℂ →ₐ[ℂ] B₀ :=
    MvPolynomial.aeval fun i => MvPolynomial.aeval b (P i)
  have hgval : ∀ (G : MvPolynomial (Fin r) ℂ) (r' : R₀),
      (g G : R₀ → ℂ) r' = MvPolynomial.eval (polyMap P (Ψ r'.1)) G := by
    intro G r'
    have h1 : g G = Φ.rangeRestrict (MvPolynomial.aeval a (MvPolynomial.bind₁ P G)) := by
      rw [← hbaeval, MvPolynomial.aeval_bind₁]
    rw [h1]
    change E r' (MvPolynomial.aeval a (MvPolynomial.bind₁ P G)) = _
    change Analytic.regularEvaluation (rationalPointEquiv ℂ _ r'.1)
      (MvPolynomial.aeval a (MvPolynomial.bind₁ P G)) = _
    rw [hEaeval]
    exact MvPolynomial.aeval_bind₁ (Ψ r'.1) P G
  -- dimension bound from algebraic dependence
  have hrn : r ≤ n := by
    by_contra hlt
    have hle : n + 1 ≤ r := by omega
    obtain ⟨Q, hQ0, hQ⟩ := hdep fun i =>
      (sectionsCoordEquiv W).symm (MvPolynomial.aeval a (P (Fin.castLE hle i)))
    apply hQ0
    have hzero : g (MvPolynomial.rename (Fin.castLE hle) Q) = 0 := by
      apply Subtype.ext
      funext r'
      rw [hgval, MvPolynomial.eval_rename]
      obtain ⟨y, hy, hyr⟩ := hR₀ r'.1 r'.2
      have h := hQ y hy.2
      have htuple : (polyMap P (Ψ r'.1) ∘ Fin.castLE hle) = fun i =>
          Picard.pointEval T (s y) (T.left.presheaf.germ W _ hy.2
            ((sectionsCoordEquiv W).symm (MvPolynomial.aeval a (P (Fin.castLE hle i))))) := by
        funext i
        change MvPolynomial.eval (Ψ r'.1) (P (Fin.castLE hle i)) = _
        rw [← localValue_of_mem _ hy.2, ← hEaeval, ← coordValue_comp, ← hyr]
        rfl
      rw [htuple]
      exact h
    exact MvPolynomial.rename_injective _ (Fin.castLE_injective hle)
      (hinj (hzero.trans (map_zero g).symm))
  -- the closed set in affine space
  have hR₀closed : IsClosed R₀ :=
    hM₀c.preimage (continuous_rationalSchemePointMap ℂ (openOverι ℂ T W))
  let D : FiniteProjectionData (Fin m) (Fin r) :=
    { Y := Ψ '' R₀
      P := P
      μ := μ
      δ := δ
      isClosed := hΨemb.isClosedMap _ hR₀closed
      monic := hmonic
      root := by
        rintro _ ⟨r', hr', rfl⟩ j
        let ev : B₀ →+* ℂ := (Pi.evalRingHom (fun _ : R₀ => ℂ) ⟨r', hr'⟩).comp B₀.val.toRingHom
        have hevg : ev.comp g.toRingHom = MvPolynomial.eval (polyMap P (Ψ r')) :=
          RingHom.ext fun G => hgval G ⟨r', hr'⟩
        have h := congrArg ev (hroot j)
        rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂, hevg] at h
        rw [Polynomial.eval_map]
        exact h
      δ_ne_zero := hδ
      simple := hsimple }
  have hYmem : ∀ x ∈ S, φ x ∈ D.Y := by
    intro x hx
    obtain ⟨r', hr', hr'x⟩ := hlift x hx
    exact ⟨r', hr', (hφΨ x r' hr'x).symm⟩
  let dA := MvPolynomial.aeval a (MvPolynomial.bind₁ P δ)
  have hdA : ∀ x ∈ S, coordValue W dA (s x) = MvPolynomial.eval (polyMap P (φ x)) δ := by
    intro x hx
    rw [coordValue_aeval W a _ hx.2]
    exact MvPolynomial.aeval_bind₁ (φ x) P δ
  have hφcont : ∀ x ∈ S, ContinuousAt φ x := fun x hx =>
    continuousAt_pi.mpr fun j => hcont (a j) x hx
  -- density of the points off the discriminant
  have hdense : ∀ y ∈ D.Y, y ∈ closure {y' | y' ∈ D.Y ∧
      MvPolynomial.eval (polyMap D.P y') D.δ ≠ 0} := by
    rintro _ ⟨r', hr', rfl⟩
    obtain ⟨x₀, hx₀, hx₀r⟩ := hR₀ r' hr'
    have hmem : x₀ ∈ closure (S ∩ {x | coordValue W dA (s x) ≠ 0}) := by
      by_contra hcl
      obtain ⟨t, ht, htd⟩ : ∃ t ∈ 𝓝 x₀, t ∩ (S ∩ {x | coordValue W dA (s x) ≠ 0}) = ∅ := by
        by_contra hne
        push Not at hne
        exact hcl (mem_closure_iff_nhds.mpr fun t ht => hne t ht)
      have hvan := hprop dA (interior t ∩ S) (isOpen_interior.inter hSo) inter_subset_right
        ⟨x₀, mem_interior_iff_mem_nhds.mpr ht, hx₀⟩ fun y hy => by
          by_contra hne
          exact (eq_empty_iff_forall_notMem.mp htd) y ⟨interior_subset hy.1, hy.2, hne⟩
      apply hδ
      apply hinj
      rw [map_zero]
      apply Subtype.ext
      funext r''
      rw [hgval]
      obtain ⟨y, hy, hyr⟩ := hR₀ r''.1 r''.2
      have h := hvan y hy
      rw [hdA y hy, hφΨ y r''.1 hyr.symm] at h
      exact h
    have h1 := mem_closure_image (hφcont x₀ hx₀) hmem
    rw [hφΨ x₀ r' hx₀r.symm] at h1
    refine closure_mono ?_ h1
    rintro _ ⟨x, ⟨hxS, hxd⟩, rfl⟩
    exact ⟨hYmem x hxS, by rw [← hdA x hxS]; exact hxd⟩
  -- local analytic parametrisation by charts of the source
  have hloc : ∀ y ∈ D.Y, MvPolynomial.eval (polyMap D.P y) D.δ ≠ 0 →
      ∃ (u : (Fin n → ℂ) → Fin m → ℂ) (z : Fin n → ℂ), AnalyticAt ℂ u z ∧ u z = y ∧
        (∀ᶠ z' in 𝓝 z, u z' ∈ D.Y) ∧ Function.Injective (fderiv ℂ u z) := by
    rintro _ ⟨r', hr', rfl⟩ -
    obtain ⟨x₀, hx₀, hx₀r⟩ := hR₀ r' hr'
    have hz₀t := mem_extChartAt_target (I := 𝓘(ℂ, Fin n → ℂ)) x₀
    refine ⟨φ ∘ (extChartAt 𝓘(ℂ, Fin n → ℂ) x₀).symm, extChartAt 𝓘(ℂ, Fin n → ℂ) x₀ x₀,
      ?_, ?_, ?_, ?_⟩
    · refine analyticAt_comp_extChartAt_symm hz₀t ?_
      rw [extChartAt_to_inv]
      exact contMDiffAt_pi_module_iff.mpr fun j =>
        (contMDiffAt_coordValue W hT (a j) hx₀.2).comp x₀ (hs x₀)
    · rw [Function.comp_apply, extChartAt_to_inv]
      exact hφΨ x₀ r' hx₀r.symm
    · have hS : S ∈ 𝓝 ((extChartAt 𝓘(ℂ, Fin n → ℂ) x₀).symm
          (extChartAt 𝓘(ℂ, Fin n → ℂ) x₀ x₀)) := by
        rw [extChartAt_to_inv]
        exact hSo.mem_nhds hx₀
      filter_upwards [(continuousAt_extChartAt_symm x₀).preimage_mem_nhds hS] with z hz
      exact hYmem _ hz
    · exact injective_fderiv_coordValue W hT hs hx₀.2 (himm x₀) a hsurj
  -- the given point satisfies every polynomial equation of the piece
  obtain ⟨rq, hrq⟩ := exists_rationalPoint_lift W q hqW
  have hζ : ∀ F : MvPolynomial (Fin m) ℂ, (∀ y ∈ D.Y, MvPolynomial.eval y F = 0) →
      MvPolynomial.eval (Ψ rq) F = 0 := by
    intro F hF
    let cF := (sectionsCoordEquiv W).symm (MvPolynomial.aeval a F)
    have hsub : (fun x => (s x).left (IsLocalRing.closedPoint ℂ)) '' M₀ ⊆
        ((T.left.basicOpen cF : Set T.left))ᶜ := by
      rintro _ ⟨x, hx, rfl⟩ hb
      have hxW : (s x).left (IsLocalRing.closedPoint ℂ) ∈ W := T.left.basicOpen_le cF hb
      obtain ⟨r'', hr'', hr''x⟩ := hlift x ⟨hx, hxW⟩
      apply (mem_basicOpen_iff_localValue_ne_zero cF (s x)).mp hb
      change coordValue W (MvPolynomial.aeval a F) (s x) = 0
      rw [← hr''x, coordValue_comp, hEaeval]
      exact hF _ ⟨r'', hr'', rfl⟩
    have hqZ := closure_minimal hsub (T.left.basicOpen cF).isOpen.isClosed_compl hq
    have h0 := localValue_eq_zero_of_notMem_basicOpen cF hqZ
    change coordValue W (MvPolynomial.aeval a F) q = 0 at h0
    rw [← hrq, coordValue_comp, hEaeval] at h0
    exact h0
  obtain ⟨r'', hr'', hΨr''⟩ := D.mem_of_forall_eval_eq_zero (n := n)
    (by rw [Fintype.card_fin]; exact hrn) hdense hloc hζ
  obtain ⟨x, hx, hxr⟩ := hr''
  refine ⟨x, hx, ?_⟩
  rw [hxr, hΨemb.injective hΨr'', hrq]

end Langlands.AlgebraicGeometry.PointManifold
