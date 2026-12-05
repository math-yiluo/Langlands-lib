import Langlands.AlgebraicGeometry.PointManifold.Analytic.AffineProjectionSmooth
import Langlands.AlgebraicGeometry.PointManifold.Analytic.ClosedImageDependence
import Langlands.Analysis.SeveralComplex.AdaptedFiniteProjection

/-! # Smoothness on an affine chart of a closed complex submanifold

The identity theorem makes the algebra of regular functions restricted to a connected piece
an integral domain. In a finite system of affine coordinates, a finite projection adapted to
the tangent space then supplies the affine smoothness criterion used in
`reducedSubmanifoldSmooth`.
-/

noncomputable section

open CategoryTheory Set Filter Function Topology
open _root_.AlgebraicGeometry
open scoped Manifold ContDiff

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology Langlands.Analysis.SeveralComplex

attribute [local instance] rationalSchemeTopology

variable {T : Over (Spec (CommRingCat.of ℂ))} {N : ℕ}
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [CompactSpace M]

/-- In a standard smooth affine chart meeting the image of a holomorphically embedded compact
manifold in a single connected piece, the ideal of that piece has a smooth principal
neighborhood of the chosen point. The closed image hypothesis supplies the algebraic
dependence of any `d + 1` regular functions. -/
theorem exists_isStandardSmoothOfRelativeDimension_away_of_submanifold
    (hT : SmoothOfRelativeDimension N T.hom) {s : M → RationalPoint ℂ T}
    (hs : letI := smoothSchemePointCharts hT
      ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) ω s)
    (himm : letI := smoothSchemePointCharts hT
      ∀ x, Injective (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) s x))
    (hemb : IsClosedEmbedding s) (C : TopologicalSpace.Closeds T.left)
    (hCs : ∀ q : RationalPoint ℂ T, q.left (IsLocalRing.closedPoint ℂ) ∈ C ↔ q ∈ range s)
    {W : T.left.Opens} (hW : IsAffineOpen W)
    (hA : letI : IsAffine (openOver ℂ T W).left := hW
      Algebra.IsStandardSmoothOfRelativeDimension N ℂ (AffineCoordinateRing ℂ (openOver ℂ T W)))
    {M₀ : Set M} (hM₀o : IsOpen M₀) (hM₀p : IsPreconnected M₀) (hM₀c : IsClosed M₀)
    (I : Ideal (AffineCoordinateRing ℂ (openOver ℂ T W)))
    (hI : ∀ c, c ∈ I ↔ ∀ x ∈ M₀, (s x).left (IsLocalRing.closedPoint ℂ) ∈ W →
      coordValue W c (s x) = 0)
    {x₀ : M} (hx₀ : x₀ ∈ M₀) (hxW : (s x₀).left (IsLocalRing.closedPoint ℂ) ∈ W) :
    letI : IsAffine (openOver ℂ T W).left := hW
    ∃ c, coordValue W c (s x₀) ≠ 0 ∧ Algebra.IsStandardSmoothOfRelativeDimension d ℂ
      (Localization.Away (Ideal.Quotient.mk I c)) := by
  classical
  let := smoothSchemePointCharts hT
  let X := openOver ℂ T W
  let A := AffineCoordinateRing ℂ X
  have : IsAffine X.left := hW
  have : Algebra.IsStandardSmooth ℂ A := hA.isStandardSmooth
  obtain ⟨m, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℂ A)
  let a : Fin m → A := fun j => f (MvPolynomial.X j)
  have ha : Surjective (MvPolynomial.aeval a : MvPolynomial (Fin m) ℂ →ₐ[ℂ] A) :=
    (MvPolynomial.aeval_unique f) ▸ hf
  let S : Set M := {x | x ∈ M₀ ∧ (s x).left (IsLocalRing.closedPoint ℂ) ∈ W}
  have hSo : IsOpen S := hM₀o.inter (isOpen_setOf_closedPoint_mem hT hs.continuous W)
  have hxS : x₀ ∈ S := ⟨hx₀, hxW⟩
  let k : RationalPoint ℂ X → RationalPoint ℂ T := fun r => r ≫ openOverι ℂ T W
  have hk : Continuous k := continuous_rationalSchemePointMap ℂ (openOverι ℂ T W)
  let R : Set (RationalPoint ℂ X) := k ⁻¹' (s '' M₀)
  have hRc : IsClosed R := (hemb.isClosedMap _ hM₀c).preimage hk
  let E (r : RationalPoint ℂ X) : A →ₐ[ℂ] ℂ :=
    Analytic.regularEvaluation (rationalPointEquiv ℂ X r)
  have hE (c : A) (r : RationalPoint ℂ X) (x : M) (hr : k r = s x) :
      E r c = coordValue W c (s x) := by
    rw [← hr, coordValue_comp]
  let Ψ (r : RationalPoint ℂ X) (j : Fin m) := E r (a j)
  let φ (x : M) (j : Fin m) := coordValue W (a j) (s x)
  have hΨ : IsClosedEmbedding Ψ := isClosedEmbedding_coordinates W a
    ((MvPolynomial.aeval_range a).symm.trans ((AlgHom.range_eq_top _).mpr ha))
  have hΨφ (r : RationalPoint ℂ X) (x : M) (hr : k r = s x) : Ψ r = φ x :=
    funext fun j => hE (a j) r x hr
  have hlift (x : M) (hx : x ∈ S) : ∃ r ∈ R, k r = s x := by
    obtain ⟨r, hr⟩ := exists_rationalPoint_lift W (s x) hx.2
    exact ⟨r, ⟨x, hx.1, hr.symm⟩, hr⟩
  have hR : ∀ r ∈ R, ∃ x ∈ S, s x = k r := by
    rintro r ⟨x, hx, hr⟩
    exact ⟨x, ⟨hx, hr ▸ mem_of_openOverι W r⟩, hr⟩
  obtain ⟨r₀, hr₀, hkr₀⟩ := hlift x₀ hxS
  have : Nonempty R := ⟨⟨r₀, hr₀⟩⟩
  let Φ : A →ₐ[ℂ] (R → ℂ) := AlgHom.pi fun r => E r.1
  let B := Φ.range
  have hzero (c : A) : Φ c = 0 ↔ ∀ x ∈ S, coordValue W c (s x) = 0 := by
    constructor
    · intro hc x hx
      obtain ⟨r, hr, hkr⟩ := hlift x hx
      exact (hE c r x hkr).symm.trans (congrFun hc ⟨r, hr⟩)
    · intro hc
      funext r
      obtain ⟨x, hx, hxr⟩ := hR r.1 r.2
      exact (hE c r.1 x hxr.symm).trans (hc x hx)
  have hprop (c : A) (O : Set M) (hO : IsOpen O) (hOS : O ⊆ S) (hne : O.Nonempty)
      (h0 : ∀ x ∈ O, coordValue W c (s x) = 0) : Φ c = 0 := by
    refine (hzero c).mpr fun y hy => ?_
    have hZ := closedPoint_mem_of_isPreconnected hT hs hM₀p hO
      (fun x hx => (hOS hx).1) hne
      (Z := ((T.left.basicOpen ((sectionsCoordEquiv W).symm c) : Set T.left))ᶜ)
      (T.left.basicOpen _).isOpen.isClosed_compl
      (fun x hx hx' => (mem_basicOpen_iff_localValue_ne_zero _ _).mp hx' (h0 x hx)) y hy.1
    by_contra hne'
    exact hZ ((mem_basicOpen_iff_localValue_ne_zero _ _).mpr hne')
  have hcont (c : A) (x : M) (hx : x ∈ S) : ContinuousAt (fun x => coordValue W c (s x)) x :=
    ((contMDiffAt_coordValue W hT c hx.2).comp x (hs x)).continuousAt
  have : NoZeroDivisors B := by
    refine ⟨fun {g g'} hgg' => ?_⟩
    obtain ⟨c, hc⟩ := Φ.rangeRestrict_surjective g
    obtain ⟨c', hc'⟩ := Φ.rangeRestrict_surjective g'
    by_cases hz : Φ c = 0
    · exact Or.inl (hc.symm.trans (Subtype.ext hz))
    right
    have hprod' : Φ.rangeRestrict (c * c') = 0 := by rw [map_mul, hc, hc', hgg']
    have hprod : Φ (c * c') = 0 := congrArg Subtype.val hprod'
    obtain ⟨x, hx, hnx⟩ : ∃ x ∈ S, coordValue W c (s x) ≠ 0 := by
      rw [hzero] at hz
      push Not at hz
      exact hz
    let O : Set M := S ∩ {y | coordValue W c (s y) ≠ 0}
    have hO : IsOpen O := by
      rw [isOpen_iff_mem_nhds]
      exact fun y hy => inter_mem (hSo.mem_nhds hy.1)
        ((hcont c y hy.1).preimage_mem_nhds (isOpen_ne.mem_nhds hy.2))
    refine hc'.symm.trans (Subtype.ext (hprop c' O hO inter_subset_left ⟨x, hx, hnx⟩ ?_))
    intro y hy
    have hp := (hzero _).mp hprod y hy.1
    rw [coordValue_mul] at hp
    exact (mul_eq_zero.mp hp).resolve_left hy.2
  have : IsDomain B := NoZeroDivisors.to_isDomain B
  have : Algebra.FiniteType ℂ B :=
    Algebra.FiniteType.of_surjective Φ.rangeRestrict Φ.rangeRestrict_surjective
  let b (i : Fin m) : B := Φ.rangeRestrict (a i)
  have hbval (F : MvPolynomial (Fin m) ℂ) :
      MvPolynomial.aeval b F = Φ.rangeRestrict (MvPolynomial.aeval a F) :=
    (MvPolynomial.comp_aeval_apply a Φ.rangeRestrict F).symm
  have hb : Surjective (MvPolynomial.aeval b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] B) := by
    intro g
    obtain ⟨c, rfl⟩ := Φ.rangeRestrict_surjective g
    obtain ⟨F, rfl⟩ := ha c
    exact ⟨F, hbval F⟩
  have hdep (g : Fin (d + 1) → B) :
      ∃ F : MvPolynomial (Fin (d + 1)) ℂ, F ≠ 0 ∧ MvPolynomial.aeval g F = 0 := by
    choose c hc using fun i => Φ.rangeRestrict_surjective (g i)
    obtain ⟨F, hF, hvan⟩ := exists_relation_of_isClosed hT hs C hCs hW
      (fun i => (sectionsCoordEquiv W).symm (c i))
    refine ⟨F, hF, ?_⟩
    rw [show g = fun i => Φ.rangeRestrict (c i) from (funext hc).symm]
    change (MvPolynomial.aeval (fun i => Φ.rangeRestrict (c i)) F : Φ.range) = 0
    rw [← MvPolynomial.comp_aeval_apply c Φ.rangeRestrict F]
    apply Subtype.ext
    refine (hzero _).mpr fun x hx => ?_
    rw [coordValue_aeval W c _ hx.2]
    simpa only [coordValue, localValue_of_mem _ hx.2, RingEquiv.symm_apply_apply]
      using hvan x hx.2
  let Y := Ψ '' R
  have hY : IsClosed Y := hΨ.isClosedMap _ hRc
  have hYmem (x : M) (hx : x ∈ S) : φ x ∈ Y := by
    obtain ⟨r, hr, hkr⟩ := hlift x hx
    exact ⟨r, hr, hΨφ r x hkr⟩
  have hFeval (r : RationalPoint ℂ X) (F : MvPolynomial (Fin m) ℂ) :
      E r (MvPolynomial.aeval a F) = MvPolynomial.eval (Ψ r) F :=
    MvPolynomial.comp_aeval_apply a (E r) F
  have hzeroY (F : MvPolynomial (Fin m) ℂ) (hF : MvPolynomial.aeval b F = 0) :
      ∀ y ∈ Y, MvPolynomial.eval y F = 0 := by
    rintro _ ⟨r, hr, rfl⟩
    rw [← hFeval]
    exact congrFun (congrArg Subtype.val ((hbval F).symm.trans hF)) ⟨r, hr⟩
  let e (x : M) := extChartAt 𝓘(ℂ, Fin d → ℂ) x
  have hchart (x : M) (hx : x ∈ S) :
      AnalyticAt ℂ (φ ∘ (e x).symm) (e x x) ∧
      (∀ᶠ z in 𝓝 (e x x), (e x).symm z ∈ S) ∧
      Injective (fderiv ℂ (φ ∘ (e x).symm) (e x x)) := by
    have hS : S ∈ 𝓝 ((e x).symm (e x x)) := by
      rw [show (e x).symm (e x x) = x from extChartAt_to_inv x]
      exact hSo.mem_nhds hx
    refine ⟨?_, (continuousAt_extChartAt_symm x).preimage_mem_nhds hS, ?_⟩
    · refine analyticAt_comp_extChartAt_symm (mem_extChartAt_target (I := 𝓘(ℂ, Fin d → ℂ)) x) ?_
      rw [extChartAt_to_inv]
      exact contMDiffAt_pi_module_iff.mpr fun j =>
        (contMDiffAt_coordValue W hT (a j) hx.2).comp x (hs x)
    · exact injective_fderiv_coordValue W hT hs hx.2 (himm x) a ha
  let Q (x : M) : A →ₐ[ℂ] ℂ := if hx : x ∈ S then E (hlift x hx).choose else E r₀
  have hQ (x : M) (hx : x ∈ S) (c : A) : Q x c = coordValue W c (s x) := by
    simp only [Q, dite_eq_left hx]
    exact hE c _ x (hlift x hx).choose_spec.2
  let q := Q ∘ (e x₀).symm
  let z := e x₀ x₀
  let u (z' : Fin d → ℂ) (i : Fin m) := q z' (a i)
  have hqz (c : A) : q z c = coordValue W c (s x₀) := by
    change Q ((e x₀).symm (e x₀ x₀)) c = _
    rw [show (e x₀).symm (e x₀ x₀) = x₀ from extChartAt_to_inv x₀]
    exact hQ x₀ hxS c
  have huEq : u =ᶠ[𝓝 z] φ ∘ (e x₀).symm :=
    (hchart x₀ hxS).2.1.mono fun z' hz' => funext fun i => hQ _ hz' (a i)
  have hu : AnalyticAt ℂ u z := (hchart x₀ hxS).1.congr huEq.symm
  have huY : ∀ᶠ z' in 𝓝 z, u z' ∈ Y :=
    ((hchart x₀ hxS).2.1.and huEq).mono fun _ hz' => hz'.2 ▸ hYmem _ hz'.1
  have huinj : Injective (fderiv ℂ u z) := by
    rw [huEq.fderiv_eq (𝕜 := ℂ)]
    exact (hchart x₀ hxS).2.2
  obtain ⟨D, hDY, hbij, hδ⟩ :=
    exists_finiteProjectionData_of_tangent b hb hdep hY hzeroY hu huY huinj
  have hdense : ∀ y ∈ D.Y, y ∈ closure {y' | y' ∈ D.Y ∧
      MvPolynomial.eval (polyMap D.P y') D.δ ≠ 0} := by
    rw [hDY]
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨x, hx, hxr⟩ := hR r hr
    let c : A := MvPolynomial.aeval a (MvPolynomial.bind₁ D.P D.δ)
    let U : Set M := S ∩ {x | coordValue W c (s x) ≠ 0}
    have hxcl : x ∈ closure U := by
      refine mem_closure_iff_nhds.mpr fun V hV => ?_
      by_contra hne
      apply hδ
      rw [hbval]
      apply Subtype.ext
      refine hprop c (interior V ∩ S) (isOpen_interior.inter hSo) inter_subset_right
        ⟨x, mem_interior_iff_mem_nhds.mpr hV, hx⟩ fun y hy => ?_
      by_contra hyne
      exact hne ⟨y, interior_subset hy.1, hy.2, hyne⟩
    have hφcont : ContinuousAt φ x := continuousAt_pi.mpr fun i => hcont (a i) x hx
    rw [hΨφ r x hxr.symm]
    refine closure_mono ?_ (mem_closure_image hφcont hxcl)
    rintro _ ⟨x', ⟨hx', hne⟩, rfl⟩
    refine ⟨hYmem x' hx', ?_⟩
    change coordValue W (MvPolynomial.aeval a (MvPolynomial.bind₁ D.P D.δ)) (s x') ≠ 0 at hne
    rw [coordValue_aeval W a _ hx'.2] at hne
    change MvPolynomial.aeval (φ x') (MvPolynomial.bind₁ D.P D.δ) ≠ 0 at hne
    rwa [MvPolynomial.aeval_bind₁] at hne
  have hloc : ∀ y ∈ D.Y, MvPolynomial.eval (polyMap D.P y) D.δ ≠ 0 →
      ∃ (u : (Fin d → ℂ) → Fin m → ℂ) (z : Fin d → ℂ), AnalyticAt ℂ u z ∧ u z = y ∧
        (∀ᶠ z' in 𝓝 z, u z' ∈ D.Y) ∧ Injective (fderiv ℂ u z) := by
    rw [hDY]
    rintro _ ⟨r, hr, rfl⟩ -
    obtain ⟨x, hx, hxr⟩ := hR r hr
    obtain ⟨hana, hevent, hinj⟩ := hchart x hx
    refine ⟨φ ∘ (e x).symm, e x x, hana, ?_, hevent.mono fun _ hz' => hYmem _ hz', hinj⟩
    simpa only [Function.comp_apply, extChartAt_to_inv, e] using (hΨφ r x hxr.symm).symm
  have hcover : ∀ U ∈ 𝓝 z, ∃ V ∈ 𝓝 (u z), V ∩ D.Y ⊆ u '' U := by
    intro U hU
    let O := (e x₀).source ∩ e x₀ ⁻¹' U
    have hO : O ∈ 𝓝 x₀ := inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt x₀).preimage_mem_nhds hU)
    rw [hemb.isInducing.nhds_eq_comap] at hO
    obtain ⟨V₁, hV₁, hV₁O⟩ := Filter.mem_comap.mp hO
    have hV₂ : k ⁻¹' V₁ ∈ 𝓝 r₀ :=
      hk.continuousAt.preimage_mem_nhds (hkr₀.symm ▸ hV₁)
    rw [hΨ.isInducing.nhds_eq_comap] at hV₂
    obtain ⟨V, hV, hVV₂⟩ := Filter.mem_comap.mp hV₂
    have heq : u z = Ψ r₀ := funext fun i => (hqz _).trans (hE _ r₀ x₀ hkr₀).symm
    refine ⟨V, heq ▸ hV, ?_⟩
    rw [hDY]
    rintro y ⟨hyV, r, hr, rfl⟩
    obtain ⟨x, hx, hxr⟩ := hR r hr
    have hxO : x ∈ O := hV₁O (show s x ∈ V₁ from hxr.symm ▸ hVV₂ hyV)
    refine ⟨e x₀ x, hxO.2, ?_⟩
    change (fun i => Q ((e x₀).symm (e x₀ x)) (a i)) = Ψ r
    rw [(e x₀).left_inv hxO.1, hΨφ r x hxr.symm]
    exact funext fun i => hQ x hx (a i)
  have hq (c : A) : DifferentiableAt ℂ (fun z' => q z' c) z := by
    have hd : AnalyticAt ℂ ((fun x => coordValue W c (s x)) ∘ (e x₀).symm) z := by
      refine analyticAt_comp_extChartAt_symm (mem_extChartAt_target (I := 𝓘(ℂ, Fin d → ℂ)) x₀) ?_
      rw [extChartAt_to_inv]
      exact (contMDiffAt_coordValue W hT c hxW).comp x₀ (hs x₀)
    exact (hd.congr ((hchart x₀ hxS).2.1.mono fun _ hz' => (hQ _ hz' c).symm)).differentiableAt
  have hIq : ∀ c ∈ I, ∀ᶠ z' in 𝓝 z, q z' c = 0 := fun c hc =>
    (hchart x₀ hxS).2.1.mono fun _ hz' => (hQ _ hz' c).trans ((hI c).mp hc _ hz'.1 hz'.2)
  have hvan (F : MvPolynomial (Fin m) ℂ) (hF : ∀ y ∈ D.Y, MvPolynomial.eval y F = 0) :
      MvPolynomial.aeval a F ∈ I := by
    refine (hI _).mpr fun x hx hx' => ?_
    rw [coordValue_aeval W a _ hx']
    exact hF (φ x) (hDY ▸ hYmem x ⟨hx, hx'⟩)
  obtain ⟨c, hc, hstd⟩ := Analytic.exists_isStandardSmoothOfRelativeDimension_away_of_projection
    hA a ha I q z hq hIq D hdense hloc hu (hDY ▸ huY) hcover hbij hvan
  exact ⟨c, (hqz c) ▸ hc, hstd⟩

end Langlands.AlgebraicGeometry.PointManifold
