import Langlands.Cohomology.ArtinComparison.ProperCocycleSectionsReduction
import Langlands.Analysis.ConvergentPowerSeries.Nullstellensatz
import Langlands.Cohomology.ArtinComparison.ClosedImmersionVanishingGerms
import Langlands.Cohomology.ArtinComparison.EtaleCoordinateValues
import Langlands.Cohomology.ArtinComparison.ComplexClosedQuotient
import Langlands.Cohomology.ArtinComparison.ProperGAGAFibre
import Langlands.GroupScheme.SchemeActionRationalOrbit

/-! # Holomorphic germs vanishing on a reduced closed subscheme: proof

This file proves `ClosedImmersionVanishingGermsStatement` (Serre, GAGA, n° 6, Proposition 4) by
reduction to the analytic Nullstellensatz for radical ideals of `ℂ[x_1, …, x_n]`,
`Langlands.Analysis.ConvergentPowerSeries.exists_eventuallyEq_sum_of_isRadical`.
-/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Set Filter Topology

namespace Langlands.Cohomology.ArtinComparison

open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold
open Langlands.AlgebraicGeometry.PointManifold.Analytic

section Chart

variable {Y : Over (Spec (.of ℂ))}

/-- Every complex point in a Zariski open `V` comes from a complex point of the open subscheme
`V`. -/
private theorem exists_ringPoint_comp_openOverι {V : Y.left.Opens} {z : complexPoints Y}
    (hz : z ∈ complexZariskiOpen Y V) :
    ∃ q : RingPoint ℂ (openOver ℂ Y V) ℂ, q ≫ openOverι ℂ Y V = z :=
  exists_complexPoint_openOverι V z hz

/-- The value at a complex point of the open subscheme `V` of the section over `V` with a given
image in the coordinate ring of `V` is the evaluation of that image. -/
theorem complexLocalValue_symm_openOverι {V : Y.left.Opens} [IsAffine (openOver ℂ Y V).left]
    (b : AffineCoordinateRing ℂ (openOver ℂ Y V)) (q : RingPoint ℂ (openOver ℂ Y V) ℂ) :
    complexLocalValue Y V ((sectionsCoordEquiv V).symm b) (q ≫ openOverι ℂ Y V) =
      Analytic.regularEvaluation q b := by
  rw [complexLocalValue_openOverι le_rfl]
  congr 1
  exact (sectionsCoordEquiv V).apply_symm_apply b

/-- Near a complex point of an affine open `V`, the complex points of `V` are determined, up to
any prescribed neighbourhood, by the values of a generating family of the coordinate ring of
`V`. -/
theorem exists_mem_nhds_of_generators {V : Y.left.Opens} [IsAffine (openOver ℂ Y V).left]
    {n : ℕ} {c : Fin n → AffineCoordinateRing ℂ (openOver ℂ Y V)}
    (hc : Algebra.adjoin ℂ (Set.range c) = ⊤) {y : complexPoints Y}
    (hy : y ∈ complexZariskiOpen Y V) {S : Set (complexPoints Y)} (hS : S ∈ 𝓝 y) :
    ∃ T ∈ 𝓝 (fun j => complexLocalValue Y V ((sectionsCoordEquiv V).symm (c j)) y),
      ∀ z ∈ complexZariskiOpen Y V,
        (fun j => complexLocalValue Y V ((sectionsCoordEquiv V).symm (c j)) z) ∈ T → z ∈ S := by
  obtain ⟨q₀, rfl⟩ := exists_ringPoint_comp_openOverι hy
  have hS' : (fun q => q ≫ openOverι ℂ Y V) ⁻¹' S ∈
      @nhds (RingPoint ℂ (openOver ℂ Y V) ℂ) (schemePointTopology ℂ (openOver ℂ Y V) ℂ) q₀ :=
    (isOpenEmbedding_openOverι (Y := Y) V).continuous.continuousAt.preimage_mem_nhds hS
  rw [schemePointTopology_eq_affine] at hS'
  have hemb : IsEmbedding (fun (q : RingPoint ℂ (openOver ℂ Y V) ℂ) (j : Fin n) =>
      Analytic.regularEvaluation q (c j)) :=
    (finiteCoordinateEmbedding_proof ℂ (AffineCoordinateRing ℂ (openOver ℂ Y V)) ℂ n c hc).comp
      (affineSchemePointHomeomorph ℂ (openOver ℂ Y V) ℂ).isEmbedding
  rw [hemb.isInducing.nhds_eq_comap] at hS'
  obtain ⟨T, hT, hTS⟩ := Filter.mem_comap.mp hS'
  have hval : ∀ q : RingPoint ℂ (openOver ℂ Y V) ℂ,
      (fun j => complexLocalValue Y V ((sectionsCoordEquiv V).symm (c j))
        (q ≫ openOverι ℂ Y V)) = fun j => Analytic.regularEvaluation q (c j) := fun q =>
    funext fun j => complexLocalValue_symm_openOverι (c j) q
  refine ⟨T, by rw [hval]; exact hT, fun z hz hzT => ?_⟩
  obtain ⟨q, rfl⟩ := exists_ringPoint_comp_openOverι hz
  rw [hval] at hzT
  exact hTS hzT

end Chart

section ClosedImmersion

variable {X Y : Over (Spec (.of ℂ))}

/-- A complex point whose scheme point lies in the image of a morphism locally of finite type is
the image of a complex point. -/
theorem mem_range_complexPointMap_of_mem_range (i : X ⟶ Y) [LocallyOfFiniteType i.left]
    {w : complexPoints Y} (hw : complexPointToScheme Y w ∈ Set.range i.left.base) :
    w ∈ Set.range (complexPointMap i) := by
  set p := (rationalPointEquiv ℂ Y).symm w with hp
  obtain ⟨z₀, hz₀⟩ := Langlands.GroupScheme.exists_rationalPoint_lift_of_mem_range i.left p.left hw
  let x' : RationalPoint ℂ X := Over.homMk z₀ (by
    change z₀ ≫ X.hom = 𝟙 _
    rw [← Over.w i, ← Category.assoc, hz₀]
    exact Over.w p)
  refine ⟨rationalPointEquiv ℂ X x', ?_⟩
  change rationalPointEquiv ℂ X x' ≫ i = w
  have hx : x' ≫ i = p := Over.OverMorphism.ext hz₀
  rw [← rationalPointEquiv_natural, hx, hp]
  exact Equiv.apply_symm_apply _ w

/-- A complex point of an affine open `V` at which every section over `V` vanishing on the closed
subscheme takes the value zero lies over the closed subscheme. -/
theorem complexPointToScheme_mem_range (i : X ⟶ Y) [IsClosedImmersion i.left]
    {V : Y.left.Opens} (hV : IsAffineOpen V) {w : complexPoints Y}
    (hw : w ∈ complexZariskiOpen Y V)
    (h0 : ∀ s : Γ(Y.left, V), i.left.app V s = 0 → complexLocalValue Y V s w = 0) :
    complexPointToScheme Y w ∈ Set.range i.left.base := by
  rw [← i.left.isClosedEmbedding.isClosed_range.closure_eq, ← Scheme.Hom.support_ker,
    SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem (x := complexPointToScheme Y w) (U := ⟨V, hV⟩) hw, Scheme.Hom.ker_apply,
    Scheme.mem_zeroLocus_iff]
  intro s hs hbasic
  exact complexLocalValue_ne_zero_of_mem_basicOpen s hbasic (h0 s (RingHom.mem_ker.mp hs))

end ClosedImmersion

section Main

/-- **Serre, GAGA, n° 6, Proposition 4.** A function on the complex points of a complex scheme
`P` locally of finite type, complex analytic at `y` and vanishing on the complex points of a
reduced closed subscheme `X` near `y`, is near `y` a combination, with coefficients complex
analytic at `y`, of finitely many regular functions on a Zariski open containing `y` that vanish
on `X`. -/
theorem closedImmersionVanishingGerms : ClosedImmersionVanishingGermsStatement := by
  classical
  intro X P _ _ i hi h y hh hvan
  have : IsClosedImmersion i.left := hi
  obtain ⟨U, hyU, m, a, F, hF, hhF⟩ := hh
  obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset hyU
  have hVU' : V ≤ U := hVU
  have hyV' : y ∈ complexZariskiOpen P V := hyV
  have : IsAffine (openOver ℂ P V).left := hV
  have : LocallyOfFiniteType (openOver ℂ P V).hom :=
    inferInstanceAs (LocallyOfFiniteType (V.ι ≫ P.hom))
  have hft : Algebra.FiniteType ℂ (AffineCoordinateRing ℂ (openOver ℂ P V)) := inferInstance
  obtain ⟨r, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  -- a generating family of the coordinate ring of `V` containing the restrictions of the `a k`
  obtain ⟨c, hc_def⟩ : ∃ c : Fin (r + m) → AffineCoordinateRing ℂ (openOver ℂ P V),
      c = Fin.append (fun j => φ (MvPolynomial.X j))
        (fun k => sectionsCoordEquiv V (P.left.presheaf.map (homOfLE hVU').op (a k))) :=
    ⟨_, rfl⟩
  have hc : Algebra.adjoin ℂ (Set.range c) = ⊤ := by
    refine eq_top_iff.mpr fun b _ => ?_
    obtain ⟨f, rfl⟩ := hφ b
    have hf : φ f ∈ (MvPolynomial.aeval (⇑φ ∘ MvPolynomial.X)).range :=
      ⟨f, (congrArg (fun ψ : MvPolynomial (Fin r) ℂ →ₐ[ℂ] _ => ψ f)
        (MvPolynomial.aeval_unique φ)).symm⟩
    rw [← Algebra.adjoin_range_eq_range_aeval] at hf
    refine Algebra.adjoin_mono ?_ hf
    rintro _ ⟨j, rfl⟩
    exact ⟨Fin.castAdd m j, by rw [hc_def, Fin.append_left]; rfl⟩
  have hsurj : Function.Surjective
      (MvPolynomial.aeval c : MvPolynomial (Fin (r + m)) ℂ →ₐ[ℂ] _) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, hc]
  -- the values of the generating family
  obtain ⟨ev, hev⟩ : ∃ ev : complexPoints P → Fin (r + m) → ℂ, ∀ z,
      ev z = fun j => complexLocalValue P V ((sectionsCoordEquiv V).symm (c j)) z :=
    ⟨_, fun _ => rfl⟩
  have hev_a : ∀ z ∈ complexZariskiOpen P V, ∀ k,
      ev z (Fin.natAdd r k) = complexLocalValue P U (a k) z := by
    intro z hz k
    rw [hev]
    show complexLocalValue P V ((sectionsCoordEquiv V).symm (c (Fin.natAdd r k))) z = _
    rw [hc_def, Fin.append_right, RingEquiv.symm_apply_apply]
    exact complexLocalValue_res hVU' (a k) hz
  have hev_poly : ∀ z ∈ complexZariskiOpen P V, ∀ f : MvPolynomial (Fin (r + m)) ℂ,
      complexLocalValue P V ((sectionsCoordEquiv V).symm (MvPolynomial.aeval c f)) z =
        MvPolynomial.eval (ev z) f := by
    intro z hz f
    obtain ⟨q, hqz⟩ := exists_ringPoint_comp_openOverι hz
    have he : ∀ b, complexLocalValue P V ((sectionsCoordEquiv V).symm b) z =
        Analytic.regularEvaluation q b := fun b => by
      subst hqz
      exact complexLocalValue_symm_openOverι b q
    rw [he, MvPolynomial.comp_aeval_apply, hev]
    show MvPolynomial.eval _ f = MvPolynomial.eval _ f
    congr 2
    funext j
    exact (he (c j)).symm
  -- the function on affine space
  obtain ⟨Ft, hFt⟩ : ∃ Ft : (Fin (r + m) → ℂ) → ℂ, ∀ x,
      Ft x = F (fun k => x (Fin.natAdd r k)) := ⟨_, fun _ => rfl⟩
  have hFta : AnalyticAt ℂ Ft (ev y) := by
    have hproj : AnalyticAt ℂ (fun x : Fin (r + m) → ℂ => fun k => x (Fin.natAdd r k)) (ev y) :=
      analyticAt_pi_iff.mpr fun k =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + m) => ℂ)
          (Fin.natAdd r k)).analyticAt (ev y)
    have hcomp := hF.comp_of_eq hproj (funext fun k => hev_a y hyV' k)
    rwa [show Ft = F ∘ (fun x : Fin (r + m) → ℂ => fun k => x (Fin.natAdd r k)) from
      funext hFt]
  -- the radical ideal of relations vanishing on `X`
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : MvPolynomial (Fin (r + m)) ℂ →+* Γ(X.left, i.left ⁻¹ᵁ V), ∀ f,
      Φ f = i.left.app V ((sectionsCoordEquiv V).symm (MvPolynomial.aeval c f)) :=
    ⟨(i.left.app V).hom.comp (((sectionsCoordEquiv V).symm : _ →+* _).comp
      (MvPolynomial.aeval c).toRingHom), fun _ => rfl⟩
  have hJrad : (RingHom.ker Φ).IsRadical := by
    rintro f ⟨k, hk⟩
    rw [RingHom.mem_ker, map_pow] at hk
    exact RingHom.mem_ker.mpr (IsReduced.eq_zero _ ⟨k, hk⟩)
  -- vanishing of `Ft` on the zero locus of the relations near `ev y`
  have hS : {z | (z ∈ Set.range (complexPointMap i) → h z = 0) ∧
      h z = F (fun k => complexLocalValue P U (a k) z)} ∈ 𝓝 y := by
    filter_upwards [hvan, hhF] with z h1 h2 using ⟨h1, h2⟩
  obtain ⟨T, hT, hTS⟩ := exists_mem_nhds_of_generators hc hyV' hS
  rw [← hev] at hT
  have hvan' : ∀ᶠ x in 𝓝 (ev y), (∀ f ∈ RingHom.ker Φ, MvPolynomial.eval x f = 0) →
      Ft x = 0 := by
    filter_upwards [hT] with x hxT hxJ
    have hker : RingHom.ker (MvPolynomial.aeval c :
          MvPolynomial (Fin (r + m)) ℂ →ₐ[ℂ] _).toRingHom ≤
        RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin (r + m)) ℂ →ₐ[ℂ] ℂ).toRingHom := by
      intro f hf
      rw [RingHom.mem_ker] at hf ⊢
      have hf' : MvPolynomial.aeval c f = 0 := hf
      show MvPolynomial.eval x f = 0
      refine hxJ f ?_
      rw [RingHom.mem_ker, hΦ, hf', map_zero, map_zero]
    obtain ⟨p, hp⟩ : ∃ p : AffineCoordinateRing ℂ (openOver ℂ P V) →ₐ[ℂ] ℂ,
        ∀ f, p (MvPolynomial.aeval c f) = MvPolynomial.eval x f :=
      ⟨AlgHom.liftOfSurjective _ hsurj _ hker, fun f => by
        rw [AlgHom.liftOfSurjective_apply]
        rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : RingPoint ℂ (openOver ℂ P V) ℂ,
        ∀ b, Analytic.regularEvaluation q b = p b :=
      ⟨(affineSchemePointEquiv ℂ (openOver ℂ P V) ℂ).symm (AlgPoint.ofAlgHom p), fun b => by
        change ((affineSchemePointEquiv ℂ (openOver ℂ P V) ℂ)
          ((affineSchemePointEquiv ℂ (openOver ℂ P V) ℂ).symm (AlgPoint.ofAlgHom p))).toAlgHom b =
            p b
        rw [Equiv.apply_symm_apply]
        rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : complexPoints P, w = q ≫ openOverι ℂ P V := ⟨_, rfl⟩
    have hwV : w ∈ complexZariskiOpen P V := by
      subst hw
      exact mem_of_complexPoint_openOverι q
    have hvalw : ∀ b, complexLocalValue P V ((sectionsCoordEquiv V).symm b) w =
        Analytic.regularEvaluation q b := fun b => by
      subst hw
      exact complexLocalValue_symm_openOverι b q
    have hevq : ev w = x := by
      rw [hev]
      funext j
      rw [hvalw, hq, ← MvPolynomial.aeval_X (R := ℂ) c j, hp, MvPolynomial.eval_X]
    obtain ⟨h1, h2⟩ := hTS w hwV (by rw [← hev, hevq]; exact hxT)
    have hrange : w ∈ Set.range (complexPointMap i) := by
      refine mem_range_complexPointMap_of_mem_range i (complexPointToScheme_mem_range i hV hwV ?_)
      intro s hs
      obtain ⟨f, hf⟩ := hsurj (sectionsCoordEquiv V s)
      have hs' : s = (sectionsCoordEquiv V).symm (MvPolynomial.aeval c f) := by
        rw [hf, RingEquiv.symm_apply_apply]
      rw [hs', hev_poly _ hwV, hevq]
      exact hxJ f (by rw [RingHom.mem_ker, hΦ, ← hs']; exact hs)
    have h3 := h1 hrange
    rw [h2] at h3
    have h5 : (fun k => x (Fin.natAdd r k)) = fun k => complexLocalValue P U (a k) w := by
      rw [← hevq]
      funext k
      exact hev_a w hwV k
    rw [hFt, h5]
    exact h3
  obtain ⟨M, f, g, hfJ, hg, hFeq⟩ :=
    Langlands.Analysis.ConvergentPowerSeries.exists_eventuallyEq_sum_of_isRadical hJrad hFta
      hvan'
  refine ⟨V, hyV', M, fun k => (sectionsCoordEquiv V).symm (MvPolynomial.aeval c (f k)),
    fun k z => g k (ev z), fun k => ?_, fun k => ?_, ?_⟩
  · have h0 := hfJ k
    rwa [RingHom.mem_ker, hΦ] at h0
  · refine ⟨V, hyV, r + m, fun j => (sectionsCoordEquiv V).symm (c j), g k, ?_,
      Eventually.of_forall fun z => congrArg (g k) (hev z)⟩
    have hgk := hg k
    rw [hev] at hgk
    exact hgk
  · have hevc : ContinuousAt ev y := by
      rw [show ev = fun z j => complexLocalValue P V ((sectionsCoordEquiv V).symm (c j)) z from
        funext hev]
      exact continuousAt_pi.mpr fun j => continuousAt_complexLocalValue _ hyV'
    filter_upwards [hhF, (complexZariskiOpen P V).isOpen.mem_nhds hyV',
      hevc.eventually hFeq] with z h1 h2 h3
    have h4 : F (fun k => complexLocalValue P U (a k) z) = Ft (ev z) := by
      rw [hFt]
      congr 1
      funext k
      exact (hev_a z h2 k).symm
    change h z = _
    rw [h1, h4, h3]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hev_poly z h2]

end Main

end Langlands.Cohomology.ArtinComparison
