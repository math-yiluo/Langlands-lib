import Langlands.AlgebraicGeometry.PointManifold.Analytic.UnramifiedLocalDiffeomorph
import Langlands.AlgebraicGeometry.PointManifold.Analytic.AffineOpenCoordinates
import Langlands.AlgebraicGeometry.PointTopology.SchemeTopologyExistenceProofs
import Langlands.Cohomology.ArtinComparison.NormalCrossingsBoundedExtension
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Values of sections in étale coordinates

Let `Y` be a scheme over `ℂ`, `W` an open of `Y` and `v₁, …, vₙ` functions on `W` defining an
étale morphism `W ⟶ 𝔸ⁿ_ℂ`. This file shows that the values `ψ y = (vᵢ(y))ᵢ` at complex points
form a local homeomorphism from the complex points of `W` to `ℂⁿ`, and that the value of every
section of the structure sheaf is, near a complex point of `W`, an analytic function of `ψ`. -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Set Filter Topology
open scoped ContDiff Manifold

namespace Langlands.Cohomology.ArtinComparison

open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold
open Langlands.AlgebraicGeometry.PointManifold.Analytic

/-! ### Complex points of `Spec ℂ[X₁, …, Xₙ]` -/

section Polynomial

variable (n : ℕ)

/-- The homeomorphism from `ℂⁿ` to the complex points of `Spec ℂ[X₁, …, Xₙ]`. -/
def polynomialPointEquiv :
    (Fin n → ℂ) ≃ₜ RingPoint ℂ (ringTest ℂ (MvPolynomial (Fin n) ℂ)) ℂ :=
  (AlgPoint.polynomialPointHomeomorph (R := ℂ) (S := ℂ) (Fin n)).symm.trans
    ((affineSchemePointHomeomorph ℂ (ringTest ℂ (MvPolynomial (Fin n) ℂ)) ℂ).trans
      (AlgPoint.congr (spectrumCoordinateAlgEquiv ℂ (MvPolynomial (Fin n) ℂ)))).symm

theorem regularEvaluation_polynomialPointEquiv (x : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ) :
    Analytic.regularEvaluation (polynomialPointEquiv n x)
        ((spectrumCoordinateAlgEquiv ℂ (MvPolynomial (Fin n) ℂ)).symm P) =
      MvPolynomial.aeval x P := by
  let H := (affineSchemePointHomeomorph ℂ (ringTest ℂ (MvPolynomial (Fin n) ℂ)) ℂ).trans
    (AlgPoint.congr (spectrumCoordinateAlgEquiv ℂ (MvPolynomial (Fin n) ℂ)))
  have h := H.apply_symm_apply (AlgPoint.ofAlgHom (MvPolynomial.aeval x))
  exact congrArg (fun y : AlgPoint ℂ (MvPolynomial (Fin n) ℂ) ℂ => y P) h

theorem polynomialPointEquiv_symm_apply
    (p : RingPoint ℂ (ringTest ℂ (MvPolynomial (Fin n) ℂ)) ℂ) (i : Fin n) :
    (polynomialPointEquiv n).symm p i =
      Analytic.regularEvaluation p
        ((spectrumCoordinateAlgEquiv ℂ (MvPolynomial (Fin n) ℂ)).symm (MvPolynomial.X i)) :=
  rfl

theorem smoothOfRelativeDimension_polynomial :
    SmoothOfRelativeDimension n (ringTest ℂ (MvPolynomial (Fin n) ℂ)).hom := by
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)).2
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := n)).2 inferInstance

theorem contMDiff_polynomialPointEquiv
    (hY : SmoothOfRelativeDimension n (ringTest ℂ (MvPolynomial (Fin n) ℂ)).hom) :
    letI := smoothAffineChartedSpace ℂ (ringTest ℂ (MvPolynomial (Fin n) ℂ)) n hY
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (polynomialPointEquiv n) := by
  let := smoothAffineChartedSpace ℂ (ringTest ℂ (MvPolynomial (Fin n) ℂ)) n hY
  apply ((smoothAffineRegularAtlas ℂ (ringTest ℂ (MvPolynomial (Fin n) ℂ)) n hY
    ).contMDiff_iff_regularAnalytic 𝓘(ℂ, Fin n → ℂ) (polynomialPointEquiv n)).mpr
  intro r x
  apply ContDiffAt.contMDiffAt
  change ContDiffAt ℂ ω (fun y => Analytic.regularEvaluation (polynomialPointEquiv n y) r) x
  have heval (y : Fin n → ℂ) : Analytic.regularEvaluation (polynomialPointEquiv n y) r =
      MvPolynomial.aeval y (spectrumCoordinateAlgEquiv ℂ (MvPolynomial (Fin n) ℂ) r) := by
    rw [← regularEvaluation_polynomialPointEquiv, AlgEquiv.symm_apply_apply]
  rw [funext heval]
  exact (AnalyticAt.aeval_mvPolynomial (𝕜 := ℂ) (A := ℂ) (B := ℂ) (f := id)
    (fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt x)
    (spectrumCoordinateAlgEquiv ℂ (MvPolynomial (Fin n) ℂ) r)).contDiffAt

end Polynomial

/-! ### Étale coordinates on an affine scheme -/

section Affine

variable {n : ℕ} {Z : Over (Spec (CommRingCat.of ℂ))}

/-- The morphism `Z ⟶ Spec ℂ[X₁, …, Xₙ]` given by `n` global functions on `Z`. -/
def polynomialMap (Z : Over (Spec (CommRingCat.of ℂ))) (c : Fin n → Γ(Z.left, ⊤)) :
    Z ⟶ ringTest ℂ (MvPolynomial (Fin n) ℂ) :=
  Over.homMk (AffineSpace.homOfVector Z.hom c ≫
    (AffineSpace.SpecIso (Fin n) (CommRingCat.of ℂ)).hom) (by
    have h : (AffineSpace.SpecIso (Fin n) (CommRingCat.of ℂ)).hom ≫
        Spec.map (CommRingCat.ofHom MvPolynomial.C) =
          𝔸(Fin n; Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ) := by
      rw [← AffineSpace.SpecIso_inv_over, Iso.hom_inv_id_assoc]
    change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) = Z.hom
    rw [MvPolynomial.algebraMap_eq]
    refine (Category.assoc _ _ _).trans ?_
    erw [h]
    exact AffineSpace.homOfVector_over _ _)

theorem etale_polynomialMap {c : Fin n → Γ(Z.left, ⊤)}
    (hc : Etale (AffineSpace.homOfVector Z.hom c)) : Etale (polynomialMap Z c).left := by
  change Etale (AffineSpace.homOfVector Z.hom c ≫
    (AffineSpace.SpecIso (Fin n) (CommRingCat.of ℂ)).hom)
  infer_instance

theorem smoothOfRelativeDimension_of_etale {c : Fin n → Γ(Z.left, ⊤)}
    (hc : Etale (AffineSpace.homOfVector Z.hom c)) : SmoothOfRelativeDimension n Z.hom := by
  have := smoothOfRelativeDimension_polynomial n
  have := etale_polynomialMap hc
  have : SmoothOfRelativeDimension 0 (polynomialMap Z c).left :=
    (Etale.iff_smoothOfRelativeDimension_zero _).mp inferInstance
  rw [← Over.w (polynomialMap Z c)]
  have : SmoothOfRelativeDimension (0 + n)
      ((polynomialMap Z c).left ≫ (ringTest ℂ (MvPolynomial (Fin n) ℂ)).hom) := inferInstance
  simpa using this

theorem appTop_polynomialMap (c : Fin n → Γ(Z.left, ⊤)) (i : Fin n) :
    (polynomialMap Z c).left.appTop
        ((spectrumCoordinateAlgEquiv ℂ (MvPolynomial (Fin n) ℂ)).symm (MvPolynomial.X i)) =
      c i := by
  have h1 : (AffineSpace.SpecIso (Fin n) (CommRingCat.of ℂ)).hom.appTop
      ((AffineSpace.SpecIso (Fin n) (CommRingCat.of ℂ)).inv.appTop
        (AffineSpace.coord _ i)) = AffineSpace.coord _ i := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
    rfl
  rw [AffineSpace.SpecIso_inv_appTop_coord] at h1
  change (AffineSpace.homOfVector Z.hom c).appTop
    ((AffineSpace.SpecIso (Fin n) (CommRingCat.of ℂ)).hom.appTop
      ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i))) = c i
  rw [h1, AffineSpace.homOfVector_appTop_coord]

variable [IsAffine Z.left]

/-- The values of `n` global functions at a complex point of an affine scheme. -/
def coordinateValues (c : Fin n → Γ(Z.left, ⊤)) (p : RingPoint ℂ Z ℂ) : Fin n → ℂ :=
  fun i => Analytic.regularEvaluation p (c i)

theorem polynomialPointEquiv_symm_comp (c : Fin n → Γ(Z.left, ⊤)) (p : RingPoint ℂ Z ℂ) :
    (polynomialPointEquiv n).symm (p ≫ polynomialMap Z c) = coordinateValues c p := by
  funext i
  refine (polynomialPointEquiv_symm_apply n _ i).trans ?_
  refine (Analytic.regularEvaluation_postcomp _ _ _).trans ?_
  exact congrArg (Analytic.regularEvaluation p) (appTop_polynomialMap c i)

/-- Étale coordinates are a local homeomorphism on complex points. -/
theorem isLocalHomeomorph_coordinateValues {c : Fin n → Γ(Z.left, ⊤)}
    (hc : Etale (AffineSpace.homOfVector Z.hom c)) : IsLocalHomeomorph (coordinateValues c) := by
  have hZ := smoothOfRelativeDimension_of_etale hc
  have hY := smoothOfRelativeDimension_polynomial n
  let := smoothAffineChartedSpace ℂ Z n hZ
  let := smoothAffineChartedSpace ℂ (ringTest ℂ (MvPolynomial (Fin n) ℂ)) n hY
  have := etale_polynomialMap hc
  have hd := smoothAffine_isLocalDiffeomorph_etale hZ hY (polynomialMap Z c)
  have h : coordinateValues c =
      (polynomialPointEquiv n).symm ∘ fun p => p ≫ polynomialMap Z c := by
    funext p
    exact (polynomialPointEquiv_symm_comp c p).symm
  rw [h]
  exact (polynomialPointEquiv n).symm.isLocalHomeomorph.comp hd.isLocalHomeomorph

/-- Near a complex point, every regular function is an analytic function of étale
coordinates. -/
theorem exists_analyticAt_regularEvaluation {c : Fin n → Γ(Z.left, ⊤)}
    (hc : Etale (AffineSpace.homOfVector Z.hom c)) (p₀ : RingPoint ℂ Z ℂ)
    (a : AffineCoordinateRing ℂ Z) :
    ∃ G : (Fin n → ℂ) → ℂ, AnalyticAt ℂ G (coordinateValues c p₀) ∧
      ∀ᶠ p in 𝓝 p₀, Analytic.regularEvaluation p a = G (coordinateValues c p) := by
  have hZ := smoothOfRelativeDimension_of_etale hc
  have hY := smoothOfRelativeDimension_polynomial n
  let := smoothAffineChartedSpace ℂ Z n hZ
  let := smoothAffineChartedSpace ℂ (ringTest ℂ (MvPolynomial (Fin n) ℂ)) n hY
  have := smoothAffineIsManifold ℂ Z n hZ
  have := smoothAffineIsManifold ℂ (ringTest ℂ (MvPolynomial (Fin n) ℂ)) n hY
  have := etale_polynomialMap hc
  have hd := smoothAffine_isLocalDiffeomorph_etale hZ hY (polynomialMap Z c)
  have hg (p : RingPoint ℂ Z ℂ) :
      p ≫ polynomialMap Z c = polynomialPointEquiv n (coordinateValues c p) := by
    refine ((polynomialPointEquiv n).apply_symm_apply _).symm.trans ?_
    exact congrArg (polynomialPointEquiv n) (polynomialPointEquiv_symm_comp c p)
  let h := (hd p₀).localInverse
  refine ⟨fun x => Analytic.regularEvaluation (h (polynomialPointEquiv n x)) a, ?_, ?_⟩
  · have hh := (hd p₀).contMDiffAt_localInverse
    rw [hg p₀] at hh
    have hG := ((smoothAffine_contMDiff_regularEvaluation ℂ Z n hZ a) _).comp _
      (hh.comp _ ((contMDiff_polynomialPointEquiv n hY) _))
    exact hG.contDiffAt.analyticAt
  · filter_upwards [(hd p₀).localInverse_eventuallyEq_left] with p hp
    change h (p ≫ polynomialMap Z c) = p at hp
    rw [← hg p, hp]

end Affine

/-! ### Étale coordinates on a Zariski open of a complex scheme -/

section Wrapper

variable {Y : Over (Spec (CommRingCat.of ℂ))} {n : ℕ}

/-- The values at a complex point `y` of `n` functions on a Zariski open `W`, each extended by
zero outside `W`. -/
def etaleCoordinateValues (W : Y.left.Opens) (v : Fin n → Γ(W.toScheme, ⊤))
    (y : complexPoints Y) : Fin n → ℂ :=
  fun i => complexLocalValue Y W ((sectionsCoordEquiv W).symm (v i)) y

/-- At the complex points of an affine open `V ≤ U`, the value of a section over `U` is the
regular evaluation of its restriction to `V`. -/
theorem complexLocalValue_openOverι {V U : Y.left.Opens} (hVU : V ≤ U)
    [IsAffine (openOver ℂ Y V).left] (a : Γ(Y.left, U))
    (q : RingPoint ℂ (openOver ℂ Y V) ℂ) :
    complexLocalValue Y U a (q ≫ openOverι ℂ Y V) =
      Analytic.regularEvaluation q
        (V.ι.appLE U ⊤ ((Scheme.Opens.ι_preimage_self V).ge.trans (V.ι.preimage_mono hVU)) a) := by
  obtain ⟨r, rfl⟩ := (rationalPointEquiv ℂ (openOver ℂ Y V)).surjective q
  change localValue Y U a ((rationalPointEquiv ℂ Y).symm
    (rationalPointEquiv ℂ (openOver ℂ Y V) r ≫ openOverι ℂ Y V)) = _
  rw [← rationalPointEquiv_natural, Equiv.symm_apply_apply]
  exact localValue_openOver V U hVU a r

theorem appTop_homOfLE_appLE {V W : Y.left.Opens} (hVW : V ≤ W) (b : Γ(Y.left, W)) :
    (Y.left.homOfLE hVW).appTop (W.ι.appLE W ⊤ W.ι_preimage_self.ge b) =
      V.ι.appLE W ⊤ ((Scheme.Opens.ι_preimage_self V).ge.trans (V.ι.preimage_mono hVW)) b := by
  have key : ∀ (f g : V.toScheme ⟶ Y.left), f = g → ∀ (O : V.toScheme.Opens)
      (e₁ : O ≤ f ⁻¹ᵁ W) (e₂ : O ≤ g ⁻¹ᵁ W), f.appLE W O e₁ = g.appLE W O e₂ := by
    rintro f g rfl O e₁ e₂
    rfl
  have h := congrArg (fun φ => φ b) (Scheme.Hom.appLE_comp_appLE (Y.left.homOfLE hVW) W.ι W ⊤
    (Y.left.homOfLE hVW ⁻¹ᵁ ⊤) W.ι_preimage_self.ge le_rfl)
  simp only [CommRingCat.comp_apply, ← Scheme.Hom.app_eq_appLE] at h
  exact h.trans (congrArg (fun φ => φ b) (key _ _ (Y.left.homOfLE_ι hVW)
    (Y.left.homOfLE hVW ⁻¹ᵁ ⊤) _
    ((Scheme.Opens.ι_preimage_self V).ge.trans (V.ι.preimage_mono hVW))))

/-- Étale coordinates restrict to étale coordinates on a smaller open. -/
theorem etale_homOfVector_homOfLE {V W : Y.left.Opens} (hVW : V ≤ W)
    {v : Fin n → Γ(W.toScheme, ⊤)} (hv : Etale (AffineSpace.homOfVector (W.ι ≫ Y.hom) v)) :
    Etale (AffineSpace.homOfVector (V.ι ≫ Y.hom) ((Y.left.homOfLE hVW).appTop ∘ v)) := by
  rw [← Scheme.homOfLE_ι_assoc Y.left hVW, ← AffineSpace.comp_homOfVector]
  infer_instance

theorem etaleCoordinateValues_openOverι {V W : Y.left.Opens} (hVW : V ≤ W)
    [IsAffine (openOver ℂ Y V).left] (v : Fin n → Γ(W.toScheme, ⊤))
    (q : RingPoint ℂ (openOver ℂ Y V) ℂ) :
    etaleCoordinateValues W v (q ≫ openOverι ℂ Y V) =
      coordinateValues (Z := openOver ℂ Y V) ((Y.left.homOfLE hVW).appTop ∘ v) q := by
  funext i
  change complexLocalValue Y W ((sectionsCoordEquiv W).symm (v i)) (q ≫ openOverι ℂ Y V) =
    Analytic.regularEvaluation q ((Y.left.homOfLE hVW).appTop (v i))
  rw [complexLocalValue_openOverι hVW, ← appTop_homOfLE_appLE hVW]
  congr 2
  exact (sectionsCoordEquiv W).apply_symm_apply (v i)

theorem exists_isAffineOpen_lift {U : Y.left.Opens} {y : complexPoints Y}
    (hy : ((rationalPointEquiv ℂ Y).symm y).left (IsLocalRing.closedPoint ℂ) ∈ U) :
    ∃ (V : Y.left.Opens) (_ : IsAffineOpen V) (_ : V ≤ U) (q : RingPoint ℂ (openOver ℂ Y V) ℂ),
      q ≫ openOverι ℂ Y V = y := by
  obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset hy
  obtain ⟨r, hr⟩ := exists_rationalPoint_lift V _ hyV
  refine ⟨V, hV, hVU, rationalPointEquiv ℂ _ r, ?_⟩
  rw [← rationalPointEquiv_natural, hr]
  exact (rationalPointEquiv ℂ Y).apply_symm_apply y

theorem mem_of_complexPoint_openOverι {V : Y.left.Opens} (q : RingPoint ℂ (openOver ℂ Y V) ℂ) :
    ((rationalPointEquiv ℂ Y).symm (q ≫ openOverι ℂ Y V)).left (IsLocalRing.closedPoint ℂ) ∈
      V := by
  obtain ⟨r, rfl⟩ := (rationalPointEquiv ℂ (openOver ℂ Y V)).surjective q
  rw [← rationalPointEquiv_natural, Equiv.symm_apply_apply]
  exact mem_of_openOverι V r

theorem isOpenEmbedding_openOverι (V : Y.left.Opens) :
    IsOpenEmbedding (X := complexPoints (openOver ℂ Y V)) (Y := complexPoints Y)
      (fun q => q ≫ openOverι ℂ Y V) :=
  have : IsOpenImmersion (openOverι ℂ Y V).left := inferInstanceAs (IsOpenImmersion V.ι)
  isOpenEmbedding_schemePointMap ℂ ℂ (openOverι ℂ Y V)

/-- Étale coordinates on a Zariski open `W` are local coordinates on the complex points of
`W`. -/
theorem exists_openPartialHomeomorph_etaleCoordinateValues {W : Y.left.Opens}
    {v : Fin n → Γ(W.toScheme, ⊤)} (hv : Etale (AffineSpace.homOfVector (W.ι ≫ Y.hom) v))
    {y : complexPoints Y}
    (hy : ((rationalPointEquiv ℂ Y).symm y).left (IsLocalRing.closedPoint ℂ) ∈ W) :
    ∃ e : OpenPartialHomeomorph (complexPoints Y) (Fin n → ℂ), y ∈ e.source ∧
      ∀ y' ∈ e.source, ((rationalPointEquiv ℂ Y).symm y').left (IsLocalRing.closedPoint ℂ) ∈ W ∧
        e y' = etaleCoordinateValues W v y' := by
  obtain ⟨V, hV, hVW, q, rfl⟩ := exists_isAffineOpen_lift hy
  have : IsAffine V := hV
  have hc := etale_homOfVector_homOfLE hVW hv
  have hloc : IsLocalHomeomorph (fun q' : complexPoints (openOver ℂ Y V) =>
      coordinateValues (Z := openOver ℂ Y V) ((Y.left.homOfLE hVW).appTop ∘ v) q') := by
    change @IsLocalHomeomorph _ _ (schemePointTopology ℂ (openOver ℂ Y V) ℂ) _ _
    rw [schemePointTopology_eq_affine]
    exact isLocalHomeomorph_coordinateValues hc
  have hemb := isOpenEmbedding_openOverι (Y := Y) V
  obtain ⟨e₀, hq, he₀⟩ := hloc q
  have : Nonempty (complexPoints (openOver ℂ Y V)) := ⟨q⟩
  let E := hemb.toOpenPartialHomeomorph _
  have hl (q' : complexPoints (openOver ℂ Y V)) : E.symm (q' ≫ openOverι ℂ Y V) = q' :=
    hemb.toOpenPartialHomeomorph_left_inv
  have hsrc (y' : complexPoints Y) : y' ∈ (E.symm.trans e₀).source ↔
      ∃ q' ∈ e₀.source, q' ≫ openOverι ℂ Y V = y' := by
    constructor
    · rintro ⟨⟨q', -, rfl⟩, h⟩
      exact ⟨q', hl q' ▸ h, rfl⟩
    · rintro ⟨q', h, rfl⟩
      exact ⟨⟨q', mem_univ _, rfl⟩, Set.mem_preimage.mpr ((hl q').symm ▸ h)⟩
  refine ⟨E.symm.trans e₀, (hsrc _).2 ⟨q, hq, rfl⟩, ?_⟩
  intro y' hy'
  obtain ⟨q', -, rfl⟩ := (hsrc y').1 hy'
  refine ⟨hVW (mem_of_complexPoint_openOverι q'), ?_⟩
  calc (E.symm.trans e₀) (q' ≫ openOverι ℂ Y V) = e₀ q' := congrArg e₀ (hl q')
    _ = _ := (congrFun he₀ q').symm
    _ = _ := (etaleCoordinateValues_openOverι hVW v q').symm

/-- Near a complex point of `W`, the value of every section of the structure sheaf is an analytic
function of étale coordinates on `W`. -/
theorem exists_analyticAt_complexLocalValue {W U : Y.left.Opens}
    {v : Fin n → Γ(W.toScheme, ⊤)} (hv : Etale (AffineSpace.homOfVector (W.ι ≫ Y.hom) v))
    (a : Γ(Y.left, U)) {y : complexPoints Y}
    (hyU : ((rationalPointEquiv ℂ Y).symm y).left (IsLocalRing.closedPoint ℂ) ∈ U)
    (hyW : ((rationalPointEquiv ℂ Y).symm y).left (IsLocalRing.closedPoint ℂ) ∈ W) :
    ∃ G : (Fin n → ℂ) → ℂ, AnalyticAt ℂ G (etaleCoordinateValues W v y) ∧
      ∀ᶠ y' in 𝓝 y, complexLocalValue Y U a y' = G (etaleCoordinateValues W v y') := by
  obtain ⟨V, hV, hVUW, q, rfl⟩ := exists_isAffineOpen_lift (U := U ⊓ W) ⟨hyU, hyW⟩
  have : IsAffine V := hV
  have hVU : V ≤ U := hVUW.trans inf_le_left
  have hVW : V ≤ W := hVUW.trans inf_le_right
  obtain ⟨G, hG, hev⟩ := exists_analyticAt_regularEvaluation (etale_homOfVector_homOfLE hVW hv) q
    (V.ι.appLE U ⊤ ((Scheme.Opens.ι_preimage_self V).ge.trans (V.ι.preimage_mono hVU)) a)
  refine ⟨G, by rwa [etaleCoordinateValues_openOverι hVW], ?_⟩
  have hnhds : @nhds (RingPoint ℂ (openOver ℂ Y V) ℂ)
      (schemePointTopology ℂ (openOver ℂ Y V) ℂ) q = 𝓝 q := by
    rw [schemePointTopology_eq_affine]
  rw [← (isOpenEmbedding_openOverι (Y := Y) V).map_nhds_eq q]
  apply Filter.eventually_map.mpr
  filter_upwards [hev.filter_mono hnhds.le] with q' hq'
  exact (complexLocalValue_openOverι hVU a q').trans
    (hq'.trans (congrArg G (etaleCoordinateValues_openOverι hVW v q').symm))

end Wrapper

end Langlands.Cohomology.ArtinComparison
