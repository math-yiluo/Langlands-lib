import Langlands.AlgebraicGeometry.PointManifold.Analytic.BoundaryCharts
import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeProducts
import Langlands.AlgebraicGeometry.PointTopology.LocalFieldProperPointProofs
import Langlands.AlgebraicGeometry.PointTopology.SchemeHausdorffProofs
import Langlands.AlgebraicGeometry.PointTopology.SchemePointStratificationProof
import Langlands.Cohomology.ArtinComparison.ElementaryFibrationTopology
import Langlands.Geometry.Ehresmann.Trivialization

/-! # Local triviality on the complex points of an elementary fibration -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology Metric
open _root_.AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.PointManifold
open Langlands.Geometry.Ehresmann

namespace Langlands.Cohomology.ArtinComparison

attribute [local instance] rationalSchemeTopology

set_option backward.isDefEq.respectTransparency false

variable {S X P D : Over (Spec (CommRingCat.of ℂ))}

/-- Complementary open and closed immersions have complementary images on complex points. -/
private theorem range_complexPointMap_of_complement
    (j : X ⟶ P) [IsOpenImmersion j.left] (i : D ⟶ P) [IsClosedImmersion i.left]
    (hcompl : range j.left = (range i.left)ᶜ) :
    range (fun x : RationalPoint ℂ X => x ≫ j) =
      (range (fun d : RationalPoint ℂ D => d ≫ i))ᶜ := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩ ⟨d, hd⟩
    have h := congrArg (fun z : RationalPoint ℂ P => z.left (IsLocalRing.closedPoint ℂ)) hd
    change i.left (d.left (IsLocalRing.closedPoint ℂ)) =
      j.left (x.left (IsLocalRing.closedPoint ℂ)) at h
    have hx : j.left (x.left (IsLocalRing.closedPoint ℂ)) ∈ range j.left := mem_range_self _
    rw [hcompl] at hx
    exact hx ⟨_, h⟩
  · intro hy
    have strat := schemePointStratification ℂ ℂ P D i (rationalPointEquiv ℂ P y)
    obtain hD | hU := strat.2.2.2.2.2 (Field.toIsField ℂ)
    · obtain ⟨d, hd⟩ := hD
      exfalso
      refine hy ⟨(rationalPointEquiv ℂ D).symm d, (rationalPointEquiv ℂ P).injective ?_⟩
      rw [rationalPointEquiv_natural, Equiv.apply_symm_apply, hd]
    · have hsub : range y.left ⊆ range j.left := by
        rw [hcompl]
        exact strat.2.2.1.mp hU
      let a := IsOpenImmersion.lift j.left y.left hsub
      have ha : a ≫ j.left = y.left := IsOpenImmersion.lift_fac _ _ _
      let x : RationalPoint ℂ X := Over.homMk a (by
        rw [← Over.w j, ← Category.assoc, ha, Over.w y])
      exact ⟨x, Over.OverMorphism.ext ha⟩

/-- Local triviality over an affine smooth base of fixed relative dimension. -/
private theorem elementaryFibrationLocalTriviality_affine {m : ℕ} [IsAffine S.left]
    [SmoothOfRelativeDimension m S.hom] (f : X ⟶ S)
    (hf : HasRelativeCurveCompactification f.left) (s : RationalPoint ℂ S) :
    ∃ V : Set (RationalPoint ℂ S), IsOpen V ∧ s ∈ V ∧
      ∃ (F : Type) (_ : TopologicalSpace F), IsHomeomorphicTrivialFiberBundle F
        (V.restrictPreimage (fun x : RationalPoint ℂ X => x ≫ f)) := by
  obtain ⟨P₀, D₀, j₀, i₀, p₀, hj, hi, hfp, hcompl, hsmooth, hproper, _, _, hetale, _⟩ := hf
  let P := Over.mk (p₀ ≫ S.hom)
  let D := Over.mk ((i₀ ≫ p₀) ≫ S.hom)
  let p : P ⟶ S := Over.homMk p₀
  let i : D ⟶ P := Over.homMk i₀ (Category.assoc _ _ _).symm
  let j : X ⟶ P := Over.homMk j₀ (by
    change j₀ ≫ (p₀ ≫ S.hom) = X.hom
    rw [← Category.assoc, hfp, Over.w f])
  have hj' : IsOpenImmersion j.left := hj
  have hi' : IsClosedImmersion i.left := hi
  have hsmooth' : SmoothOfRelativeDimension 1 p.left := hsmooth
  have hproper' : IsProper p.left := hproper
  have hetale' : Etale (i ≫ p).left := hetale
  have hcomm : j ≫ p = f := Over.OverMorphism.ext hfp
  have : Smooth S.hom := SmoothOfRelativeDimension.smooth (n := m) S.hom
  have : Smooth p₀ := SmoothOfRelativeDimension.smooth (n := 1) p₀
  have hSsep : IsSeparated S.hom := IsSeparated.of_isAffineHom S.hom
  have hPsep : IsSeparated P.hom := inferInstanceAs (IsSeparated (p₀ ≫ S.hom))
  have hPqc : QuasiCompact P.hom := inferInstanceAs (QuasiCompact (p₀ ≫ S.hom))
  have hPft : LocallyOfFiniteType P.hom := inferInstanceAs (LocallyOfFiniteType (p₀ ≫ S.hom))
  let := schemePointTopology ℂ P ℂ
  let := schemePointTopology ℂ S ℂ
  have hPhaus : T2Space (RingPoint ℂ P ℂ) := t2Space_schemePointTopology ℂ ℂ P
  have hHaus : T2Space (RationalPoint ℂ P) := (rationalSchemePointHomeomorph ℂ P).symm.t2Space
  have hnd : ¬ DiscreteTopology ℂ := by
    intro h
    let := h
    exact zero_ne_one (PreconnectedSpace.trivial_of_discrete (X := ℂ).elim 0 1)
  have hpProper : IsProperMap (fun x : RationalPoint ℂ P => x ≫ p) := by
    rw [rationalPointMap_eq_comp p]
    exact (rationalSchemePointHomeomorph ℂ S).symm.isProperMap.comp
      ((schemePointLocalProperness_proof ℂ hnd P S p).comp
        (rationalSchemePointHomeomorph ℂ P).isProperMap)
  -- The open part is the complement of the boundary on points.
  let J : RationalPoint ℂ X → RationalPoint ℂ P := fun x => x ≫ j
  let Z : Set (RationalPoint ℂ P) := range (fun d : RationalPoint ℂ D => d ≫ i)
  have hJ : IsOpenEmbedding J := isOpenEmbedding_rationalSchemePointMap ℂ j
  have hRange : range J = Zᶜ := range_complexPointMap_of_complement j i hcompl
  have hZ : IsClosed Z := isOpen_compl_iff.mp (hRange ▸ hJ.isOpen_range)
  -- Use an affine chart of the base around the chosen point.
  let U : S.left.Opens := ⊤
  have hU : IsAffine U := isAffineOpen_top S.left
  obtain ⟨s', hs'⟩ := exists_rationalPoint_lift U s (by trivial)
  have hdim : SmoothOfRelativeDimension m (openOver ℂ S U).hom :=
    smoothOfRelativeDimension_openOver (inferInstance : SmoothOfRelativeDimension m S.hom) U
  let atlas := Analytic.smoothAffineRegularAtlas ℂ (openOver ℂ S U) m hdim
  let c : PointChart S m :=
    { U := U
      chart := atlas.chartAt (rationalPointEquiv ℂ _ s')
      base := s' }
  have hs : s ∈ c.source := by
    refine ⟨by trivial, ?_⟩
    have hl : c.lift s = s' := by rw [← hs']; exact c.lift_comp s'
    rw [hl]
    exact atlas.mem_source _
  let e₀ := c.toCoord s
  let π : RationalPoint ℂ P → (Fin m → ℂ) := fun x => c.toCoord (x ≫ p)
  let Ω : Set (RationalPoint ℂ P) := (fun x => x ≫ p) ⁻¹' c.source
  obtain ⟨A, hA, hΩ, hAΩ⟩ := exists_fibredAtlas_of_etale_boundary (r := 1) p i c hZ
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp
    (c.chart.homeomorph.open_target.mem_nhds (c.toCoord_mem_target hs))
  have hK : IsCompact (Ω ∩ π ⁻¹' closedBall e₀ r) := by
    have hB : IsCompact (c.ofCoord '' closedBall e₀ r) :=
      (isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_ofCoord.mono hball)
    have hsets : Ω ∩ π ⁻¹' closedBall e₀ r =
        (fun x : RationalPoint ℂ P => x ≫ p) ⁻¹' (c.ofCoord '' closedBall e₀ r) := by
      ext x
      constructor
      · intro hx
        exact ⟨π x, hx.2, c.ofCoord_toCoord hx.1⟩
      · rintro ⟨z, hz, hz_eq⟩
        change c.ofCoord z = x ≫ p at hz_eq
        have hzt := hball hz
        have h₁ : x ≫ p ∈ c.source := hz_eq ▸ c.ofCoord_mem_source hzt
        have h₂ : c.toCoord (x ≫ p) ∈ closedBall e₀ r := by
          rw [← hz_eq, c.toCoord_ofCoord hzt]
          exact hz
        exact ⟨h₁, h₂⟩
    rw [hsets]
    exact hpProper.isCompact_preimage hB
  -- Trivialize the complement over a ball contained in the coordinate target.
  obtain ⟨ε, hε, hεr, Φ, hΦ⟩ := hA.exists_trivialization_compl hZ hΩ hAΩ hr hK
  let B := ball e₀ ε
  have hB : B ⊆ c.chart.homeomorph.target :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall hεr).trans hball)
  let V := c.source ∩ c.toCoord ⁻¹' B
  let W := Ω ∩ π ⁻¹' B ∩ Zᶜ
  let F := ↥(Ω ∩ π ⁻¹' {e₀} ∩ Zᶜ)
  let e := c.toOpenPartialHomeomorph.symm.restrOpen B isOpen_ball
  have hsource : e.source = B := inter_eq_right.mpr hB
  let eB : ↥B ≃ₜ V :=
    (Homeomorph.setCongr hsource.symm).trans e.toHomeomorphSourceTarget
  have hopen : IsOpen V := c.continuousOn_toCoord.isOpen_inter_preimage c.isOpen_source isOpen_ball
  have hsV : s ∈ V := ⟨hs, mem_ball_self hε⟩
  have hW : W ⊆ range J := by rw [hRange]; exact inter_subset_right
  have hpreimage : (fun x : RationalPoint ℂ X => x ≫ f) ⁻¹' V = J ⁻¹' W := by
    ext x
    change x ≫ f ∈ V ↔ (x ≫ j) ≫ p ∈ V ∧ x ≫ j ∈ Zᶜ
    rw [Category.assoc, hcomm]
    exact ⟨fun hx => ⟨hx, hRange ▸ mem_range_self (f := J) x⟩, And.left⟩
  let eJ : ↥((fun x : RationalPoint ℂ X => x ≫ f) ⁻¹' V) ≃ₜ W :=
    (Homeomorph.setCongr hpreimage).trans (hJ.isEmbedding.homeomorphOfSubsetRange hW)
  refine ⟨V, hopen, hsV, F, inferInstance,
    eJ.trans (Φ.trans (eB.prodCongr (Homeomorph.refl F))), ?_⟩
  intro x
  apply Subtype.ext
  change c.ofCoord ((Φ (eJ x)).1 : Fin m → ℂ) = (x : RationalPoint ℂ X) ≫ f
  rw [hΦ]
  change c.ofCoord (c.toCoord (((x : RationalPoint ℂ X) ≫ j) ≫ p)) = _
  rw [Category.assoc, hcomm]
  exact c.ofCoord_toCoord x.2.1

/-- A trivialization of a restricted map transports across embeddings that identify the
restricted total space with the inverse image of the embedded base. -/
private theorem trivialization_image
    {A A' B B' F : Type} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace B]
    [TopologicalSpace B'] [TopologicalSpace F]
    {i : A' → A} {k : B' → B} {f' : A' → B'} {f : A → B}
    (hi : IsEmbedding i) (hk : IsEmbedding k)
    (hcomm : ∀ a, f (i a) = k (f' a))
    (hcover : ∀ a b, f a = k b → a ∈ range i)
    {V : Set B'} (hV : IsHomeomorphicTrivialFiberBundle F (V.restrictPreimage f')) :
    IsHomeomorphicTrivialFiberBundle F ((k '' V).restrictPreimage f) := by
  have himage : i '' (f' ⁻¹' V) = f ⁻¹' (k '' V) := by
    ext a
    constructor
    · rintro ⟨a', ha', rfl⟩
      exact ⟨f' a', ha', (hcomm a').symm⟩
    · rintro ⟨b, hb, hab⟩
      obtain ⟨a', rfl⟩ := hcover a b hab.symm
      refine ⟨a', ?_, rfl⟩
      have heq : f' a' = b := hk.injective ((hcomm a').symm.trans hab.symm)
      change f' a' ∈ V
      rwa [heq]
  let eA := (hi.homeomorphImage (f' ⁻¹' V)).trans (Homeomorph.setCongr himage)
  let eB := hk.homeomorphImage V
  obtain ⟨e, he⟩ := hV
  refine ⟨eA.symm.trans (e.trans (eB.prodCongr (Homeomorph.refl F))), ?_⟩
  intro a
  apply Subtype.ext
  change k ((e (eA.symm a)).1 : B') = f (a : A)
  rw [he]
  change k (f' (eA.symm a : A')) = _
  rw [← hcomm]
  exact congrArg f (congrArg Subtype.val (eA.apply_symm_apply a))

/-- **SGA 4, Exposé XI, Variante 4.6.** An elementary fibration over a smooth complex base
is locally trivial on complex points. -/
theorem elementaryFibrationLocalTriviality : ElementaryFibrationLocalTrivialityStatement := by
  intro S X _ _ _ f hf s
  obtain ⟨m, U, hU, hsU, hdim⟩ :=
    Langlands.AlgebraicGeometry.PointManifold.exists_affineOpen_smoothOfRelativeDimension S.hom
      (s.left (IsLocalRing.closedPoint ℂ))
  let T := openOver ℂ S U
  let k := openOverι ℂ S U
  have : IsAffine T.left := hU
  have : SmoothOfRelativeDimension m T.hom := hdim
  have : IsOpenImmersion k.left := inferInstanceAs (IsOpenImmersion U.ι)
  let c := relativeSchemePullback ℂ f k
  have : IsOpenImmersion c.fst.left :=
    inferInstanceAs (IsOpenImmersion (pullback.fst f.left k.left))
  have hf' : HasRelativeCurveCompactification c.snd.left := hf.baseChange k.left
  let := schemePointTopology ℂ S ℂ
  let := schemePointTopology ℂ X ℂ
  let := schemePointTopology ℂ T ℂ
  let := schemePointTopology ℂ c.pt ℂ
  let eT := rationalSchemePointHomeomorph ℂ T
  let eC := rationalSchemePointHomeomorph ℂ c.pt
  let jB : RationalPoint ℂ T → complexPoints S := fun u => eT u ≫ k
  let jA : RationalPoint ℂ c.pt → complexPoints X := fun a => eC a ≫ c.fst
  have hB : IsOpenEmbedding jB := (isOpenEmbedding_schemePointMap ℂ ℂ k).comp eT.isOpenEmbedding
  have hA : IsOpenEmbedding jA :=
    (isOpenEmbedding_schemePointMap ℂ ℂ c.fst).comp eC.isOpenEmbedding
  have hrange := (range_subset_open_iff_closedPoint ℂ S ℂ U s).mpr hsU
  let t := eT.symm (openPointLift ℂ S ℂ U s hrange)
  have ht : jB t = s := by
    change eT (eT.symm _) ≫ k = s
    rw [eT.apply_symm_apply]
    exact openPointMap_lift ℂ S ℂ U s hrange
  let g : complexPoints X → complexPoints S := (schemePointTopCatFunctor ℂ ℂ).map f
  have hcomm (a : RationalPoint ℂ c.pt) : g (jA a) = jB (a ≫ c.snd) := by
    change (eC a ≫ c.fst) ≫ f = eT (a ≫ c.snd) ≫ k
    rw [Category.assoc, c.condition, ← Category.assoc]
    exact congrArg (fun u : complexPoints T => u ≫ k)
      (rationalPointEquiv_natural ℂ c.snd a).symm
  have hcover (x : complexPoints X) (u : RationalPoint ℂ T) (h : g x = jB u) : x ∈ range jA := by
    let hc := relativeSchemePullbackIsLimit ℂ f k
    let a : complexPoints c.pt := PullbackCone.IsLimit.lift hc x (eT u) h
    refine ⟨eC.symm a, ?_⟩
    change eC (eC.symm a) ≫ c.fst = x
    rw [eC.apply_symm_apply]
    exact PullbackCone.IsLimit.lift_fst hc x (eT u) h
  obtain ⟨V, hVo, htV, F, hF, htriv⟩ :=
    elementaryFibrationLocalTriviality_affine (m := m) c.snd hf' t
  refine ⟨jB '' V, hB.isOpenMap V hVo, ⟨t, htV, ht⟩, F, hF, ?_⟩
  exact trivialization_image hA.isEmbedding hB.isEmbedding hcomm hcover htriv

end Langlands.Cohomology.ArtinComparison
