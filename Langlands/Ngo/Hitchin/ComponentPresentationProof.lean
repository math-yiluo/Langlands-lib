import Langlands.Ngo.Hitchin.ComponentPresentation

/-! # The normalized split cameral cover is induced from its marked component: proof -/

noncomputable section
universe u v w e
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry
open CommRingCat (ofHom)

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Presentation
variable {Y Z : Scheme.{u}} (p : Z ⟶ Y) {R : Type u} [CommRing R]
  (b₀ : Spec (CommRingCat.of R) ⟶ Y)

/-- If open immersions `e i` with pairwise disjoint images cover `Z`, and each `g i` presents
`Spec B'` as the pullback of `e i ≫ p` along `b₀`, then the lifts of the maps `f i = g i ≫ e i`
present the pullback of `p` along `b₀` as the coproduct of copies of `Spec B'`. -/
theorem isIso_sigmaDesc_coverLift_of_openCover {I : Type u} {U : I → Scheme.{u}}
    (e : ∀ i, U i ⟶ Z) [∀ i, IsOpenImmersion (e i)] (hcov : ⨆ i, (e i).opensRange = ⊤)
    (hdisj : Pairwise (Function.onFun Disjoint fun i => (e i).opensRange))
    {B' : Type u} [CommRing B'] [Algebra R B'] (f : I → (Spec (CommRingCat.of B') ⟶ Z))
    (hf : ∀ i, f i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R B')) ≫ b₀)
    (g : ∀ i, Spec (CommRingCat.of B') ⟶ U i) (hg : ∀ i, g i ≫ e i = f i)
    (hp : ∀ i, IsPullback (g i) (Spec.map (CommRingCat.ofHom (algebraMap R B'))) (e i ≫ p) b₀) :
    IsIso (Sigma.desc fun i => coverLift p b₀ (f i) (hf i)) := by
  have hsq (i : I) :
      IsPullback (g i) (coverLift p b₀ (f i) (hf i)) (e i) (pullback.fst p b₀) :=
    IsPullback.of_bot (by rw [coverLift_snd]; exact hp i) (by rw [hg, coverLift_fst])
      (IsPullback.of_hasPullback p b₀)
  have hopen (i : I) : IsOpenImmersion (coverLift p b₀ (f i) (hf i)) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (hsq i) inferInstance
  have hrange (i : I) : (coverLift p b₀ (f i) (hf i)).opensRange =
      pullback.fst p b₀ ⁻¹ᵁ (e i).opensRange := by
    apply TopologicalSpace.Opens.ext
    change Set.range (coverLift p b₀ (f i) (hf i)) = pullback.fst p b₀ ⁻¹' Set.range (e i)
    rw [← Scheme.Pullback.range_fst, ← (hsq i).flip.isoPullback_hom_fst]
    exact ((hsq i).flip.isoPullback.hom.surjective).range_comp _
  refine (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc
    (Cofan.mk _ fun i => coverLift p b₀ (f i) (hf i))).mp ?_
  apply nonempty_isColimit_cofanMk_of
  · simp only [hrange]
    rw [← Scheme.Hom.preimage_iSup, hcov, Scheme.Hom.preimage_top]
  · intro i j hij
    simp only [Function.onFun, hrange]
    rw [disjoint_iff, ← Scheme.Hom.preimage_inf, disjoint_iff.mp (hdisj hij),
      Scheme.Hom.preimage_bot]

end Presentation

namespace SplitComponent
open ComponentDeck

attribute [local instance] noeth

variable {B : Scheme.{u}} {X : Over B} {T C P : Over X.left} {H : GroupScheme X.left}
  {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
  {π : T ⟶ C} {F : DeckSections P H φ} {α : SchemeAction H T} {hπ : α.IsInvariant π}
  {k : Type u} [Field k] {s : Spec (.of k) ⟶ B} {a : Parameter X C (Over.mk s)}
  {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
  {L : Subgroup (SemidirectProduct W D φ) × Subgroup (SemidirectProduct W D φ)}
  (A : SplitComponent X π F α hπ a t r L)

/-- The group action on the normalization permutes its connected components. -/
theorem mk_translate (g : SemidirectProduct W D φ) {x y : A.Z}
    (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    ConnectedComponents.mk ((underlyingAction A.τ g).asIso.hom x) =
      ConnectedComponents.mk ((underlyingAction A.τ g).asIso.hom y) :=
  ConnectedComponents.coe_eq_coe'.mpr
    (aut_hom_mem_connectedComponent _ (ConnectedComponents.coe_eq_coe'.mp h))

/-- The marked point of the normalization lies over the regular open of the curve. -/
theorem point_mem_regularOpen {rs : C.left.Opens} (ht : Set.range (t ≫ π.left) ⊆ rs) :
    (A.ν ≫ (splitCameralCover X P π a).hom) A.point ∈ regularOpen X rs a := by
  have he : t ≫ π.left = A.z ≫ (A.ν ≫ (splitCameralCover X P π a).hom) ≫ a.left :=
    (congrArg (· ≫ π.left) A.marked.2.1).symm.trans
      (by simp only [Category.assoc, (cameral_isPullback X π a).w]; rfl)
  exact ht ⟨IsLocalRing.closedPoint k, by rw [he]; rfl⟩

/-- Two maps to the normalization which agree after the normalization map and lie over the
regular open are equal. -/
theorem eq_of_comp_ν [Smooth X.hom] [Etale P.hom]
    [IsNoetherian (splitCameralCover X P π a).left] {rs : C.left.Opens}
    [Etale (π.left ∣_ rs)] {S : Scheme.{u}} {b c : S ⟶ A.Z}
    (he : b ≫ A.ν = c ≫ A.ν)
    (hu : Set.range (b ≫ A.ν ≫ (splitCameralCover X P π a).hom) ⊆
      (regularOpen X rs a : Set _)) : b = c := by
  let V := (splitCameralCover X P π a).hom ⁻¹ᵁ regularOpen X rs a
  have : IsIso (A.ν ∣_ V) := split_normalization_regular rs A.normal
  have hs : Set.range (b ≫ A.ν) ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact hu ⟨y, rfl⟩
  let f := IsOpenImmersion.lift V.ι (b ≫ A.ν) hs
  have hf : f ≫ V.ι = b ≫ A.ν := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨l, hl, hb⟩ := (isPullback_morphismRestrict A.ν V).exists_lift f b hf
  obtain ⟨j, hj, hc⟩ := (isPullback_morphismRestrict A.ν V).exists_lift f c (hf.trans he)
  have e := (cancel_mono (A.ν ∣_ V)).mp (hl.trans hj.symm)
  rw [← hb, ← hc, e]

/-- With `π` flat, every connected component of the normalization contains a point over the
regular open of the curve. -/
theorem exists_regular_mem_component [PerfectField k] [SmoothOfRelativeDimension 1 X.hom]
    [IsProper X.hom] [GeometricallyConnected X.hom] [IsFinite π.left] [Flat π.left]
    [IsFinite P.hom] [Etale P.hom] {rs : C.left.Opens} [Etale (π.left ∣_ rs)]
    [IsNoetherian (splitCameralCover X P π a).left]
    (ht : Set.range (t ≫ π.left) ⊆ rs) (x : A.Z) :
    ∃ z : A.Z, ConnectedComponents.mk z = ConnectedComponents.mk x ∧
      (A.ν ≫ (splitCameralCover X P π a).hom) z ∈ regularOpen X rs a := by
  have hc := A.curve ht
  have : IsIntegral (part A.point) := hc.integral
  have : Surjective A.projection.left := hc.onto
  have : IrreducibleSpace (family X (Over.mk s)).left := by
    have h := (IrreducibleSpace.isIrreducible_univ (part A.point)).image
      A.projection.left A.projection.left.continuous.continuousOn
    rw [Set.image_univ, Set.range_eq_univ.mpr A.projection.left.surjective] at h
    exact (irreducibleSpace_def _).mpr h
  have : SmoothOfRelativeDimension 1 (Hitchin.projection X (Over.mk s)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback s X.hom).flip inferInstance
  have : Smooth (Hitchin.projection X (Over.mk s)) := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian (Over.mk s).left :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of k)))
  have : IsLocallyNoetherian (family X (Over.mk s)).left :=
    LocallyOfFiniteType.isLocallyNoetherian (Hitchin.projection X (Over.mk s))
  have : LocallyOfFinitePresentation (splitCameralCover X P π a).hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : UniversallyOpen (splitCameralCover X P π a).hom :=
    UniversallyOpen.of_flat (splitCameralCover X P π a).hom
  obtain ⟨U', -, hpre, hiso⟩ := A.normal.2.2
  obtain ⟨z₁, hz₁c, hz₁U⟩ := hpre.inter_open_nonempty
    (componentOpen A.Z (.mk x) : Set A.Z) (componentOpen A.Z _).isOpen ⟨x, rfl⟩
  have : IsOpenImmersion ((A.ν ⁻¹ᵁ U').ι ≫ A.ν) := by
    have : IsOpenImmersion ((A.ν ∣_ U') ≫ U'.ι) := inferInstance
    rwa [morphismRestrict_ι] at this
  let O : Set (A.ν ⁻¹ᵁ U').toScheme := (A.ν ⁻¹ᵁ U').ι ⁻¹' (componentOpen A.Z (.mk x))
  have hO : IsOpen O := (componentOpen A.Z _).isOpen.preimage (A.ν ⁻¹ᵁ U').ι.continuous
  have hopen : IsOpen ((splitCameralCover X P π a).hom '' (((A.ν ⁻¹ᵁ U').ι ≫ A.ν) '' O)) :=
    (splitCameralCover X P π a).hom.isOpenMap _
      (((A.ν ⁻¹ᵁ U').ι ≫ A.ν).isOpenEmbedding.isOpenMap _ hO)
  obtain ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, hy⟩ := nonempty_preirreducible_inter hopen
    (regularOpen X rs a).isOpen ⟨_, _, ⟨⟨z₁, hz₁U⟩, hz₁c, rfl⟩, rfl⟩
    ⟨_, A.point_mem_regularOpen ht⟩
  exact ⟨(A.ν ⁻¹ᵁ U').ι v, hv, hy⟩

/-- Every connected component of the normalization is a translate of the marked component. -/
theorem exists_translate_component [PerfectField k] [SmoothOfRelativeDimension 1 X.hom]
    [IsProper X.hom] [GeometricallyConnected X.hom] [IsFinite π.left] [Flat π.left]
    [IsFinite P.hom] [Etale P.hom] {rs : C.left.Opens} [Etale (π.left ∣_ rs)]
    [IsNoetherian (splitCameralCover X P π a).left]
    (hα : SimplyTransitiveOver X rs π α) (hF : F.IsSplitting)
    (ht : Set.range (t ≫ π.left) ⊆ rs) (x : A.Z) :
    ∃ g, ConnectedComponents.mk ((underlyingAction A.τ g).asIso.hom A.point) =
      ConnectedComponents.mk x := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have hproj : A.projection.left =
      inclusion A.point ≫ A.ν ≫ (splitCameralCover X P π a).hom :=
    Category.assoc _ _ _
  obtain ⟨z, hzx, hzV⟩ := A.exists_regular_mem_component ht x
  have : Surjective A.projection.left := (A.curve ht).onto
  obtain ⟨z₀, hz₀⟩ := A.projection.left.surjective
    ((A.ν ≫ (splitCameralCover X P π a).hom) z)
  obtain ⟨w, hw₁, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := A.ν ≫ (splitCameralCover X P π a).hom) (g := A.projection.left) z z₀ hz₀.symm
  let Q := pullback (A.ν ≫ (splitCameralCover X P π a).hom) A.projection.left
  let Ω := AlgebraicClosure (Q.residueField w)
  let γ : Spec (.of Ω) ⟶ Q :=
    Spec.map (CommRingCat.ofHom (algebraMap (Q.residueField w) Ω)) ≫ Q.fromSpecResidueField w
  let c := γ ≫ pullback.fst (A.ν ≫ (splitCameralCover X P π a).hom) A.projection.left
  let b := γ ≫ pullback.snd (A.ν ≫ (splitCameralCover X P π a).hom) A.projection.left
  have hc₀ (y : Spec (.of Ω)) : c y = z :=
    (congrArg (pullback.fst (A.ν ≫ (splitCameralCover X P π a).hom) A.projection.left)
      (Scheme.fromSpecResidueField_apply w _)).trans hw₁
  have he : (b ≫ A.toSplit) ≫ (splitCameralCover X P π a).hom =
      (c ≫ A.ν) ≫ (splitCameralCover X P π a).hom := by
    have hq := pullback.condition (f := A.ν ≫ (splitCameralCover X P π a).hom)
      (g := A.projection.left)
    simp only [b, c, toSplit, Category.assoc]
    rw [← hproj]
    exact congrArg (γ ≫ ·) hq.symm
  have hu : Set.range ((b ≫ A.toSplit) ≫ (splitCameralCover X P π a).hom) ⊆
      (regularOpen X rs a : Set _) := by
    rintro _ ⟨y, rfl⟩
    rw [he]
    change (A.ν ≫ (splitCameralCover X P π a).hom) (c y) ∈ regularOpen X rs a
    rw [hc₀]
    exact hzV
  obtain ⟨g, hg, -⟩ := MarkedSplitCameralProof.split_torsor X rs a π F α hπ hα hF Ω
    (b ≫ A.toSplit) (c ≫ A.ν) he hu
  have hbc : c = (b ≫ inclusion A.point) ≫ (A.τ g).asIso.hom.left := by
    apply A.eq_of_comp_ν (rs := rs)
    · simpa only [toSplit, Category.assoc, A.comm] using hg
    · rintro _ ⟨y, rfl⟩
      change (A.ν ≫ (splitCameralCover X P π a).hom) (c y) ∈ regularOpen X rs a
      rw [hc₀]
      exact hzV
  refine ⟨g, ?_⟩
  let y₀ : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  have h1 : ConnectedComponents.mk ((b ≫ inclusion A.point) y₀) =
      ConnectedComponents.mk A.point := (b y₀).property
  calc ConnectedComponents.mk ((underlyingAction A.τ g).asIso.hom A.point)
      = ConnectedComponents.mk
          ((underlyingAction A.τ g).asIso.hom ((b ≫ inclusion A.point) y₀)) :=
        A.mk_translate g h1.symm
    _ = ConnectedComponents.mk (c y₀) := by rw [hbc]; rfl
    _ = ConnectedComponents.mk x := by rw [hc₀]; exact hzx

/-- Over every power series point of the curve family, the pulled back normalization of the
split cameral cover is induced from the pulled back marked component along its stabilizer. -/
theorem componentPresentation : ComponentPresentationStatement.{u, w, e} := by
  intro B X T C P H D _ Λ M N _ _ R δ π F α hπ k _ s a t r L A _ _ _ _ _ _ _ _ rs _ _
    hα hF ht _ _ b₀
  have hex (c : _root_.ConnectedComponents A.Z) :
      ∃ g, ConnectedComponents.mk ((underlyingAction A.τ g).asIso.hom A.point) = c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact A.exists_translate_component hα hF ht x
  choose σ hσ using hex
  have : IsFinite A.ν := A.normal.1
  have : CompactSpace A.Z := QuasiCompact.compactSpace_of_compactSpace A.ν
  have : DiscreteTopology (_root_.ConnectedComponents A.Z) :=
    discreteTopology_iff_isOpen_singleton.mpr fun c => by
      rw [← ConnectedComponents.isQuotientMap_coe.isOpen_preimage]
      exact (componentOpen A.Z c).isOpen
  have hfin : Finite (_root_.ConnectedComponents A.Z) := finite_of_compact_of_discrete
  have hw (g : SemidirectProduct R.weylGroup D (weylAction δ)) :
      (A.τ g).asIso.hom.left ≫ A.ν ≫ (splitCameralCover X P π a).hom =
        A.ν ≫ (splitCameralCover X P π a).hom :=
    Over.w (A.τ g).asIso.hom
  refine ⟨_root_.ConnectedComponents A.Z, hfin, σ, fun g => ?_, ?_⟩
  · obtain ⟨c, hc⟩ : ∃ c, c =
        ConnectedComponents.mk ((underlyingAction A.τ g).asIso.hom A.point) := ⟨_, rfl⟩
    refine ⟨c, ⟨(σ c)⁻¹ * g, ?_⟩, (mul_inv_cancel_left _ _).symm⟩
    rw [A.stabilizer]
    change (underlyingAction A.τ ((σ c)⁻¹ * g)).asIso.hom A.point ∈ connectedComponent A.point
    rw [← ConnectedComponents.coe_eq_coe', aut_mul_hom_apply]
    have h := A.mk_translate (σ c)⁻¹ ((hσ c).trans hc)
    rw [aut_inv_hom_apply] at h
    exact h.symm
  · have hrange (c : _root_.ConnectedComponents A.Z) :
        (inclusion A.point ≫ (A.τ (σ c)).asIso.hom.left).opensRange = componentOpen A.Z c := by
      apply TopologicalSpace.Opens.ext
      ext y
      change y ∈ Set.range (inclusion A.point ≫ (A.τ (σ c)).asIso.hom.left) ↔
        ConnectedComponents.mk y = c
      constructor
      · rintro ⟨v, rfl⟩
        exact (A.mk_translate (σ c) (x := v.1) (y := A.point) v.property).trans (hσ c)
      · intro hy
        have h := A.mk_translate (σ c)⁻¹ (hy.trans (hσ c).symm)
        rw [aut_inv_hom_apply] at h
        refine ⟨⟨(underlyingAction A.τ (σ c)⁻¹).asIso.hom y, h⟩, ?_⟩
        change (underlyingAction A.τ (σ c)).asIso.hom
          ((underlyingAction A.τ (σ c)⁻¹).asIso.hom y) = y
        rw [← aut_mul_hom_apply, mul_inv_cancel, aut_one_hom_apply]
    have heq (c : _root_.ConnectedComponents A.Z) :
        (inclusion A.point ≫ (A.τ (σ c)).asIso.hom.left) ≫
          A.ν ≫ (splitCameralCover X P π a).hom = A.projection.left := by
      change _ = (inclusion A.point ≫ A.ν) ≫ (splitCameralCover X P π a).hom
      simp only [Category.assoc, hw]
    exact isIso_sigmaDesc_coverLift_of_openCover (A.ν ≫ (splitCameralCover X P π a).hom) b₀
      (fun c => inclusion A.point ≫ (A.τ (σ c)).asIso.hom.left)
      (by simp only [hrange]; exact componentOpen_iSup A.Z)
      (fun c d h => by simp only [Function.onFun, hrange]; exact componentOpen_disjoint A.Z h)
      (fun c => discComponentMap A b₀ ≫ (A.τ (σ c)).asIso.hom.left)
      (fun c => translate_comp _ b₀ A.τ _ (discComponentMap_comp A b₀) (σ c))
      (fun _ => coverMap A.projection.left b₀) (fun _ => (Category.assoc _ _ _).symm)
      (fun c => by beta_reduce; rw [heq c]; exact isPullback_cover A.projection.left b₀)

end SplitComponent

end Langlands.Ngo.Hitchin
