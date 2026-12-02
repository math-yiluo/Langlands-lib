import Langlands.AlgebraicGeometry.Picard.AmpleInverseFirstCohomologyVanishingStatement
import Langlands.AlgebraicGeometry.Picard.SectionZeroIdealDual
import Langlands.AlgebraicGeometry.Picard.CartierComplementTranslationAmple
import Langlands.AlgebraicGeometry.Picard.RelativeDivisorFibreSequence
import Langlands.AlgebraicGeometry.Picard.IntegralAmpleSectionCokernelProof
import Langlands.AlgebraicGeometry.Picard.DeterminantDualFrames
import Langlands.AlgebraicGeometry.Picard.InverseLineBundleEulerPolynomial
import Langlands.AlgebraicGeometry.Picard.PowerSectionDegreeGrowth
import Langlands.AlgebraicGeometry.Picard.AmpleTrivialQuasiAffineProof
import Langlands.AlgebraicGeometry.ProperConnectedAffineConstancy
import Langlands.AlgebraicGeometry.FieldSmoothClosedPointStalkDimensionProof
import Langlands.Cohomology.RightDerivedSequence
import Langlands.AlgebraicGeometry.Picard.ProperAmpleTrivialFiniteProof
import Langlands.AlgebraicGeometry.Picard.PositiveTensorPowerAmpleProof
import Langlands.AlgebraicGeometry.Picard.TensorRankOneProof
import Langlands.AlgebraicGeometry.Picard.LineBundleSectionVanishingProof
import Langlands.AlgebraicGeometry.Picard.AmpleFiniteAffineOpen
import Langlands.AlgebraicGeometry.Picard.AmpleDivisorGeometricallyConnectedStatement
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import WeilConjectures.AlgebraicGeometry.Regular

/-! # Connectedness of the zero locus of a section of an ample line bundle

This module derives `AmpleDivisorGeometricallyConnectedStatement` from
`AmpleInverseFirstCohomologyVanishingStatement` (vanishing of `H¹(X, L⁻ᵐ)` for `m ≫ 0`),
following the proof of Stacks Project Lemma 33.48.3 (tag 0FD9). Over an algebraically closed
field, replace the section by a power `σ` of degree `m` with `H¹(X, L⁻ᵐ) = 0`. If `σ`
generates nowhere, its vanishing locus is all of the connected scheme `X`. Otherwise `σ` is a
regular section, as `X` is integral, so the ideal sheaf of its zero scheme `Z` is isomorphic
to `L⁻ᵐ`; its `H¹` vanishes, `Γ(X, 𝒪_X) ⟶ Γ(Z, 𝒪_Z)` is surjective from a field, and `Z`
has no nontrivial clopen subsets. The vanishing locus is nonempty: a section generating
everywhere would trivialize a positive power of `L`, which is ample, and force the proper
structure map to be finite, which `dim X ≥ 2` excludes. Geometric connectedness then follows by
base change to an algebraic closure. -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Picard.AmpleDivisorZeroLocus

open Langlands.SchemeModule Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.Modules.DerivedSections
open StructureKernelModule SectionZeroIdeal

/-- A scheme `Z` with a morphism `i : Z ⟶ X` whose map on global sections is surjective from a
field is preconnected: an idempotent of `Γ(Z, ⊤)` splitting `Z` would be the image of an
element of a field, hence `0` or a unit. -/
theorem preconnectedSpace_of_surjective_appTop {X Z : Scheme.{u}} (i : Z ⟶ X)
    (hX : IsField Γ(X, ⊤)) (hi : Function.Surjective i.appTop) : PreconnectedSpace Z := by
  rw [preconnectedSpace_iff_clopen]
  intro s hs
  by_contra hne
  push Not at hne
  obtain ⟨hs0, hs1⟩ := hne
  let U : Z.Opens := ⟨s, hs.isOpen⟩
  let V : Z.Opens := ⟨sᶜ, hs.compl.isOpen⟩
  have hUV : U ⊓ V = ⊥ := by
    ext x
    simp [U, V]
  have hcov : (⊤ : Z.Opens) ≤ ⨆ b : Bool, (if b then U else V) := by
    intro x _
    rw [Opens.mem_iSup]
    by_cases hx : x ∈ s
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩
  have hsub : ∀ (W : Z.Opens), W = ⊥ → ∀ a b : Γ(Z, W), a = b := by
    rintro W rfl a b
    exact Subsingleton.elim a b
  let sf : ∀ b : Bool, Γ(Z, if b then U else V) := fun b =>
    match b with
    | true => (1 : Γ(Z, U))
    | false => (0 : Γ(Z, V))
  obtain ⟨e, he, -⟩ := Z.sheaf.existsUnique_gluing' (fun b : Bool => if b then U else V) ⊤
    (fun b => homOfLE le_top) hcov sf (by
      intro a b
      cases a <;> cases b
      · rfl
      · exact hsub _ (by rw [inf_comm]; exact hUV) _ _
      · exact hsub _ hUV _ _
      · rfl)
  have hU : Nonempty U := by
    obtain ⟨x, hx⟩ := hs0
    exact ⟨⟨x, hx⟩⟩
  have hV : Nonempty V := by
    obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem s).mp hs1
    exact ⟨⟨x, hx⟩⟩
  obtain ⟨c, rfl⟩ := hi e
  have heU : Z.presheaf.map (homOfLE le_top : U ⟶ ⊤).op (i.appTop c) = 1 := he true
  have heV : Z.presheaf.map (homOfLE le_top : V ⟶ ⊤).op (i.appTop c) = 0 := he false
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero] at heU
    exact zero_ne_one heU
  · let := hX.toField
    have hu : IsUnit c := isUnit_iff_ne_zero.mpr hc
    have hu' := (hu.map i.appTop.hom).map (Z.presheaf.map (homOfLE le_top : V ⟶ ⊤).op).hom
    rw [heV] at hu'
    exact not_isUnit_zero hu'

/-- For a closed immersion `i : Z ⟶ X` over an affine base `Spec R`, vanishing of `H¹` of the
ideal sheaf of `Z` makes `Γ(X, 𝒪_X) ⟶ Γ(Z, 𝒪_Z)` surjective (long exact sequence of
`0 ⟶ 𝓘_Z ⟶ 𝒪_X ⟶ i_* 𝒪_Z ⟶ 0`). -/
theorem surjective_appTop_of_isZero {R : CommRingCat.{u}} {X Z : Scheme.{u}} (f : X ⟶ Spec R)
    (i : Z ⟶ X) [IsClosedImmersion i]
    (h : IsZero ((relativeCohomology f 1).obj (kernelModule i))) :
    Function.Surjective i.appTop := by
  let := HasDerivedCategory.standard X.Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  let S := RelativeDivisorFibreSequence.divisorSequence i
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelModuleIsKernel i)
      mono_f := mono_of_isLimit_fork (kernelModuleIsKernel i)
      epi_g := RelativeEffectiveDivisorBaseChangeProof.epi_unitToPushforwardUnit i }
  let G := relativeGlobalSections f
  have h0 : Epi ((G.rightDerived 0).map S.g) :=
    Langlands.Cohomology.DerivedPlus.epi_rightDerived_zero_map_of_isZero G hS h
  have e : G.map S.g = G.rightDerivedZeroIsoSelf.inv.app _ ≫
      (G.rightDerived 0).map S.g ≫ G.rightDerivedZeroIsoSelf.hom.app _ := by
    rw [G.rightDerivedZeroIsoSelf.hom.naturality, Iso.inv_hom_id_app_assoc]
  have h1 : Epi (G.map S.g) := by
    rw [e]
    infer_instance
  have h2 : Function.Surjective (G.map S.g) := (ModuleCat.epi_iff_surjective (G.map S.g)).1 h1
  have key : ∀ O : X.Opens, O = ⊤ → Function.Surjective (i.app O) →
      Function.Surjective i.appTop := by
    rintro O rfl hO
    exact hO
  exact key (f ⁻¹ᵁ ⊤) (Scheme.Hom.preimage_top f) h2

/-- On an integral scheme, a global section of a line bundle that trivializes it somewhere is
a regular section. -/
theorem isRegularSection_of_nonempty {X : Scheme.{u}} [IsIntegral X] (L : LineBundle X)
    (σ : Γ(L.obj, ⊤)) (hs : (trivializationOpen L.obj σ : Set X).Nonempty) :
    IsRegularSection L σ := by
  have := mono_sectionHom_of_nonempty_trivializationOpen L.obj σ hs
  intro W c hc
  apply Langlands.AlgebraicGeometry.Modules.CechResolution.app_injective_of_mono
    (sectionHom L.obj σ) W
  rw [LineBundleDescent.sectionHom_app, map_zero]
  exact hc

/-- If `N` is a tensor inverse of the line bundle `L` and `σ` is a regular section of `L`, then
the ideal sheaf of the zero scheme of `σ` is isomorphic to `N` (both are the dual of `L`), so
vanishing of `H¹(X, N)` gives vanishing of `H¹` of that ideal sheaf. -/
theorem isZero_relativeCohomology_zeroKernel {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec R) {L : LineBundle X} {σ : Γ(L.obj, ⊤)} (hσ : IsRegularSection L σ)
    (N : X.Modules) (p : tensorObj L.obj N ≅ structureSheaf X)
    (h : IsZero ((relativeCohomology f 1).obj N)) :
    IsZero ((relativeCohomology f 1).obj (zeroKernel σ)) := by
  have := isIso_evalHom hσ
  exact h.of_iso ((relativeCohomology f 1).mapIso
    (tensorInverseDualIso L N p ≪≫ asIso (evalHom σ))).symm

/-- A nonempty scheme smooth of relative dimension `d + 2` over a field, whose structure map is
an isomorphism on global sections, is not finite over that field: a finite such scheme would be
affine, hence isomorphic to the spectrum of the field, a single point whose local ring has
dimension `0`, while closed points of a scheme smooth of relative dimension `d + 2` have local
rings of dimension `d + 2`. -/
theorem not_isFinite_of_isIso_appTop (K : Type u) [Field K] (X : Scheme.{u})
    (f : X ⟶ Spec (.of K)) (d : ℕ) (hsm : SmoothOfRelativeDimension (d + 2) f) [Nonempty X]
    [IsIso f.appTop] : ¬ IsFinite f := by
  intro hfin
  have : IsAffine X := isAffine_of_isAffineHom f
  have hiso : IsIso f :=
    (HasAffineProperty.iff_of_isAffine (P := MorphismProperty.isomorphisms Scheme)).mpr
      ⟨inferInstance, inferInstance⟩
  have : Subsingleton X := f.isOpenEmbedding.injective.subsingleton
  obtain ⟨x⟩ := ‹Nonempty X›
  have hclosed : IsClosed ({x} : Set X) := by
    rw [show ({x} : Set X) = Set.univ from Set.eq_univ_of_forall fun y => Subsingleton.elim y x]
    exact isClosed_univ
  have hdim := fieldSmoothClosedPointStalkDimension K X f (d + 2) hsm x hclosed
  rw [ringKrullDim_stalk_eq_coheight x] at hdim
  have hmax : IsMax x := fun y _ => (Subsingleton.elim x y) ▸ le_refl x
  rw [Order.coheight_eq_zero.mpr hmax] at hdim
  have h' : ((d + 2 : ℕ) : WithBot ℕ∞) = 0 := hdim.symm
  exact absurd (by exact_mod_cast h' : d + 2 = 0) (by omega)

/-- **Connectedness of the zero locus of a section of an ample line bundle** over an
algebraically closed field, assuming the vanishing of `H¹(X, L⁻ᵐ)` for `m ≫ 0`. -/
theorem isConnected_compl_sectionOpen (H : AmpleInverseFirstCohomologyVanishingStatement.{u})
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (X : Scheme.{u}) (f : X ⟶ Spec (.of Ω)) (d : ℕ)
    (hsm : SmoothOfRelativeDimension (d + 2) f) (hp : IsProper f) [ConnectedSpace X]
    (M : LineBundle X) (hM : M.IsAmple) (n : ℕ) (hn : 1 ≤ n) (t : M.powSections n) :
    IsConnected ((M.sectionOpen t : Set X)ᶜ) := by
  have : Smooth f := hsm.smooth
  have : IsRegular X := IsRegular.of_smooth f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsIntegral X := IsRegular.isIntegral X
  have : IsIso f.appTop := isIso_appTop_of_proper_connected_reduced Ω X f
  obtain ⟨m₀, hm₀⟩ := H Ω X f d hsm hp inferInstance M hM
  obtain ⟨m, hm, hm₀m, σ, hσ⟩ := M.exists_sections_above_degree hn (fun _ : Unit => t) m₀
  rw [← hσ ()]
  let L : LineBundle X := ⟨tensorPow M.obj m, tensorPow_isLocallyFreeRankOne X M m⟩
  let σ' : Γ(L.obj, ⊤) := σ ()
  change IsConnected ((trivializationOpen L.obj σ' : Set X)ᶜ)
  have hne : ((trivializationOpen L.obj σ' : Set X)ᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    intro htop
    have htop' : trivializationOpen L.obj σ' = ⊤ := SetLike.coe_injective htop
    have := isIso_sectionHom_of_trivializationOpen_eq_top L.obj σ' htop'
    have hLa : L.IsAmple := positiveTensorPowerAmple X M L m hm hM ⟨Iso.refl _⟩
    exact not_isFinite_of_isIso_appTop Ω X f d hsm
      (properAmpleTrivialFinite Ω X f L hp hLa ⟨(asIso (sectionHom L.obj σ')).symm⟩)
  refine ⟨hne, ?_⟩
  by_cases h0 : (trivializationOpen L.obj σ' : Set X).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at h0
    rw [h0, Set.compl_empty]
    exact isPreconnected_univ
  have hreg := isRegularSection_of_nonempty L σ' h0
  let i := (zeroIdeal L σ').subschemeι
  have hH : IsZero ((relativeCohomology f 1).obj (kernelModule i)) :=
    isZero_relativeCohomology_zeroKernel f hreg (tensorPow M.inverse.obj m)
      (tensorPowInverseIso M.obj M.inverse.obj M.tensorInverseIso m) (hm₀ m hm₀m)
  have hsurj := surjective_appTop_of_isZero f i hH
  have hΩ : IsField Γ(Spec (.of Ω), ⊤) :=
    MulEquiv.isField (Field.toIsField Ω)
      (Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv.toMulEquiv
  have hfield : IsField Γ(X, ⊤) :=
    MulEquiv.isField hΩ (asIso f.appTop).commRingCatIsoToRingEquiv.symm.toMulEquiv
  have : PreconnectedSpace (zeroIdeal L σ').subscheme :=
    preconnectedSpace_of_surjective_appTop i hfield hsurj
  have hrange : Set.range i = (trivializationOpen L.obj σ' : Set X)ᶜ := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    ext x
    exact mem_support_iff_not_mem_trivializationOpen L σ' x
  rw [← hrange]
  exact isPreconnected_range i.continuous

/-- **Base change to an algebraically closed field.** In the situation of
`AmpleDivisorGeometricallyConnectedStatement`, every base change of `Y` to an algebraically
closed field `Ω` over `k` is connected, assuming the vanishing of `H¹(X, L⁻ᵐ)` for `m ≫ 0`. -/
theorem connectedSpace_of_isPullback_isAlgClosed
    (H : AmpleInverseFirstCohomologyVanishingStatement.{u})
    (k : Type u) [Field k] (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {W Y : Scheme.{u}} (q : W ⟶ Spec (.of k)) (j : Y ⟶ W) (d : ℕ)
    [SmoothOfRelativeDimension (d + 2) q] [IsProper q] [GeometricallyConnected q]
    (M : LineBundle W) (hM : M.IsAmple) (n : ℕ) (hn : 1 ≤ n) (t : M.powSections n)
    [IsClosedImmersion j] (hj : Set.range j = (M.sectionOpen t : Set W)ᶜ)
    {Z : Scheme.{u}} (a : Z ⟶ Y) (b : Z ⟶ Spec (.of Ω))
    (h : IsPullback a b (j ≫ q) (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))) :
    ConnectedSpace Z := by
  let ψ := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  let p := pullback.fst q ψ
  let f := pullback.snd q ψ
  have : ConnectedSpace (pullback q ψ : Scheme.{u}) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := f)
  have : IsAffineHom ψ := inferInstance
  have : IsAffineHom p := MorphismProperty.pullback_fst _ _ ‹_›
  have hM' := hM.pullback_of_isAffineHom p
  have hconn := isConnected_compl_sectionOpen H Ω (pullback q ψ) f d inferInstance inferInstance
    ((LineBundle.pullback p).obj M) hM' n hn (M.pullbackPowSection p t)
  rw [LineBundle.sectionOpen_pullbackPowSection] at hconn
  let c : Z ⟶ pullback q ψ := pullback.lift (a ≫ j) b (by rw [Category.assoc]; exact h.w)
  have hc : IsPullback a c j p :=
    IsPullback.of_bot (by simpa [c] using h) (by simp [c, p]) (IsPullback.of_hasPullback q ψ)
  have : IsClosedImmersion c :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion) hc
      inferInstance
  have hsurj : Function.Surjective hc.isoPullback.hom := fun x =>
    ⟨hc.isoPullback.inv x, by rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl⟩
  have hrange : Set.range c = p ⁻¹' Set.range j := by
    rw [← Scheme.Pullback.range_snd, ← hc.isoPullback_hom_snd, Scheme.Hom.comp_base,
      TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.mpr hsurj, Set.image_univ]
  have hconn' : _root_.IsConnected (Set.range c) := by
    rw [hrange, hj]
    exact hconn
  rw [connectedSpace_iff_univ]
  obtain ⟨⟨_, z, -⟩, hpre⟩ := hconn'
  refine ⟨⟨z, trivial⟩, ?_⟩
  rw [← Set.image_univ] at hpre
  exact c.isClosedEmbedding.isInducing.isPreconnected_image.mp hpre

/-- The target statement follows from the vanishing of `H¹(X, L⁻ᵐ)` for `m ≫ 0`. -/
theorem ampleDivisorGeometricallyConnected_of_vanishing
    (H : AmpleInverseFirstCohomologyVanishingStatement.{u}) :
    AmpleDivisorGeometricallyConnectedStatement.{u} := by
  intro k _ W Y q j d hsm hp hgc M hM n hn t hj hrange
  rw [geometricallyConnected_iff, geometrically_iff_of_commRing]
  intro K _ _ Z a b h
  let Ω := AlgebraicClosure K
  let : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
  let φ := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  have h' : IsPullback (pullback.fst b φ ≫ a) (pullback.snd b φ) (j ≫ q)
      (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) := by
    have := (IsPullback.of_hasPullback b φ).paste_horiz h
    convert this using 1
    rw [← Spec.map_comp]
    rfl
  have : ConnectedSpace (pullback b φ : Scheme.{u}) :=
    connectedSpace_of_isPullback_isAlgClosed H k Ω q j d M hM n hn t hrange _ _ h'
  have : Surjective φ := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  exact (Surjective.surj (f := pullback.fst b φ)).connectedSpace
    (pullback.fst b φ).continuous

end Langlands.AlgebraicGeometry.Picard.AmpleDivisorZeroLocus
