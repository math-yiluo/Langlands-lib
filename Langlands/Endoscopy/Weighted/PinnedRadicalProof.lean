import Langlands.Endoscopy.Weighted.PinnedRadical
import Langlands.GroupScheme.ComponentGaloisContinuityProof
import Langlands.GroupScheme.Absolute.InfiniteGaloisCocharacterDescent
import Langlands.GroupScheme.CocharacterTransportNaturality
import Langlands.GroupScheme.Rational.UnipotentRadicalProperties
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Dynamic.SplitContractingSubgroup
import Langlands.GroupScheme.AffineCocycleFppf
import Langlands.GroupScheme.GaloisCocycleFiniteRecovery
import Langlands.GroupScheme.GaloisCocycleConstruction
import Langlands.Ngo.PrincipalConstructionProof
import Langlands.GroupScheme.GaloisPointTransitivity

/-! # Proof of `PinnedRadicalStatement` -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Endoscopy.Weighted.PinnedRadicalProof

open scoped GeometricLie

set_option backward.isDefEq.respectTransparency false

section Lie

variable (F K : Type u) [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]

/-- A finite family of dual-number points of a finite-type algebra is fixed over one finite
intermediate field. -/
theorem exists_finite_fixing_dualNumber {A : Type u} [CommRing A] [Algebra F A]
    [Algebra.FiniteType F A] (p : A →ₐ[F] DualNumber K) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∀ σ ∈ E.fixingSubgroup,
        (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of F) σ.toAlgHom).comp p =
          p := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := F) (A := A)
  let t : Finset K := s.image (fun a => (p a).fst) ∪ s.image (fun a => (p a).snd)
  let E : IntermediateField F K := IntermediateField.adjoin F (t : Set K)
  refine ⟨E, IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral (R := F) x), ?_⟩
  intro σ hσ
  apply AlgHom.ext_of_adjoin_eq_top hs
  intro a ha
  have hfix : ∀ y ∈ t, σ y = y := fun y hy =>
    (IntermediateField.mem_fixingSubgroup_iff E σ).mp hσ y (IntermediateField.subset_adjoin _ _ hy)
  apply TrivSqZeroExt.ext
  · exact hfix _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
  · exact hfix _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))

omit [Algebra.IsAlgebraic F K] in
/-- An orbit map of the Krull-topological Galois group is locally constant once the point is
fixed by the fixing subgroup of a finite intermediate field. -/
theorem orbit_isLocallyConstant {X : Type*} [MulAction (K ≃ₐ[F] K) X] (x : X)
    (E : IntermediateField F K) (hE : FiniteDimensional F E)
    (hfix : ∀ τ ∈ E.fixingSubgroup, τ • x = x) :
    IsLocallyConstant (fun σ : K ≃ₐ[F] K => σ • x) := by
  have hnear : {τ : K ≃ₐ[F] K | τ • x = x} ∈ 𝓝 1 :=
    (krullTopology_mem_nhds_one_iff F K _).mpr ⟨E, hE, fun τ hτ => hfix τ hτ⟩
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
  have hcont : Continuous (fun τ : K ≃ₐ[F] K => σ⁻¹ * τ) := continuous_const.mul continuous_id
  have ht : Filter.Tendsto (fun τ : K ≃ₐ[F] K => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    simpa only [inv_mul_cancel] using hcont.tendsto σ
  have he : ∀ᶠ τ in 𝓝 σ, (σ⁻¹ * τ) • x = x := ht hnear
  refine he.mono fun τ hτ => ?_
  simpa only [← mul_smul, mul_inv_cancel_left] using congrArg (σ • ·) hτ

variable (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
  [LocallyOfFiniteType M.X.hom]

omit [Algebra.IsAlgebraic F K] [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom] in
/-- Coordinates of dual-number points are natural in the coefficient algebra. -/
theorem coordinates_affineMap [IsAffine M.X.left] (f : DualNumber K →ₐ[F] DualNumber K)
    (y : M.affinePoints (CommAlgCat.of F (DualNumber K))) :
    GaloisPoint.coordinates F M (DualNumber K) (Lie.affineMap M f y) =
      f.comp (GaloisPoint.coordinates F M (DualNumber K) y) :=
  AlgHom.ext fun a => by
    rw [GaloisPoint.coordinates_apply, AlgHom.comp_apply, GaloisPoint.coordinates_apply]
    exact M.affinePointEvaluation_map (CommAlgCat.ofHom f) y a

omit [Algebra.IsAlgebraic F K] [LocallyOfFiniteType M.X.hom] in
/-- A Galois element acting trivially on the coordinates of a tangent vector fixes it. -/
theorem smul_eq_of_coordinates [IsAffine M.X.left] (x : Additive (lieKernel M K))
    (τ : K ≃ₐ[F] K)
    (h : (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of F) τ.toAlgHom).comp
      (GaloisPoint.coordinates F M (DualNumber K) x.toMul.val) =
        GaloisPoint.coordinates F M (DualNumber K) x.toMul.val) :
    τ • x = x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change Lie.affineMap M (GeneralLinear.DualNumber.coefficientAlgMap τ.toAlgHom) x.toMul.val =
    x.toMul.val
  apply (GaloisPoint.coordinates F M (DualNumber K)).injective
  rw [coordinates_affineMap, h]

/-- The Galois orbit map of a tangent vector is locally constant for the Krull topology. -/
theorem lie_isLocallyConstant (x : Additive (lieKernel M K)) :
    IsLocallyConstant (fun σ : K ≃ₐ[F] K => σ • x) := by
  have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  obtain ⟨E, hE, hfix⟩ := exists_finite_fixing_dualNumber F K
    (GaloisPoint.coordinates F M (DualNumber K) x.toMul.val)
  exact orbit_isLocallyConstant F K x E hE fun τ hτ =>
    smul_eq_of_coordinates F K M x τ (hfix τ hτ)

end Lie

section Descent

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]

local notation "b" => algebraBaseMap F K
local notation "MK" => Functor.obj (GroupScheme.baseChange b) M

/-- A group whose base change to a field extension is connected reductive is smooth. -/
theorem smooth_of_pinning (P : GaloisPinningData F K M) : Smooth M.X.hom := by
  obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc F K
  exact smooth_of_baseChange b M P.isConnectedReductive.smooth

variable [LocallyOfFiniteType M.X.hom] (P : GaloisPinningData F K M)
local notation "p" => GaloisPinningData.toSplitPinning P

/-- A pinning-preserving automorphism fixes the sum of the positive coroots. -/
theorem galoisRepresentation_principalCocharacter (σ : K ≃ₐ[F] K)
    (h : KostantGalois.PreservesPinning σ P) :
    cocharacterLattice.galoisRepresentation F K P.torus σ (Ngo.principalCocharacter p) =
      Ngo.principalCocharacter p := by
  classical
  let θ := P.galoisAction σ
  unfold Ngo.principalCocharacter
  rw [map_sum]
  apply Finset.sum_equiv θ.indexEquiv (fun _ => by simp)
  intro i _
  have hi := LinearAlgebra.RootDatumZeroFace.isPos_indexEquiv_iff_of_based (p).base θ h.based i
  rw [RootPairing.Base.isPos_iff, RootPairing.Base.isPos_iff] at hi
  have hci : IsClosedImmersion ((GroupScheme.baseChange b).map P.inclusion).hom.hom.left :=
    P.isMaximalTorus.2.1
  have : Finite (weylImage (T := (CommGroupScheme.baseChange b).obj P.torus)
      ((GroupScheme.baseChange b).map P.inclusion)) :=
    splitTorusWeylImageFinite K _ _ P.isSplitTorus _ hci
  by_cases hpos : 0 < (p).base.height i
  · simp only [hpos, hi.mpr hpos, ↓reduceIte]
    exact (IsRootDatumOf.galoisRootIndexEquiv_coroot F K P.inclusion P.isRootDatum σ i).symm
  · have hneg : ¬ 0 < (p).base.height (θ.indexEquiv i) := fun h' => hpos (hi.mp h')
    simp only [hpos, hneg, ↓reduceIte, map_zero]

/-- The principal cocharacter of the pinning. -/
abbrev principalGm : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ MK :=
  CommGroupScheme.groupHom (Ngo.principalCocharacter p) ≫ (p).inclusion

omit [LocallyOfFiniteType M.X.hom] in
/-- The principal cocharacter and the chosen positive cocharacter have the same
contracting subgroup, since both are positive exactly on the positive roots. -/
theorem unipotent_principalGm :
    Dynamic.unipotent (principalGm P) = Dynamic.unipotent (p).positiveGm := by
  have hinc := relativeRootSignInclusions K MK (p).isConnectedReductive (p).torus (p).inclusion
    ((p).isMaximalTorus.isMaximalSplitTorus (p).isSplitTorus)
  have hsign : ∀ α ∈ relativeRoots (p).inclusion,
      0 < latticePairing (p).torus α (Ngo.principalCocharacter p) ↔
        0 < latticePairing (p).torus α (p).positiveCocharacter := by
    intro α hα
    obtain ⟨a, rfl⟩ : ∃ a, (p).rootDatum.root a = α := by
      rw [← Set.mem_range, (p).isRootDatum.2.1]
      exact hα
    rw [Ngo.pairing_principalCocharacter, (p).latticePairing_root_positiveCocharacter_pos_iff,
      RootPairing.Base.isPos_iff]
    omega
  unfold SplitPinning.positiveGm
  apply le_antisymm
  · exact (hinc _ _).2 fun α hα => (hsign α hα).mp
  · exact (hinc _ _).2 fun α hα => (hsign α hα).mpr

/-- Under a pinning-preserving Galois action the principal cocharacter is Galois-invariant. -/
theorem isInvariant_principalGm (hp : ∀ σ : K ≃ₐ[F] K, KostantGalois.PreservesPinning σ P) :
    GaloisCocharacterDescent.IsInvariant F K M (principalGm P) := by
  intro σ
  refine (transportCocharacter_naturality b (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
    P.inclusion (CommGroupScheme.groupHom (Ngo.principalCocharacter p))).trans ?_
  have h : transportCocharacter b (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) P.torus.toGrp
      (CommGroupScheme.groupHom (Ngo.principalCocharacter p)) =
      CommGroupScheme.groupHom (cocharacterLattice.galoisRepresentation F K P.torus σ
        (Ngo.principalCocharacter p)) := rfl
  rw [h, galoisRepresentation_principalCocharacter P σ (hp σ)]
  rfl

variable [IsGalois F K]

/-- The principal cocharacter descended to the base field. -/
def descendedGm (hp : ∀ σ : K ≃ₐ[F] K, KostantGalois.PreservesPinning σ P) :
    (Gm (Spec (CommRingCat.of F))).toGrp ⟶ M :=
  InfiniteGaloisCocharacterDescent.descend F K M (principalGm P) (isInvariant_principalGm P hp)

/-- The contracting subgroup of the descended cocharacter is a form of the
positive unipotent radical of the pinning. -/
theorem baseChange_unipotent_descendedGm
    (hp : ∀ σ : K ≃ₐ[F] K, KostantGalois.PreservesPinning σ P) :
    (Dynamic.unipotent (descendedGm P hp)).baseChange b = Dynamic.unipotent (p).positiveGm := by
  rw [← Dynamic.unipotent_baseChange, ← unipotent_principalGm P]
  congr 1
  exact InfiniteGaloisCocharacterDescent.baseChange_descend F K M _ _

/-- Membership in the positive unipotent radical, read on points of the original group. -/
theorem mem_kostantUPlus_iff (hp : ∀ σ : K ≃ₐ[F] K, KostantGalois.PreservesPinning σ P)
    (g : M.affinePoints (CommAlgCat.of F K)) :
    (Lie.affineBaseChangeEquiv F K M K).symm g ∈ kostantUPlus p ↔
      g ∈ (Dynamic.unipotent (descendedGm P hp)).carrier _ := by
  unfold kostantUPlus
  rw [← baseChange_unipotent_descendedGm P hp, SubgroupFunctor.mem_baseChange]
  have hg : GroupScheme.baseChangePointsEquiv b M _ ((Lie.affineBaseChangeEquiv F K M K).symm g) =
      (Lie.affineBaseTestIso F K K).hom ≫ g :=
    MulEquiv.apply_symm_apply _ _
  rw [hg]
  constructor
  · intro h
    simpa using (Dynamic.unipotent (descendedGm P hp)).comp_mem (Lie.affineBaseTestIso F K K).inv h
  · intro h
    exact (Dynamic.unipotent (descendedGm P hp)).comp_mem _ h

end Descent

section Cohomology

variable {F : Type u} [Field F]

/-- The spectrum of a finite field extension is an fppf cover. -/
theorem cover_fppf (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E] :
    Flat (GaloisCocycle.cover F E).hom ∧ Surjective (GaloisCocycle.cover F E).hom ∧
      LocallyOfFinitePresentation (GaloisCocycle.cover F E).hom := by
  obtain ⟨hs, hf, -⟩ := fieldExtension_fpqc F E
  refine ⟨hf, hs, ?_⟩
  change LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap F E)))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  exact RingHom.finitePresentation_algebraMap.mpr
    (Algebra.FinitePresentation.of_finiteType.mp inferInstance)

variable {K : Type u} [Field K] [Algebra F K] [IsGalois F K]

/-- A locally constant Galois cocycle valued in a group with a split series is a coboundary. -/
theorem exists_coboundary_of_hasSplitSeries (H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom H.X.hom] {n : ℕ} (hH : RelativeRoot.HasSplitSeries n H)
    (c : (K ≃ₐ[F] K) → H.affinePoints (CommAlgCat.of F K))
    (hc : ∀ σ τ, c (σ * τ) = c σ * GaloisPoint.conjugate F K H σ (c τ))
    (hloc : ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∀ σ ∈ E.fixingSubgroup, c σ = 1) :
    ∃ f : H.affinePoints (CommAlgCat.of F K),
      ∀ σ, c σ = f * (GaloisPoint.conjugate F K H σ f)⁻¹ := by
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  obtain ⟨E, hfin, hgal, htriv⟩ := GaloisCocycleFiniteRecovery.exists_finite_galois_trivial c hloc
  obtain ⟨h1, h2, h3⟩ := cover_fppf (F := F) E
  let ξ := GaloisCocycle.ofValues (GaloisCocycleFiniteRecovery.value H c hc E htriv)
    (GaloisCocycleFiniteRecovery.value_mul H c hc E htriv)
  obtain ⟨f₀, hf₀⟩ := (GaloisCocycle.isTrivial_iff ξ).mp (ξ.isTrivial_fppf_of_hasSplitSeries hH)
  refine ⟨GaloisPoint.relativeExtend F E K H f₀, fun σ => ?_⟩
  have h := hf₀ (σ.restrictNormal E)
  rw [GaloisCocycle.value_ofValues] at h
  rw [← GaloisCocycleFiniteRecovery.extend_value H c hc E htriv σ, h, map_mul, map_inv,
    GaloisPoint.relativeExtend_conjugate]

end Cohomology

section Main

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
  [LocallyOfFiniteType M.X.hom] (P : GaloisPinningData F K M)

/-- Every locally constant cocycle valued in the positive unipotent radical is a coboundary of
a point of that radical. -/
theorem exists_coboundary (hp : ∀ σ : K ≃ₐ[F] K, KostantGalois.PreservesPinning σ P)
    (m : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (M.affinePoints (CommAlgCat.of F K)))
    (hm : IsLocallyConstant m.val)
    (hU : ∀ σ, (Lie.affineBaseChangeEquiv F K M K).symm (m.val σ) ∈
      kostantUPlus P.toSplitPinning) :
    ∃ g, (Lie.affineBaseChangeEquiv F K M K).symm g ∈ kostantUPlus P.toSplitPinning ∧
      ∀ σ, m.val σ = g⁻¹ * σ • g := by
  have : Smooth M.X.hom := smooth_of_pinning P
  have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  let χ := descendedGm P hp
  have hj := Dynamic.Affine.isRepresentedBy_unipotentHom χ
  have hcl := Dynamic.Affine.isClosedSubgroup_unipotentHom χ
  have : IsAffineHom (Dynamic.Affine.unipotentScheme χ).X.hom := hcl.isAffineHom
  have : Mono (Dynamic.Affine.unipotentHom χ).hom.hom := hj.1
  obtain ⟨n, hn⟩ := Dynamic.isSplitUnipotent_of_isRepresentedBy_unipotent χ hj hcl
  let incl := (Dynamic.Affine.unipotentScheme χ).affinePointsTarget (Dynamic.Affine.unipotentHom χ)
    (CommAlgCat.of F K)
  have hincl : Function.Injective incl := fun x y h =>
    (cancel_mono (Dynamic.Affine.unipotentHom χ).hom.hom).mp h
  have hmem : ∀ g, (Lie.affineBaseChangeEquiv F K M K).symm g ∈ kostantUPlus P.toSplitPinning ↔
      g ∈ Set.range incl := by
    intro g
    rw [mem_kostantUPlus_iff P hp, ← hj.2, SubgroupFunctor.mem_range]
    exact Iff.rfl
  have hconj : ∀ (σ : K ≃ₐ[F] K) y,
      σ • incl y = incl (GaloisPoint.conjugate F K (Dynamic.Affine.unipotentScheme χ) σ y) := by
    intro σ y
    change GaloisPoint.conjugate F K M σ (y ≫ _) =
      GaloisPoint.conjugate F K (Dynamic.Affine.unipotentScheme χ) σ y ≫ _
    simp only [GaloisPoint.conjugate, GroupScheme.affinePointMap_apply, Category.assoc]
  choose c hc using fun σ => (hmem (m.val σ)).mp (hU σ)
  have hcoc : ∀ σ τ, c (σ * τ) =
      c σ * GaloisPoint.conjugate F K (Dynamic.Affine.unipotentScheme χ) σ (c τ) := by
    intro σ τ
    apply hincl
    rw [map_mul, ← hconj, hc, hc, hc, m.property]
  have hone : m.val 1 = 1 := by
    have h := m.property 1 1
    rw [one_mul, one_smul] at h
    exact mul_eq_left.mp h.symm
  have hloc : ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∀ σ ∈ E.fixingSubgroup, c σ = 1 := by
    have hopen : {σ : K ≃ₐ[F] K | m.val σ = m.val 1} ∈ 𝓝 1 :=
      (hm.isOpen_fiber _).mem_nhds rfl
    obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff F K _).mp hopen
    refine ⟨E, hE, fun σ hσ => hincl ?_⟩
    rw [hc, map_one, ← hone]
    exact hsub hσ
  obtain ⟨f, hf⟩ := exists_coboundary_of_hasSplitSeries _ hn c hcoc hloc
  refine ⟨(incl f)⁻¹, ?_, fun σ => ?_⟩
  · rw [map_inv]
    exact inv_mem ((hmem _).mpr ⟨f, rfl⟩)
  · rw [← hc σ, hf σ, map_mul, map_inv, smul_inv', hconj, inv_inv]

end Main

/-- Discreteness of the geometric Lie action and vanishing of first Galois cohomology of the
positive unipotent radical. -/
theorem pinnedRadicalStatement : PinnedRadicalStatement.{u} := by
  intro F K _ _ _ _ M _ _ P hp
  refine ⟨fun x => lie_isLocallyConstant F K M x, ?_⟩
  intro U m hm hU
  exact exists_coboundary P hp m hm hU

end Langlands.Endoscopy.Weighted.PinnedRadicalProof
