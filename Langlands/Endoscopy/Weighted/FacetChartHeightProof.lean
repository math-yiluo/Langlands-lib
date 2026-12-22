import Langlands.Endoscopy.Weighted.FacetInheritedTop
import Langlands.Endoscopy.Weighted.FacetProjection
import Langlands.Endoscopy.Weighted.FacetWeightImageProof
import Langlands.Endoscopy.Weighted.LeviHeightProof
import Langlands.Endoscopy.Weighted.TorusCharacterPeriod

/-! # Rational characters identify the fixed centre of an inherited chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Ngo.Nonstandard Langlands.LinearAlgebra.RationalSpan
open scoped ValuativeRel CategoryTheory.MonObj TensorProduct

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 180000

namespace ChartHeight

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

local notation "K" => SeparableClosure F

/-- The pinned torus of a chart is affine over the ground field. -/
theorem isAffineHom_torus (C : Chart R P) : IsAffineHom C.p.torus.toGrp.X.hom := by
  have : IsAffine C.p.torus.toGrp.X.left :=
    SplittingAssembly.isAffine_of_isTorus _ (LeviHeightProof.isTorus_torus C.p)
  infer_instance

/-- Restriction of rational characters to the pinned torus of a chart, in
lattice coordinates, is injective. -/
theorem restrict_injective (C : Chart R P) :
    Function.Injective (LeviHeight.restrict C.p C.L) := by
  have hM := C.redG
  obtain ⟨A, a, ha⟩ := (splitComponentStatement F C.G hM).1
  have hres := characterRestriction F C.G hM A a ha
  have hT : IsTorus C.p.torus.toGrp := LeviHeightProof.isTorus_torus C.p
  have : IsAffine C.p.torus.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  have : Flat (algebraBaseMap F K) := (fieldExtension_fpqc F K).2.1
  have : Surjective (algebraBaseMap F K) := (fieldExtension_fpqc F K).1
  have hinc : IsClosedSubgroup C.p.inclusion :=
    IsClosedSubgroup.of_baseChange_of_isAffine (algebraBaseMap F K) C.p.isMaximalTorus.2.1
  have hmax : IsMaximalTorus C.p.inclusion :=
    IsMaximalTorus.of_baseChange hinc C.p.isMaximalTorus
  obtain ⟨g, hg⟩ := ha.1.2.exists_factor_of_isMaximalTorus ha.1.1.1.isTorus hmax
  intro χ ψ h
  have h1 : characterRestrict C.p.inclusion χ = characterRestrict C.p.inclusion ψ := by
    have h' := congrArg C.L.weight h
    rw [LeviHeightProof.weight_restrict, LeviHeightProof.weight_restrict] at h'
    exact (rationalCharacters.equivCharacterLattice _).injective
      (characterLattice.baseChange_injective _ _ h')
  apply hres.1
  rw [← hg, characterRestrict_comp, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h1]

omit [Finite k] in
/-- The identity restriction of a transport. -/
theorem restricts_refl (t : Transport R k) : t.Restricts t (Set.Subset.refl R) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Every real height on the rational characters of the chart is the
evaluation of a fixed central direction. -/
theorem eval_surjective (he : t.Invariant e) (Y : Inherited t S W v₀ e P) :
    Function.Surjective (Y.C.eval t e) := by
  intro y
  have hinj : Function.Injective (characterRestrict Y.i) := by
    intro χ ψ h
    refine restrict_injective Y.C ?_
    rw [← Y.levi.character χ, ← Y.levi.character ψ, h]
  obtain ⟨y', hy'⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    (characterRestrict Y.i) hinj y
  obtain ⟨a, ha⟩ := Y.height.2 y'
  refine ⟨(t.flat e R).orthogonalProjectionOnto a.val, ?_⟩
  refine AddMonoidHom.ext fun χ => ?_
  rw [Chart.eval_projection Y.C he (restricts_refl t) a χ, ← Y.levi.character χ,
    ← DFunLike.congr_fun hy' χ, AddMonoidHom.comp_apply, ← ha]
  rfl

/-! ### Injectivity -/

/-- The rational kernel of restriction to the largest split subtorus, the roots and the
restricted rational characters together span the rationalized lattice: a functional
vanishing on all three is zero. -/
theorem functional_eq_zero (C : Chart R P)
    {S₀ : CommGroupScheme (Spec (CommRingCat.of F))} (s : S₀ ⟶ C.p.torus)
    (hs : IsLargestSplitSubtorus (CommGroupScheme.groupHom s)) (φ : D.XQ →ₗ[ℚ] ℝ)
    (hroot : ∀ a ∈ R, φ (ratMap D.X (D.datum.root a)) = 0)
    (hchar : ∀ χ, φ (ratMap D.X (LeviHeight.restrict C.p C.L χ)) = 0)
    (hker : ∀ z : D.X,
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map s ≫ C.L.weight z = 0 →
        φ (ratMap D.X z) = 0) :
    φ = 0 := by
  classical
  have hM := C.redG
  have : ConnectedSpace C.G.X.left := hM.connectedSpace
  have : Module.Finite ℤ (rationalCharacters C.G) := (rationalCharacterLattice F C.G hM).2
  obtain ⟨A, a, ha⟩ := (splitComponentStatement F C.G hM).1
  have hres := characterRestriction F C.G hM A a ha
  have hT : IsTorus C.p.torus.toGrp := LeviHeightProof.isTorus_torus C.p
  have : IsAffine C.p.torus.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  have : Flat (algebraBaseMap F K) := (fieldExtension_fpqc F K).2.1
  have : Surjective (algebraBaseMap F K) := (fieldExtension_fpqc F K).1
  have hinc : IsClosedSubgroup C.p.inclusion :=
    IsClosedSubgroup.of_baseChange_of_isAffine (algebraBaseMap F K) C.p.isMaximalTorus.2.1
  have hmax : IsMaximalTorus C.p.inclusion :=
    IsMaximalTorus.of_baseChange hinc C.p.isMaximalTorus
  have : LocallyOfFiniteType C.p.torus.toGrp.X.hom := by
    have : IsClosedImmersion C.p.inclusion.hom.hom.left := hinc
    rw [← Over.w C.p.inclusion.hom.hom]
    infer_instance
  obtain ⟨g, hg⟩ := ha.1.2.exists_factor_of_isMaximalTorus ha.1.1.1.isTorus hmax
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  let bF := algebraBaseMap F K
  let sK := (CommGroupScheme.baseChange bF).map s
  have hS₀ : IsSplitTorus S₀.toGrp := hs.1.1
  have hS₀K : IsSplitTorus ((CommGroupScheme.baseChange bF).obj S₀).toGrp :=
    IsSplitTorus.baseChange bF hS₀
  let rK : D.X →+ characterLattice ((CommGroupScheme.baseChange bF).obj S₀) :=
    (Preadditive.leftComp _ sK).comp C.L.weight.toAddEquiv.toAddMonoidHom
  have hrK : ∀ x, rK x = sK ≫ C.L.weight x := fun _ => rfl
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := ℤ) (M := rationalCharacters C.G)
  let R₀ : Set D.X := D.datum.root '' R ∪ LeviHeight.restrict C.p C.L '' (G : Set _)
  have hR₀ : R₀.Finite := (Set.toFinite _).union (G.finite_toSet.image _)
  have : Finite (rK '' R₀) := (hR₀.image _).to_subtype
  -- a cocharacter of the subtorus orthogonal to the restricted generators is trivial
  have hcore : ∀ ν' : cocharacterLattice ((CommGroupScheme.baseChange bF).obj S₀),
      (∀ α ∈ rK '' R₀, latticePairing _ α ν' = 0) → ν' = 0 := by
    intro ν' hν'
    obtain ⟨ν, rfl⟩ := (hS₀.cocharacterLattice_baseChange_bijective bF S₀).surjective ν'
    have hν0 : ν = 0 := by
      refine LeviHeightProof.cocharacter_eq_zero C.p ha hres.2 (Additive.ofMul g) hg hinc s
        hs.1.2 ν ?_ ?_
      · apply LeviHeightProof.isCentral_of_pairing_root C.p s ν
        intro j
        rw [← C.L.root j]
        exact hν' (rK (D.datum.root (C.L.index j))) ⟨_, Or.inl ⟨_, (C.L.index j).2, rfl⟩, rfl⟩
      · have hgen : ∀ χ ∈ (G : Set (rationalCharacters C.G)), latticePairing S₀
            (s ≫ rationalCharacters.equivCharacterLattice C.p.torus
              (characterRestrict C.p.inclusion χ)) ν = 0 := by
          intro χ hχ
          rw [← latticePairing_baseChange bF, characterLattice.baseChange_precomp]
          have h := hν' (rK (LeviHeight.restrict C.p C.L χ)) ⟨_, Or.inr ⟨χ, hχ, rfl⟩, rfl⟩
          rw [hrK, LeviHeightProof.weight_restrict] at h
          exact h
        let ℓ : rationalCharacters C.G →ₗ[ℤ] ℤ :=
          (((latticePairing S₀).flip ν).toAddMonoidHom.comp ((Preadditive.leftComp _ s).comp
            ((rationalCharacters.equivCharacterLattice C.p.torus).toAddMonoidHom.comp
              (characterRestrict C.p.inclusion)))).toIntLinearMap
        have hℓ : ℓ = 0 := LinearMap.ext_on hG (fun χ hχ => hgen χ hχ)
        intro χ
        exact LinearMap.congr_fun hℓ χ
    rw [hν0, map_zero]
  -- every weight lies in the span of the generators up to the kernel of restriction
  let rQ : D.XQ →ₗ[ℚ] ℚ ⊗[ℤ] characterLattice ((CommGroupScheme.baseChange bF).obj S₀) :=
    TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ rK.toIntLinearMap
  have hrQ : ∀ x, rQ (toRat x) = toRat (rK x) := fun x => by
    simp only [rQ, toRat_apply, TensorProduct.AlgebraTensorModule.lTensor_tmul]
    rfl
  have hspan : ∀ x : D.X, toRat x ∈ ratSpan R₀ ⊔ LinearMap.ker rQ := by
    intro x
    have hmem : toRat (rK x) ∈ ratSpan (rK '' R₀) := by
      apply (hS₀K.toRat_mem_ratSpan_iff_annihilator (rK '' R₀) (rK x)).mpr
      intro ν' hν'
      rw [hcore ν' hν', map_zero]
    have hmap : ratSpan (rK '' R₀) = (ratSpan R₀).map rQ := by
      simp only [ratSpan, Submodule.map_span, Set.image_image, hrQ]
    rw [hmap] at hmem
    obtain ⟨w, hw, hwx⟩ := hmem
    have hx : toRat x = w + (toRat x - w) := by abel
    rw [hx]
    refine Submodule.add_mem_sup hw ?_
    rw [LinearMap.mem_ker, map_sub, hwx, hrQ, sub_self]
  have hker' : LinearMap.ker rQ ≤ LinearMap.ker φ := by
    have hkerEq : LinearMap.ker rQ = LinearMap.range
        (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ
          (LinearMap.ker rK.toIntLinearMap).subtype) :=
      Module.Flat.ker_lTensor_eq ℚ ℚ rK.toIntLinearMap
    rw [hkerEq]
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    have h0 : φ.comp (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ
        (LinearMap.ker rK.toIntLinearMap).subtype) = 0 := by
      apply TensorProduct.AlgebraTensorModule.ext
      intro q z
      simp only [LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.lTensor_tmul,
        Submodule.coe_subtype, LinearMap.zero_apply]
      have hq : q ⊗ₜ[ℤ] (z : D.X) = q • ((1 : ℚ) ⊗ₜ[ℤ] (z : D.X)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hq, map_smul]
      have h := hker z z.2
      simp only [ratMap, TensorProduct.mk_apply] at h
      rw [h, smul_zero]
    exact LinearMap.congr_fun h0 y
  have hR₀φ : ratSpan R₀ ≤ LinearMap.ker φ := by
    rw [ratSpan, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rcases hy with ⟨i, hi, rfl⟩ | ⟨χ, -, rfl⟩
    · exact hroot i hi
    · exact hchar χ
  apply LeviHeightProof.eq_zero_of_ratMap
  intro x
  exact sup_le hR₀φ hker' (hspan x)

/-- A functional invariant under the Galois action on the characters of the pinned torus
vanishes on every weight whose restriction to the largest split subtorus is trivial: the
Galois action factors through a finite quotient, and the orbit sum of the weight is a
Galois-fixed character trivial on the largest split subtorus, hence zero. -/
theorem eq_zero_of_pinnedInvariant (C : Chart R P)
    {S₀ : CommGroupScheme (Spec (CommRingCat.of F))} (s : S₀ ⟶ C.p.torus)
    (hs : IsLargestSplitSubtorus (CommGroupScheme.groupHom s)) (φ : D.XQ →ₗ[ℚ] ℝ)
    (hinv : ∀ (σ : Gal(K/F)) (x : D.X), φ (ratMap D.X (C.L.weight.symm
      (characterLattice.galoisRepresentation F K C.p.torus σ (C.L.weight x)))) =
        φ (ratMap D.X x))
    (z : D.X)
    (hz : (CommGroupScheme.baseChange (algebraBaseMap F K)).map s ≫ C.L.weight z = 0) :
    φ (ratMap D.X z) = 0 := by
  classical
  have hT : IsTorus C.p.torus.toGrp := LeviHeightProof.isTorus_torus C.p
  have : IsAffineHom C.p.torus.toGrp.X.hom := isAffineHom_torus C
  have : IsAffine C.p.torus.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  have : Flat (algebraBaseMap F K) := (fieldExtension_fpqc F K).2.1
  have : Surjective (algebraBaseMap F K) := (fieldExtension_fpqc F K).1
  have hinc : IsClosedSubgroup C.p.inclusion :=
    IsClosedSubgroup.of_baseChange_of_isAffine (algebraBaseMap F K) C.p.isMaximalTorus.2.1
  have : LocallyOfFiniteType C.p.torus.toGrp.X.hom := by
    have : IsClosedImmersion C.p.inclusion.hom.hom.left := hinc
    rw [← Over.w C.p.inclusion.hom.hom]
    infer_instance
  have := multiplicativeTypeAbsoluteCharacterFinite F C.p.torus hT.isMultiplicativeType
  obtain ⟨E, hfin, hgal, r, hr⟩ := discreteGaloisFiniteFactorization F _
    (characterLattice.galoisRepresentation F K C.p.torus)
    (multiplicativeTypeAbsoluteCharacterSmooth F C.p.torus hT.isMultiplicativeType)
  let := Fintype.ofFinite (E ≃ₐ[F] E)
  let sK := (CommGroupScheme.baseChange (algebraBaseMap F K)).map s
  have hρ : ∀ σ : Gal(K/F), characterLattice.galoisRepresentation F K C.p.torus σ =
      r (AlgEquiv.restrictNormalHom E σ) := fun σ => by rw [← hr]; rfl
  have hsurj : Function.Surjective (AlgEquiv.restrictNormalHom (F := F) (K₁ := K) E) :=
    AlgEquiv.restrictNormalHom_surjective K
  let w := C.L.weight z
  let wbar := ∑ c : E ≃ₐ[F] E, r c w
  have hfix : ∀ σ : Gal(K/F),
      characterLattice.galoisRepresentation F K C.p.torus σ wbar = wbar := by
    intro σ
    rw [hρ σ]
    simp only [wbar, map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft (AlgEquiv.restrictNormalHom E σ)) _ _
      (fun c => by rw [Equiv.coe_mulLeft, map_mul]; rfl)
  have hzero : ∀ c, sK ≫ r c w = 0 := by
    intro c
    obtain ⟨σ, rfl⟩ := hsurj c
    rw [← hρ σ, ← characterLattice.galoisRepresentation_naturality]
    change characterLattice.galoisRepresentation _ _ _ σ (sK ≫ C.L.weight z) = 0
    rw [hz, map_zero]
  have hres : sK ≫ wbar = 0 := by
    simp only [wbar, Preadditive.comp_sum, hzero, Finset.sum_const_zero]
  have hwbar : wbar = 0 :=
    IsLargestSplitSubtorus.galoisFixed_character_eq_zero hT hs wbar hfix hres
  have hterm : ∀ c, φ (ratMap D.X (C.L.weight.symm (r c w))) = φ (ratMap D.X z) := by
    intro c
    obtain ⟨σ, rfl⟩ := hsurj c
    rw [← hρ σ]
    exact hinv σ z
  have hsum : φ (ratMap D.X (C.L.weight.symm wbar)) =
      (Fintype.card (E ≃ₐ[F] E) : ℝ) * φ (ratMap D.X z) := by
    simp only [wbar, map_sum, hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hwbar, map_zero, map_zero, map_zero] at hsum
  have hcard : (Fintype.card (E ≃ₐ[F] E) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (mul_eq_zero.mp hsum.symm).resolve_left hcard

/-- Galois conjugation moves the image of a point of the pinned torus by the conjugation
of torus points. -/
theorem conjugate_inclusion (C : Chart R P) (σ : Gal(K/F))
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    GaloisPoint.conjugate F K C.G σ
        (Lie.affineBaseChangeEquiv F K C.G K (h ≫ C.p.toSplitPinning.inclusion.hom.hom)) =
      Lie.affineBaseChangeEquiv F K C.G K
        (EquivariantCharacterValueDescent.inverseConjugate F K C.p.torus σ⁻¹ h ≫
          C.p.toSplitPinning.inclusion.hom.hom) := by
  refine Eq.trans ?_ (Lie.affineBaseChangeEquiv_target F K C.p.inclusion
    (EquivariantCharacterValueDescent.inverseConjugate F K C.p.torus σ⁻¹ h)).symm
  refine (congrArg (GaloisPoint.conjugate F K C.G σ)
    (Lie.affineBaseChangeEquiv_target F K C.p.inclusion h)).trans ?_
  refine Eq.trans ?_ (congrArg (fun w => w ≫ C.p.inclusion.hom.hom)
    (EquivariantCharacterValueDescent.affineBaseChangeEquiv_inverseConjugate F K C.p.torus
      σ⁻¹ h)).symm
  exact DFunLike.congr_fun (GroupScheme.affinePointsTarget_naturality C.p.torus.toGrp
    C.p.inclusion (CommAlgCat.ofHom σ.toAlgHom))
    (Lie.affineBaseChangeEquiv F K C.p.torus.toGrp K h)

/-- At a point of the pinned torus with central image, a realized transport and the
Galois action on characters give the same character values. -/
theorem characterValue_central (C : Chart R P) (ht : C.Realizes t) {σ : Gal(K/F)}
    {τ : TameOperator k} (hτ : τ.RealizedBy B σ⁻¹)
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (hc : ∀ z : GeometricLie.Points K C.G,
      Commute z (Lie.affineBaseChangeEquiv F K C.G K (h ≫ C.p.toSplitPinning.inclusion.hom.hom)))
    (x : D.X) :
    Lie.characterValue (C.L.weight x) h =
      Lie.characterValue (characterLattice.galoisRepresentation F K C.p.torus σ
        (C.L.weight (t.weight τ x))) h := by
  have hpoint : ∀ h' : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
      (∀ z : GeometricLie.Points K C.G, Commute z
        (Lie.affineBaseChangeEquiv F K C.G K (h' ≫ C.p.toSplitPinning.inclusion.hom.hom))) →
      C.point h' =
        Lie.affineBaseChangeEquiv F K C.G K (h' ≫ C.p.toSplitPinning.inclusion.hom.hom) := by
    intro h' hc'
    change C.g * _ * C.g⁻¹ = _
    rw [(hc' C.g).eq, mul_assoc, mul_inv_cancel, mul_one]
  let h₁ := EquivariantCharacterValueDescent.inverseConjugate F K C.p.torus σ h
  have hconj : GaloisPoint.conjugate F K C.G σ⁻¹
      (Lie.affineBaseChangeEquiv F K C.G K (h ≫ C.p.toSplitPinning.inclusion.hom.hom)) =
      Lie.affineBaseChangeEquiv F K C.G K (h₁ ≫ C.p.toSplitPinning.inclusion.hom.hom) := by
    have e := conjugate_inclusion C σ⁻¹ h
    rwa [inv_inv] at e
  have hc₁ : ∀ z : GeometricLie.Points K C.G, Commute z
      (Lie.affineBaseChangeEquiv F K C.G K (h₁ ≫ C.p.toSplitPinning.inclusion.hom.hom)) := by
    intro z
    have hz : GaloisPoint.conjugate F K C.G σ⁻¹ (GaloisPoint.conjugate F K C.G σ z) = z := by
      rw [← GaloisPoint.conjugate_mul, inv_mul_cancel, GaloisPoint.conjugate_one]
    have e := (hc (GaloisPoint.conjugate F K C.G σ z)).map (GaloisPoint.conjugate F K C.G σ⁻¹)
    rwa [hconj, hz] at e
  obtain ⟨h', hh', hval⟩ := ht.torus τ σ⁻¹ hτ h
  have hh'₁ : h' = h₁ := by
    apply WeightImage.point_injective C
    rw [← hh', hpoint h hc, hpoint h₁ hc₁]
    exact hconj
  apply Units.ext
  have e := hval x
  rw [hh'₁, EquivariantCharacterValueDescent.characterValue_inverseConjugate] at e
  exact σ⁻¹.injective e

/-- For a chart realizing a transport, a functional vanishing on the roots and fixed by
the transport is fixed by the Galois action on the characters of the pinned torus. The two
actions agree on central points of the torus, so they differ by rational combinations of
roots. -/
theorem pinned_invariant (C : Chart R P) (ht : C.Realizes t) (φ : D.XQ →ₗ[ℚ] ℝ)
    (hroot : ∀ a ∈ R, φ (ratMap D.X (D.datum.root a)) = 0)
    (hfix : ∀ τ z, φ ((t.weight τ).baseChange ℤ ℚ _ _ z) = φ z)
    (σ : Gal(K/F)) (x : D.X) :
    φ (ratMap D.X (C.L.weight.symm
      (characterLattice.galoisRepresentation F K C.p.torus σ (C.L.weight x)))) =
      φ (ratMap D.X x) := by
  classical
  obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B σ⁻¹
  let bF := algebraBaseMap F K
  have : IsAffineHom ((GroupScheme.baseChange bF).obj C.G).X.hom := by
    change IsAffineHom (CategoryTheory.Limits.pullback.snd C.G.X.hom bF)
    infer_instance
  have : Smooth ((GroupScheme.baseChange bF).obj C.G).X.hom := by
    change Smooth (CategoryTheory.Limits.pullback.snd C.G.X.hom bF)
    infer_instance
  have : ConnectedSpace C.G.X.left := C.redG.connectedSpace
  have : ConnectedSpace ((GroupScheme.baseChange bF).obj C.G).X.left :=
    C.G.connectedSpace_baseChange_of_smooth_affine bF
  let ρσ := characterLattice.galoisRepresentation F K C.p.torus σ
  let wK : D.X ≃ₗ[ℤ] characterLattice ((CommGroupScheme.baseChange bF).obj C.p.torus) :=
    C.L.weight
  let RK : Set (characterLattice ((CommGroupScheme.baseChange bF).obj C.p.torus)) :=
    wK '' (D.datum.root '' R)
  have : Finite RK := ((Set.toFinite _).image _).to_subtype
  have hdiff : ∀ y : D.X,
      toRat (wK y - ρσ (wK (t.weight τ y))) ∈ ratSpan RK := by
    intro y
    apply (C.p.isSplitTorus.toRat_mem_ratSpan_iff_annihilator RK _).mpr
    intro ν hν
    have hcent : IsCentral (CommGroupScheme.groupHom ν ≫ C.p.toSplitPinning.inclusion) := by
      apply rootAnnihilatorCentrality K _ _ C.p.isSplitTorus C.p.toSplitPinning.inclusion ν
      intro α hα
      change α ∈ roots _ at hα
      rw [← C.p.toSplitPinning.isRootDatum.2.1] at hα
      obtain ⟨j, rfl⟩ := hα
      apply hν
      rw [← C.L.root j]
      exact ⟨_, ⟨_, (C.L.index j).2, rfl⟩, rfl⟩
    obtain ⟨v, hv⟩ := WeightImage.exists_unit_zpow_eq_one (F := F)
    let u := (Gm.algebraPointsEquiv (R := CommRingCat.of K) K).symm v
    let h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K :=
      u ≫ (CommGroupScheme.groupHom ν).hom.hom
    have hc : ∀ z : GeometricLie.Points K C.G, Commute z
        (Lie.affineBaseChangeEquiv F K C.G K (h ≫ C.p.toSplitPinning.inclusion.hom.hom)) := by
      intro z
      obtain ⟨z', rfl⟩ := (Lie.affineBaseChangeEquiv F K C.G K).surjective z
      apply Commute.map
      have hm := hcent _ u
      have e := (commute_of_mem_center hm z').symm
      rwa [show u ≫ (CommGroupScheme.groupHom ν ≫ C.p.toSplitPinning.inclusion).hom.hom =
        h ≫ C.p.toSplitPinning.inclusion.hom.hom from (Category.assoc _ _ _).symm] at e
    have e := characterValue_central C ht hτ h hc y
    rw [CoordinateWeights.characterValue_cocharacter,
      CoordinateWeights.characterValue_cocharacter] at e
    change Gm.algebraPointsEquiv K ((Gm.algebraPointsEquiv (R := CommRingCat.of K) K).symm v) ^
      latticePairing _ (C.L.weight y) ν = Gm.algebraPointsEquiv K
        ((Gm.algebraPointsEquiv (R := CommRingCat.of K) K).symm v) ^
          latticePairing _ (ρσ (C.L.weight (t.weight τ y))) ν at e
    rw [MulEquiv.apply_symm_apply] at e
    have e' : v ^ latticePairing _ (wK y) ν = v ^ latticePairing _ (ρσ (wK (t.weight τ y))) ν := e
    rw [map_sub, LinearMap.sub_apply]
    exact hv _ (by rw [zpow_sub, e', mul_inv_cancel])
  -- the functional transported to the characters of the torus kills the root span
  let φK : ℚ ⊗[ℤ] characterLattice ((CommGroupScheme.baseChange bF).obj C.p.torus) →ₗ[ℚ] ℝ :=
    φ.comp (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ wK.symm.toLinearMap)
  have hφK : ∀ χ, φK (toRat χ) = φ (ratMap D.X (wK.symm χ)) := fun χ => by
    simp only [φK, LinearMap.comp_apply, toRat_apply,
      TensorProduct.AlgebraTensorModule.lTensor_tmul]
    rfl
  have hspan : ratSpan RK ≤ LinearMap.ker φK := by
    rw [ratSpan, Submodule.span_le]
    rintro _ ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφK, LinearEquiv.symm_apply_apply]
    exact hroot a ha
  let y := (t.weight τ).symm x
  have hy : t.weight τ y = x := (t.weight τ).apply_symm_apply x
  have h0 := hspan (hdiff y)
  rw [LinearMap.mem_ker, map_sub, map_sub, hφK, hφK, LinearEquiv.symm_apply_apply, hy,
    sub_eq_zero] at h0
  change φ (ratMap D.X (wK.symm (ρσ (wK x)))) = _
  rw [← h0, ← hy, ← hfix τ (ratMap D.X y)]
  congr 1

omit [FiniteDimensional ℝ V] in
/-- Evaluation of the transport-fixed central directions of a realized chart on rational
characters is injective. -/
theorem eval_injective (C : Chart R P) (ht : C.Realizes t) :
    Function.Injective (C.eval t e) := by
  have hT : IsTorus C.p.torus.toGrp := LeviHeightProof.isTorus_torus C.p
  have : IsAffine C.p.torus.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  have : Flat (algebraBaseMap F K) := (fieldExtension_fpqc F K).2.1
  have : Surjective (algebraBaseMap F K) := (fieldExtension_fpqc F K).1
  have hinc : IsClosedSubgroup C.p.inclusion :=
    IsClosedSubgroup.of_baseChange_of_isAffine (algebraBaseMap F K) C.p.isMaximalTorus.2.1
  have : LocallyOfFiniteType C.p.torus.toGrp.X.hom := by
    have : IsClosedImmersion C.p.inclusion.hom.hom.left := hinc
    rw [← Over.w C.p.inclusion.hom.hom]
    infer_instance
  obtain ⟨S₀, i, hi⟩ := exists_largestSplitSubtorus C.p.torus
  refine (injective_iff_map_eq_zero (C.eval t e)).mpr ?_
  intro v hv
  have hchar : ∀ χ, e v.val (ratMap D.X (LeviHeight.restrict C.p C.L χ)) = 0 :=
    fun χ => DFunLike.congr_fun hv χ
  have hroot : ∀ a ∈ R, e v.val (ratMap D.X (D.datum.root a)) = 0 :=
    fun a ha => v.2.1 _ ⟨a, ha, rfl⟩
  have hinv := pinned_invariant C ht (e v.val) hroot v.2.2
  have hφ : e v.val = 0 := functional_eq_zero C (Additive.ofMul i) hi (e v.val) hroot hchar
    (fun z hz => eq_zero_of_pinnedInvariant C (Additive.ofMul i) hi (e v.val) hinv z hz)
  apply Subtype.ext
  have h := congrArg e.symm hφ
  rwa [e.symm_apply_apply, LinearEquiv.map_zero] at h

end ChartHeight

/-- For the chart of an inherited datum, evaluation of the transport-fixed central real
directions on rational characters is bijective. -/
theorem chartHeightStatement : ChartHeightStatement.{i,x,y,r,u,w} := by
  intro D I R S k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ N _ _ he _ Y
  exact ⟨ChartHeight.eval_injective Y.C Y.realizes, ChartHeight.eval_surjective he Y⟩

end Langlands.Endoscopy.Weighted.Facet
