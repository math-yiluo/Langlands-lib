import Langlands.Endoscopy.Weighted.FacetKottwitzPairing
import Langlands.Endoscopy.Weighted.FacetChartCoroots
import Langlands.Endoscopy.Weighted.FacetChartDirection
import Langlands.Endoscopy.Weighted.FacetTransportGenerationProof
import Langlands.Endoscopy.LocalDuality.MaximalTorusQuotientProof
import Langlands.Stabilization.TwistedElliptic.CorootExtension

/-! # The fundamental group and rational characters in tame chart coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.ChartHeightImage

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open GroupScheme.AlgebraicFundamentalGroup EquivariantCharacterValueDescent
open Geometry.Building Geometry.Building.Kottwitz
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} (C : Chart R P) {t : Transport R k}

local notation "K" => SeparableClosure F
local notation "U" => UnramifiedClosure F
local notation "Y" => D.X →ₗ[ℤ] ℤ

attribute [local instance] Langlands.Endoscopy.Weighted.Facet.affineBaseChange

/-- Presentation using the torus of the pinning, before conjugation by the chart element. -/
def presentation : Choice F C.G :=
  { chosenChoice F C.G C.redG with
    torus := C.p.torus, inclusion := C.p.inclusion, isMaximal := C.isMaximalTorus_inclusion }

/-- Pair a geometric cocharacter with the weights of the chart. -/
def coordinates : (presentation C).lattice K ≃ₗ[ℤ] (Y) :=
  (cocharacterDualEquiv C.p.toSplitPinning.torus C.p.isSplitTorus).trans C.L.weight.dualMap

theorem coordinates_apply (ν : (presentation C).lattice K) (χ : D.X) :
    coordinates C ν χ = latticePairing _ (C.L.weight χ) ν := rfl

private theorem corootImage :
    (presentation C).corootImage K = C.p.toSplitPinning.rootDatum.corootSpan ℤ :=
  Choice.corootImage_eq_corootSpan C.redG (presentation C)
    (P := C.p.toSplitPinning.rootDatum) C.p.isRootDatum

private theorem coordinates_coroot (j : C.p.toSplitPinning.rootIndex) :
    coordinates C (C.p.toSplitPinning.rootDatum.coroot j) = D.datum.coroot' (C.L.index j) := by
  apply LinearMap.ext
  intro χ
  rw [coordinates_apply, ← C.p.toSplitPinning.isRootDatum.1]
  exact C.L.pairing j χ

/-- Projection from the integral dual to the intrinsic algebraic fundamental group. -/
def toFundamental : (Y) →ₗ[ℤ] fundamentalGroup F C.G K C.redG :=
  (project C.redG (presentation C)).comp (coordinates C).symm.toLinearMap

theorem toFundamental_surjective : Function.Surjective (toFundamental C) := by
  have hc := ((algebraicFundamentalGroupComparison F K C.G C.redG).1
    (presentation C) (chosenChoice F C.G C.redG)).2.2.1
  exact hc.surjective.comp (((presentation C).corootImage K).mkQ_surjective.comp
    (coordinates C).symm.surjective)

theorem toFundamental_ker :
    (toFundamental C).ker = Submodule.span ℤ (D.datum.coroot' '' R) := by
  have hc := ((algebraicFundamentalGroupComparison F K C.G C.redG).1
    (presentation C) (chosenChoice F C.G C.redG)).2.2.1
  have hk : (project C.redG (presentation C)).ker = (presentation C).corootImage K := by
    rw [project, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hc.1)]
    exact Submodule.ker_mkQ _
  rw [toFundamental, LinearMap.ker_comp, hk, Submodule.comap_equiv_eq_map_symm,
    LinearEquiv.symm_symm, corootImage]
  change Submodule.map (coordinates C).toLinearMap
    (Submodule.span ℤ (Set.range C.p.toSplitPinning.rootDatum.coroot)) = _
  rw [Submodule.map_span]
  apply congrArg (Submodule.span ℤ)
  ext z
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨_, (C.L.index j).property, (coordinates_coroot C j).symm⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨j, hj⟩ := C.L.index.surjective ⟨a, ha⟩
    exact ⟨_, Set.mem_range_self j, (coordinates_coroot C j).trans
      (congrArg (fun b : R => D.datum.coroot' b) hj)⟩

variable {C}

/-- Use the specified realizer in the normalizer computation of
`Chart.Realizes.exists_weyl_weight` so that its restriction to inertia is retained. -/
private theorem weyl_of_realizer (ht : C.Realizes t) {τ : TameOperator k} {σ : Gal(K/F)}
    (hσ : τ.RealizedBy B σ) :
    ∃ w ∈ C.p.toSplitPinning.rootDatum.weylGroup, ∀ ψ : D.X,
      C.L.weight (t.weight τ ψ) = w.weightEquiv
        (characterLattice.galoisRepresentation F K C.p.torus σ (C.L.weight ψ)) := by
  have : Infinite F := Langlands.LocalField.infinite_of_isNonarchimedeanLocalField F
  have : Infinite K := Infinite.of_injective (algebraMap F K) (algebraMap F K).injective
  have hn := C.mem_normalizerPoints (C.g⁻¹ * σ • C.g) (ht.conj_torusPoint σ)
    (ht.conj_inv_torusPoint σ)
  let n : normalizerPoints C.p.toSplitPinning.inclusion := ⟨_, hn⟩
  obtain ⟨w, hwW, hw⟩ := C.exists_weyl n
  have hσ' := isNormalizingPoint_normalizingAut C.p.toSplitPinning.inclusion n
  generalize normalizingAut C.p.toSplitPinning.inclusion n = σ' at hw hσ'
  have hb : TransferFactor.basePoints F K C.G n.val = C.g⁻¹ * σ • C.g :=
    MulEquiv.apply_symm_apply _ _
  refine ⟨w, hwW, fun ψ => ?_⟩
  have hψ : C.L.weight ψ = characterLattice.galoisRepresentation F K C.p.torus σ⁻¹
      (σ'.hom ≫ C.L.weight (t.weight τ ψ)) := by
    apply Chart.character_ext C.p.isSplitTorus
    intro h
    obtain ⟨h', eh', ch'⟩ := ht.torus τ σ hσ h
    have ch : σ (Lie.characterValue (C.L.weight ψ) h : K) =
        (Lie.characterValue (C.L.weight (t.weight τ ψ)) h' : K) := ch' ψ
    have e₃ : h' = inverseConjugate F K C.p.torus σ⁻¹ h ≫
        (CommGroupScheme.groupHom σ'.hom).hom.hom := by
      apply C.torusPoint_injective
      rw [← C.conj_normalizing hσ', hb, C.galois_torusPoint σ h]
      unfold Chart.point at eh'
      rw [smul_mul', smul_mul', smul_inv'] at eh'
      calc Lie.affineBaseChangeEquiv F K C.G K (h' ≫ C.p.toSplitPinning.inclusion.hom.hom)
          = C.g⁻¹ * (C.g *
              Lie.affineBaseChangeEquiv F K C.G K (h' ≫ C.p.toSplitPinning.inclusion.hom.hom) *
              C.g⁻¹) * C.g := by group
        _ = C.g⁻¹ * (σ • C.g * σ • Lie.affineBaseChangeEquiv F K C.G K
              (h ≫ C.p.toSplitPinning.inclusion.hom.hom) * (σ • C.g)⁻¹) * C.g := by
            rw [eh']
        _ = (C.g⁻¹ * σ • C.g) * σ • Lie.affineBaseChangeEquiv F K C.G K
              (h ≫ C.p.toSplitPinning.inclusion.hom.hom) * (C.g⁻¹ * σ • C.g)⁻¹ := by
            group
    subst e₃
    apply Units.ext
    apply σ.injective
    rw [ch, ← Lie.characterValue_comp, characterValue_inverseConjugate]
    rfl
  rw [hw, hψ, ← Module.End.mul_apply, ← map_mul,
    mul_inv_cancel, map_one, Module.End.one_apply, Iso.inv_hom_id_assoc]

/-- A realizer acts trivially on the unramified field exactly when its tame
operator has trivial residue automorphism. -/
theorem inertia_iff {τ : TameOperator k} {σ : Gal(K/F)} (hσ : τ.RealizedBy B σ) :
    σ ∈ relativeInertia F U K ↔ τ.gamma = 1 := by
  change σ ∈ (AlgEquiv.restrictNormalHom (LocalGalois.Separable.inertiaFixedField F)).ker ↔ _
  rw [IntermediateField.restrictNormalHom_ker, LocalGalois.Separable.fixingSubgroup_inertiaFixedField,
    ← B.residueAut_eq_one_iff, ((TransportGeneration.realizedBy_iff B τ σ).mp hσ).1]

/-- The action by precomposition on functionals induces the *inverse* Galois
action on the fundamental group. The Weyl correction disappears integrally. -/
theorem toFundamental_action (ht : C.Realizes t) {τ : TameOperator k} {σ : Gal(K/F)}
    (hσ : τ.RealizedBy B σ) (μ₀ : Y) :
    toFundamental C (μ₀.comp (t.weight τ).toLinearMap) =
      fundamentalGroupGalois F C.G K C.redG σ⁻¹ (toFundamental C μ₀) := by
  obtain ⟨w, hw, ha⟩ := weyl_of_realizer ht hσ
  let a := presentation C
  let ν := (coordinates C).symm μ₀
  let ρ := cocharacterLattice.galoisRepresentation F K C.p.torus
  have he : (coordinates C).symm (μ₀.comp (t.weight τ).toLinearMap) =
      ρ σ⁻¹ (w.coweightEquiv ν) := by
    apply (coordinates C).injective
    rw [LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro χ
    change μ₀ (t.weight τ χ) = latticePairing _ (C.L.weight χ)
      (cocharacterLattice.galoisRepresentation F K C.p.torus σ⁻¹ (w.coweightEquiv ν))
    erw [latticePairing_galoisRepresentation_right, inv_inv,
      ← C.p.toSplitPinning.isRootDatum.1, ← RootPairing.Equiv.toLinearMap_weightEquiv,
      ← ha, C.p.toSplitPinning.isRootDatum.1]
    exact (DFunLike.congr_fun ((coordinates C).apply_symm_apply μ₀) _).symm
  have hwν : a.projection K (w.coweightEquiv ν) = a.projection K ν := by
    apply (Submodule.Quotient.eq (a.corootImage K)).mpr
    rw [corootImage]
    exact coweightEquiv_sub_mem_corootSpan _ hw ν
  let b := chosenChoice F C.G C.redG
  have hc := ((algebraicFundamentalGroupComparison F K C.G C.redG).1 a b).2.2.2.1
  change a.comparison K b (a.projection K ((coordinates C).symm _)) =
    b.galoisRepresentation K σ⁻¹ (a.comparison K b (a.projection K ν))
  rw [he, ← hc, ← hwν]
  rfl

/-- Coroot-annihilating characters are fixed by all the Weyl corrections. -/
private theorem weyl_fixed (C : Chart R P) {χ : D.X}
    (hχ : ∀ a ∈ R, D.datum.coroot' a χ = 0)
    {w : C.p.toSplitPinning.rootDatum.Aut} (hw : w ∈ C.p.toSplitPinning.rootDatum.weylGroup) :
    w.weightEquiv (C.L.weight χ) = C.L.weight χ := by
  induction hw using RootPairing.weylGroup.induction with
  | mem j =>
    have h : C.p.toSplitPinning.rootDatum.coroot' j (C.L.weight χ) = 0 :=
      (C.L.pairing j χ).trans (hχ _ (C.L.index j).property)
    rw [RootPairing.Equiv.reflection_weightEquiv, RootPairing.reflection_apply, h,
      zero_smul, sub_zero]
  | one => rfl
  | mul x y _ _ hx hy =>
    change x.weightEquiv (y.weightEquiv (C.L.weight χ)) = _
    rw [hy, hx]

private theorem fixed_iff (ht : C.Realizes t) {χ : D.X}
    (hχ : ∀ a ∈ R, D.datum.coroot' a χ = 0) :
    (∀ τ, t.weight τ χ = χ) ↔
      C.L.weight χ ∈ (characterLattice.galoisRepresentation F K C.p.torus).invariants := by
  constructor
  · intro h σ
    obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B σ
    obtain ⟨w, hw, he⟩ := weyl_of_realizer ht hτ
    apply w.weightEquiv.injective
    rw [← he, h, weyl_fixed C hχ hw]
  · intro h τ
    obtain ⟨σ, hσ⟩ := WeightImage.exists_realizer B τ
    obtain ⟨w, hw, he⟩ := weyl_of_realizer ht hσ
    apply C.L.weight.injective
    rw [he, h σ, weyl_fixed C hχ hw]

theorem fixed_restrict (ht : C.Realizes t) (χ : rationalCharacters C.G) :
    ∀ τ, t.weight τ (LeviHeight.restrict C.p C.L χ) = LeviHeight.restrict C.p C.L χ := by
  apply (fixed_iff ht (χ := LeviHeight.restrict C.p C.L χ)
    (fun _ ha => LeviHeight.restrict_coroot C.p C.L χ ha)).mpr
  rw [LeviHeightProof.weight_restrict]
  exact fun σ => characterLattice.galoisRepresentation_baseChange F K C.p.torus σ _

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A character killing the coroot image extends over the group. This uses
the split preimage torus over a separable closure in either characteristic. -/
private theorem extend_character {G : GroupScheme (Spec (CommRingCat.of F))}
    (a : Choice F G) (ψ : characterLattice a.torus)
    (hψ : a.corootImage K ≤ (latticePairing _
      (characterLattice.baseChange (algebraBaseMap F K) a.torus ψ)).ker) :
    ∃ χ : rationalCharacters G, characterRestrict a.inclusion χ = ψ := by
  change ψ ∈ (characterRestrict a.inclusion).range
  apply Stabilization.TwistedElliptic.MarkedCharacters.mem_range_of_sc_zero a ψ
  let S := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus
  let _ : (latticePairing S).IsPerfPair :=
    CocharacterUniformizer.latticePairing_isPerfPair K S
      (isSplitTorus_baseChange_of_isSepClosure a.scTorus a.scPreimage_isTorus)
  let _ := GaloisCocharacterDescent.faithful_algebraPullback F K
  change (a.scToTorus ≫ ψ : characterLattice a.scTorus) = 0
  apply characterLattice.baseChange_injective (algebraBaseMap F K) _
  apply (LinearMap.IsPerfPair.bijective_left (latticePairing S)).injective
  rw [map_zero, map_zero, characterLattice.baseChange_precomp]
  apply LinearMap.ext
  intro ν
  have h := hψ (show a.corootMap K ν ∈ a.corootImage K from ⟨ν, rfl⟩)
  rw [LinearMap.mem_ker, latticePairing_apply] at h
  rw [LinearMap.zero_apply, latticePairing_apply, ← Category.assoc]
  exact h

/-- Restriction covers the full fixed coroot annihilator integrally. -/
theorem exists_restrict (ht : C.Realizes t) (χ : D.X) (hf : ∀ τ, t.weight τ χ = χ)
    (hχ : ∀ a ∈ R, D.datum.coroot' a χ = 0) :
    ∃ ψ : rationalCharacters C.G, LeviHeight.restrict C.p C.L ψ = χ := by
  have : IsAffineHom C.p.torus.X.hom := ChartHeight.isAffineHom_torus C
  obtain ⟨φ, hφ⟩ := (galoisInvariantLattices F K C.p.torus).1.surjective
    ⟨C.L.weight χ, (fixed_iff ht hχ).mp hf⟩
  have he : characterLattice.baseChange (algebraBaseMap F K) C.p.torus φ = C.L.weight χ :=
    congrArg Subtype.val hφ
  have hk : (presentation C).corootImage K ≤
      (latticePairing _ (characterLattice.baseChange (algebraBaseMap F K) C.p.torus φ)).ker := by
    erw [corootImage, he, ← C.p.toSplitPinning.isRootDatum.1]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact (C.L.pairing j χ).trans (hχ _ (C.L.index j).property)
  obtain ⟨ψ, hψ⟩ := extend_character (presentation C) φ hk
  refine ⟨ψ, C.L.weight.injective ?_⟩
  change characterRestrict C.p.inclusion ψ = φ at hψ
  rw [LeviHeightProof.weight_restrict, hψ, he]

end Langlands.Endoscopy.Weighted.Facet.ChartHeightImage
