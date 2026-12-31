import Langlands.Stabilization.Local.WeightedPadic.IntertwiningBound
import Langlands.Representation.Unitary.AdmissibleOrthogonalComplementProof
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Smooth.Admissibility.EmbeddingProof

/-! # Injectivity at every regular unitary parameter -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Stabilization.Local.WeightedPadic.StandardChart
open Plancherel
open Aubert.General Aubert.General.RepresentedParabolic Induction
open CompactInduction
open Plancherel.StandardIntertwining
open Plancherel Plancherel.DynamicOppositeStandardIntertwining
open Plancherel.DynamicCommonLeviComposition Plancherel.DynamicCommonLeviCompact
open Plancherel.DynamicCommonLeviContinuation Plancherel.ActualCommonLeviTensor
open Plancherel.ActualCommonLeviCompactTensor Plancherel.ActualCommonLeviV3
open Plancherel.DynamicCommonLeviPresentationComparison Plancherel.UnramifiedOperatorFamily

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2 dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup centralizerClosedImmersion centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel leviLocallyCompact parabolicLocallyCompact

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option quotPrecheck false
universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (hG : IsConnectedReductive G)
  (A : SmoothRep.{0,u,v} ℂ (levi χ))
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (hψK : ∀ g : rationalPoints G, ∃ p : parabolic ψ, ∃ k : K, g = p.val * k.val)
  (ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
  (hψ'K : ∀ g : rationalPoints G, ∃ p : parabolic ψ', ∃ k : K, g = p.val * k.val)
  (p : ContinuedPair χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A)

local notation "Xu" => unitaryUnramifiedCharacters (normCharacters χ)
local notation "Rχ" => unramifiedRegularFunctions (normCharacters χ)
local notation "d₀" => commonDecomposition χ ψ hψ
local notation "d₁" => commonDecomposition χ ψ' hψ'
local notation "U₀" => radical_isClosed ψ
local notation "U₁" => radical_isClosed ψ'

private theorem separates {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (co : ∀ K : OpenSubgroup H, ∃ L : OpenSubgroup H, IsCompact (L : Set H) ∧ L ≤ K)
    (V : SmoothRep.{0,u,v} ℂ H) (ha : V.IsAdmissible) (hf : V.HasFiniteLength)
    (hu : IsUnitarizable V.representation) (v : V) (hv : v ≠ 0) :
    ∃ W : SmoothRep.{0,u,v} ℂ H, W.IsIrreducible ∧ W.IsAdmissible ∧ IsUnitarizable W.representation ∧
      ∃ T : V.representation.IntertwiningMap W.representation, T v ≠ 0 := by
  have : IsArtinian (MonoidAlgebra ℂ H) V.representation.asModule :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hf).2
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := V.representation)
  have : IsAtomic (Subrepresentation V.representation) := e.isAtomic_iff.mpr inferInstance
  let D := e.symm (Submodule.span (MonoidAlgebra ℂ H) {V.representation.asModuleEquiv.symm v})
  have hD (Y : Subrepresentation V.representation) : D ≤ Y ↔ v ∈ Y.toSubmodule := by
    unfold D
    rw [OrderIso.symm_apply_le, Submodule.span_singleton_le_iff_mem]
    rfl
  have hd : D ≠ ⊥ := fun he => hv ((Submodule.mem_bot ℂ).mp ((hD ⊥).mp he.le))
  obtain ⟨S,hS,hSD⟩ := (eq_bot_or_exists_atom_le D).resolve_left hd
  let W := SmoothRep.subrepresentation V S
  let i := SmoothRep.hom (SmoothRep.subtype V S)
  have hi := SmoothRep.subtype_injective V S
  refine ⟨W,FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom S hS,
    isAdmissible_of_injective i hi ha,hu.of_injective i hi,?_⟩
  obtain ⟨Y,_,hY,hcompl⟩ := admissibleUnitaryOrthogonalComplement H co V V.representation ha hu.some
    S.toSubmodule (fun g _ h => S.apply_mem_toSubmodule g h)
  let T : V.representation.IntertwiningMap W.representation := {
    toLinearMap := S.toSubmodule.projectionOnto Y hcompl
    isIntertwining' := by
      intro g
      apply LinearMap.ext
      intro x
      obtain ⟨s,hs,y,hy,rfl⟩ := Submodule.mem_sup.mp
        (show x ∈ S.toSubmodule ⊔ Y from hcompl.sup_eq_top.symm ▸ Submodule.mem_top)
      change ((S.toSubmodule.projectionOnto Y hcompl (V.representation g (s+y))) : S.toSubmodule) =
        W.representation g (S.toSubmodule.projectionOnto Y hcompl (s+y))
      rw [map_add,map_add,map_add (S.toSubmodule.projectionOnto Y hcompl),
        (Submodule.projectionOnto_apply_eq_zero_iff hcompl).mpr (hY g y hy),
        (Submodule.projectionOnto_apply_eq_zero_iff hcompl).mpr hy,add_zero,add_zero]
      exact (Submodule.projectionOnto_apply_left hcompl ⟨_,S.apply_mem_toSubmodule g hs⟩).trans
        (congrArg (W.representation g) (Submodule.projectionOnto_apply_left hcompl ⟨s,hs⟩)).symm }
  refine ⟨T,fun h => ?_⟩
  let Z : Subrepresentation V.representation := ⟨Y, fun g _ hy => hY g _ hy⟩
  have hle : S ≤ Z := hSD.trans ((hD Z).mpr ((Submodule.projectionOnto_apply_eq_zero_iff hcompl).mp h))
  apply hS.1
  have hbot := hcompl.disjoint.eq_bot_of_le (show S.toSubmodule ≤ Y from hle)
  exact le_bot_iff.mp (show S ≤ ⊥ from hbot.le)

variable {B : SmoothRep.{0,u,v} ℂ (levi χ)}
  (q : ContinuedPair χ hG K hK ψ hψ hψK ψ' hψ' hψ'K B)
  (T : A.representation.IntertwiningMap B.representation)

private def compactMap : CompactInductionPicture d₀ K A →ₗ[ℂ] CompactInductionPicture d₀ K B :=
  (smoothInducedMap (parabolic ψ |>.comap K.toSubgroup.subtype)
    (τ := compactPictureInducingRepresentation d₀ K B)
    (σ := compactPictureInducingRepresentation d₀ K A) {
      toLinearMap := T.toLinearMap
      isIntertwining' := fun x => T.isIntertwining' ((d₀).projection
        (K.toSubgroup.subtype.subgroupComap (parabolic ψ) x)) }).toLinearMap

local notation "T₀" => compactMap χ A K ψ hψ T
local notation "T₁" => compactMap χ A K ψ' hψ' T
local notation "Xχ" => unramifiedCharacters (normCharacters χ)

private def twistedMap (z : Xχ) :
    (twistObject χ z A).representation.IntertwiningMap (twistObject χ z B).representation :=
  twistIntertwining (parameterTransport χ z).val.toMonoidHom T

private theorem map_restrict (z : Xχ)
    (g : UnramifiedLeviInduction d₀ U₀ (leviNormCharacters χ) (parameterTransport χ z) A) :
    T₀ (compactEquiv χ hG K hK ψ hψ hψK z A g) = compactEquiv χ hG K hK ψ hψ hψK z B
      (inducedMap d₀ U₀ (twistedMap χ A T z) g) := by
  apply Subtype.ext
  apply Subtype.ext
  funext k
  rfl

private theorem map_pair (z : Xχ) (hz : z ∈ p.region) (hz' : z ∈ q.region)
    (g : UnramifiedLeviInduction d₀ U₀ (leviNormCharacters χ) (parameterTransport χ z) A) :
    inducedMap d₁ U₁ (twistedMap χ A T z) (pairFamily χ K hK ψ hψ ψ' hψ' p.modulus A
      ⟨z,p.converges hz⟩ g) = pairFamily χ K hK ψ hψ ψ' hψ' q.modulus B
      ⟨z,q.converges hz'⟩ (inducedMap d₀ U₀ (twistedMap χ A T z) g) := by
  have ht := fullSourceIntertwiner_natural d₀ U₀ d₁ U₁ (pairQuotientMeasure K hK ψ ψ')
    (radicalHaar ψ' K hK) (pairIntersectionHaar K hK ψ ψ') (pairQuotientMeasure_isCompatible K hK ψ ψ')
    (levi_isClosed χ) p.modulus (p.converges hz) (q.converges hz') (twistedMap χ A T z)
  exact congrArg (fun J => J g) ht.symm

private theorem compact_map_square (z : Xχ) (hz : z ∈ p.region) (hz' : z ∈ q.region)
    (f : CompactInductionPicture d₀ K A) :
    T₁ (restrictedCompactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K p.modulus A p.region p.converges
      ⟨z,hz⟩ f) = restrictedCompactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K q.modulus B q.region
        q.converges ⟨z,hz'⟩ (T₀ f) := by
  let t := twistedMap χ A T z
  let a := compactEquiv χ hG K hK ψ hψ hψK z A
  let b := compactEquiv χ hG K hK ψ hψ hψK z B
  let b' := compactEquiv χ hG K hK ψ' hψ' hψ'K z B
  have hs : b.symm (T₀ f) = inducedMap d₀ U₀ t (a.symm f) := by
    apply b.injective
    rw [b.apply_symm_apply]
    rw [← map_restrict χ hG A K hK ψ hψ hψK T z, a.apply_symm_apply]
  change T₁ (compactEquiv χ hG K hK ψ' hψ' hψ'K z A (pairFamily χ K hK ψ hψ ψ' hψ' p.modulus A
    ⟨z,p.converges hz⟩ (a.symm f))) = b' (pairFamily χ K hK ψ hψ ψ' hψ' q.modulus B
      ⟨z,q.converges hz'⟩ (b.symm (T₀ f)))
  rw [hs, map_restrict χ hG A K hK ψ' hψ' hψ'K T z]
  exact congrArg b' (map_pair χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K p q T z hz hz' _)

private theorem map_cross (he : q.region = p.region) (f : CompactInductionPicture d₀ K A) (w : Xχ) :
    q.presentation.denominator.val w • T₁ (p.presentation.numerator w f) =
      p.presentation.denominator.val w • q.presentation.numerator w (T₀ f) := by
  have h := rationalUnramifiedPolynomial_eq_zero_of_isOpen (parameterScheme χ)
    (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ)
    (parameterScheme_isConnectedReductive χ hG) p.isOpen_region p.nonempty_region
    (show p.region ⊆ Set.univ from fun _ _ => Set.mem_univ _)
    _ ((((p.presentation.polynomial f).linearMap T₁).regular_smul q.presentation.denominator).sub
      ((q.presentation.polynomial (T₀ f)).regular_smul p.presentation.denominator))
  apply sub_eq_zero.mp
  apply h _ ⟨w,Set.mem_univ _⟩
  intro z hz
  have hz' : z ∈ q.region := he.symm ▸ hz
  dsimp only
  rw [p.presentation.clears ⟨z,hz⟩,q.presentation.clears ⟨z,hz'⟩,
    LinearMap.smul_apply,LinearMap.smul_apply,map_smul,
    compact_map_square χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K p q T z hz hz' f,smul_comm,sub_self]

private theorem projected_injective (he : q.region = p.region) (hi : B.IsIrreducible)
    (ha : B.IsAdmissible) (b : InvariantPositiveForm B.representation)
    (f : CompactInductionPicture d₀ K A) (w : Xu)
    (hw : unitaryParameter χ w ∈ p.regularRegion)
    (hf : p.presentation.numerator (unitaryParameter χ w) f = 0) : T₀ f = 0 := by
  obtain ⟨a,C,ha',hC⟩ := irreducible_bound χ hG B K hK ψ hψ hψK ψ' hψ' hψ'K q hi ha b
  let M := compactNormModel χ hG B K hK ψ hψ hψK b
  let N := compactNormModel χ hG B K hK ψ' hψ' hψ'K b
  let l (z : Xχ) := ‖p.presentation.denominator.val z‖ * ‖M (T₀ f)‖
  let r (z : Xχ) := C * ‖N (T₁ (p.presentation.numerator z f))‖
  have hl : Continuous l :=
    (continuous_unramifiedRegularFunction _ p.presentation.denominator).norm.mul continuous_const
  have hr : Continuous r := continuous_const.mul (continuous_of_polynomial_univ
    (fun z : Xχ => N (T₁ (p.presentation.numerator z f)))
    (((p.presentation.polynomial f).linearMap T₁).linearMap N.toLinearMap)).norm
  have hunit : Continuous (unitaryParameter χ) := continuous_induced_rng.2 continuous_subtype_val
  have hclosed : IsClosed {z : Xu | l (unitaryParameter χ z) ≤ r (unitaryParameter χ z)} :=
    isClosed_le (hl.comp hunit) (hr.comp hunit)
  have hle : l (unitaryParameter χ w) ≤ r (unitaryParameter χ w) := by
    apply closure_minimal _ hclosed (dense_unitary_regular_nonzero χ hG a ha' w)
    intro y hy
    obtain ⟨hz,hb⟩ := hC y hy
    let z := unitaryParameter χ y
    let u : q.regularRegion := ⟨z,hz⟩
    have hmap : T₁ (p.presentation.numerator z f) =
        p.presentation.denominator.val z • q.presentation.continuedOperator u (T₀ f) := by
      change _ = p.presentation.denominator.val z •
        ((q.presentation.denominator.val z)⁻¹ • q.presentation.numerator z (T₀ f))
      rw [smul_comm,← map_cross χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K p q T he f z,
        inv_smul_smul₀ hz]
    change ‖p.presentation.denominator.val z‖ * ‖M (T₀ f)‖ ≤ C * ‖N (T₁ (p.presentation.numerator z f))‖
    rw [hmap,map_smul,norm_smul,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hb (T₀ f)) (norm_nonneg _)
  dsimp only [l,r] at hle
  rw [hf,LinearMap.map_zero,LinearEquiv.map_zero,norm_zero,mul_zero] at hle
  apply M.injective
  rw [LinearEquiv.map_zero]
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle (norm_pos_iff.mpr hw))

/-- If the inducing data have a common open region of continuation with
their irreducible summands, the numerator is injective on the entire
regular unitary locus. -/
theorem unitary_injective (ha : A.IsAdmissible) (hf : A.HasFiniteLength)
    (hu : IsUnitarizable A.representation)
    (hq : ∀ B : SmoothRep.{0,u,v} ℂ (levi χ), B.IsAdmissible → B.HasFiniteLength →
      IsUnitarizable B.representation →
      ∃ q : ContinuedPair χ hG K hK ψ hψ hψK ψ' hψ' hψ'K B, q.region = p.region)
    (w : Xu) (hw : unitaryParameter χ w ∈ p.regularRegion) :
    Function.Injective (p.presentation.numerator (unitaryParameter χ w)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf0
  apply Subtype.ext
  apply Subtype.ext
  funext k
  change eval _ _ f k = 0
  by_contra hne
  obtain ⟨B,hi,hB,huB,T,hT⟩ := separates (compactOpenCofinal_of_nonarchimedean (levi χ)) A ha hf hu
    (eval _ _ f k) hne
  obtain ⟨q,he⟩ := hq B hB (SmoothRep.hasFiniteLength_of_isIrreducible hi) huB
  have h0 := projected_injective χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K p q T he hi hB huB.some f w hw hf0
  exact hT (congrArg (fun g : CompactInductionPicture d₀ K B => eval _ _ g k) h0)

end Langlands.Stabilization.Local.WeightedPadic.StandardChart
