import Langlands.GroupScheme.Torus.SplitPartCharacterTrace
import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof
import Langlands.GroupScheme.Reductive.GaloisPinningBaseChange
import Langlands.GroupScheme.Rational.SplitTorusCharacterRestriction
import Langlands.GroupScheme.Rational.RootSubgroupRationalNontrivial
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCharacters

/-! # Character restriction to a largest split subtorus in a Galois tower -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped BigOperators CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.defeqAttrib.useBackward true

namespace SplitPartCharacter

variable {k ℓ K : Type u} [Field k] [Field ℓ] [Field K]
  [Algebra k ℓ] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
  [IsGalois k ℓ] [IsGalois k K] [IsGalois ℓ K] [FiniteDimensional ℓ K]
  [Fintype (K ≃ₐ[ℓ] K)]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {S : CommGroupScheme (Spec (CommRingCat.of ℓ))}

local notation "bℓ" => algebraBaseMap k ℓ
local notation "bK" => algebraBaseMap ℓ K
local notation "Tℓ" => Functor.obj (CommGroupScheme.baseChange bℓ) T
local notation "TK" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k K)) T
local notation "TℓK" => Functor.obj (CommGroupScheme.baseChange bK) Tℓ
local notation "SK" => Functor.obj (CommGroupScheme.baseChange bK) S
local notation "χS" => characterLattice.baseChange bK S
local notation "χT" => characterLattice.baseChange bK Tℓ
local notation "e" => characterTowerEquiv k ℓ K T
local notation "ρ" => characterLattice.galoisRepresentation k K T
local notation "ρℓ" => characterLattice.galoisRepresentation k ℓ T

variable (a : S ⟶ (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T)

private def iteratedInclusion : SK ⟶ TℓK := (CommGroupScheme.baseChange bK).map a

local notation "aK" => iteratedInclusion (k := k) (K := K) (T := T) a

/-- The inclusion of the split part over the top field, into the direct base change. -/
def towerInclusion : SK ⟶ TK := by
  let i : TℓK ⟶ TK := (torusTowerIso k ℓ K T).inv
  exact aK ≫ i

local notation "R" => characterLattice.precompose (towerInclusion (k := k) (K := K) (T := T) a)
local notation "N" => Fintype.card (K ≃ₐ[ℓ] K)

omit [IsGalois k ℓ] [IsGalois k K] [IsGalois ℓ K]
  [FiniteDimensional ℓ K] [Fintype (K ≃ₐ[ℓ] K)] in
private theorem restrict_eq_tower (χ : characterLattice TK) :
    R χ = aK ≫ e χ := Category.assoc aK (torusTowerIso k ℓ K T).inv χ

omit [IsGalois k ℓ] [IsGalois k K] [IsGalois ℓ K]
  [FiniteDimensional ℓ K] [Fintype (K ≃ₐ[ℓ] K)] in
/-- Restriction to the split part commutes with the character comparison in the tower. -/
theorem restrict_eq_tower_map (χ : characterLattice TK) :
    R χ = (CommGroupScheme.baseChange bK).map a ≫ e χ :=
  restrict_eq_tower a χ

private theorem restrict_extend (c : characterLattice Tℓ) :
    R ((e).symm (χT c)) = χS (a ≫ c) := by
  rw [restrict_eq_tower, LinearEquiv.apply_symm_apply, characterLattice.baseChange_precomp]
  rfl

omit [IsGalois k K] [IsGalois ℓ K] [FiniteDimensional ℓ K] [Fintype (K ≃ₐ[ℓ] K)] in
private theorem extend_galois (τ : K ≃ₐ[k] K) (c : characterLattice Tℓ) :
    (e).symm (χT (ρℓ (τ.restrictNormal ℓ) c)) = ρ τ ((e).symm (χT c)) := by
  have hcomm : bK ≫ galoisBaseMap k ℓ (τ.restrictNormal ℓ) = galoisBaseMap k K τ ≫ bK := by
    change Spec.map (CommRingCat.ofHom (algebraMap ℓ K)) ≫
      Spec.map (CommRingCat.ofHom (τ.restrictNormal ℓ).toRingHom) =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℓ K))
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f : ℓ →+* K => Spec.map (CommRingCat.ofHom f))
      (RingHom.ext fun x => τ.restrictNormal_commutes ℓ x)
  exact StarActionFiniteStage.towerCharacterOf_transport bℓ bK T (algebraBaseMap k K)
    (algebraBaseMap_comp_algebraBaseMap k ℓ K)
    (galoisBaseMap k ℓ (τ.restrictNormal ℓ)) (galoisBaseMap_over k ℓ (τ.restrictNormal ℓ))
    (galoisBaseMap k K τ) (galoisBaseMap_over k K τ) hcomm c

private theorem restrict_relative_galois (hS : IsSplitTorus S.toGrp)
    (σ : K ≃ₐ[ℓ] K) (χ : characterLattice TK) :
    R (ρ (σ.restrictScalars k) χ) = R χ := by
  rw [restrict_eq_tower, restrict_eq_tower, characterTowerEquiv_galoisRepresentation]
  obtain ⟨b, hb⟩ := (hS.characterLattice_baseChange_bijective bK S).surjective
      (aK ≫ e χ)
  unfold iteratedInclusion at *
  rw [← characterLattice.galoisRepresentation_precompose, ← hb,
    characterLattice.galoisRepresentation_baseChange]

private abbrev relativeTrace (χ : characterLattice TK) : characterLattice TK :=
  ∑ σ : K ≃ₐ[ℓ] K, ρ (σ.restrictScalars k) χ

local notation "Tr" => relativeTrace (ℓ := ℓ)

private theorem restrict_trace (hS : IsSplitTorus S.toGrp) (χ : characterLattice TK) :
    R (Tr χ) = N • R χ := by
  simp only [relativeTrace, map_sum, restrict_relative_galois a hS,
    Finset.sum_const, Finset.card_univ]

omit [IsGalois k ℓ] [IsGalois k K] [IsGalois ℓ K] [FiniteDimensional ℓ K] in
private theorem transport_trace (χ : characterLattice TK) :
    e (Tr χ) = CharacterAveraging.galoisOrbitSum ℓ K Tℓ (e χ) := by
  simp only [relativeTrace, map_sum, characterTowerEquiv_galoisRepresentation,
    CharacterAveraging.galoisOrbitSum, CocharacterAveraging.orbitSum]

/-- Conjugation by an automorphism over `k` normalizes the automorphisms over `ℓ`. -/
private def conjugateRelative (τ : K ≃ₐ[k] K) (σ : K ≃ₐ[ℓ] K) : K ≃ₐ[ℓ] K :=
  AlgEquiv.ofRingEquiv (f := (τ⁻¹ * σ.restrictScalars k * τ).toRingEquiv) fun x => by
    change τ.symm (σ (τ (algebraMap ℓ K x))) = algebraMap ℓ K x
    rw [← τ.restrictNormal_commutes ℓ x, σ.commutes, τ.restrictNormal_commutes,
      AlgEquiv.symm_apply_apply]

omit [IsGalois k K] [IsGalois ℓ K] [FiniteDimensional ℓ K] [Fintype (K ≃ₐ[ℓ] K)] in
private theorem conjugateRelative_restrict (τ : K ≃ₐ[k] K) (σ : K ≃ₐ[ℓ] K) :
    (conjugateRelative τ σ).restrictScalars k = τ⁻¹ * σ.restrictScalars k * τ :=
  AlgEquiv.ext fun _ => rfl

private theorem trace_galois (τ : K ≃ₐ[k] K) (χ : characterLattice TK) :
    Tr (ρ τ χ) = ρ τ (Tr χ) := by
  have hinj : Function.Injective (conjugateRelative (ℓ := ℓ) τ) := by
    intro σ σ' h
    have he := congrArg (AlgEquiv.restrictScalars k) h
    rw [conjugateRelative_restrict, conjugateRelative_restrict,
      mul_left_inj, mul_right_inj] at he
    exact AlgEquiv.restrictScalarsHom_injective k he
  let eτ := Equiv.ofBijective _ ⟨hinj, Finite.surjective_of_injective hinj⟩
  simp only [relativeTrace, map_sum]
  refine Fintype.sum_equiv eτ _ _ fun σ => ?_
  change ρ (σ.restrictScalars k) (ρ τ χ) =
    ρ τ (ρ ((conjugateRelative τ σ).restrictScalars k) χ)
  rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
    conjugateRelative_restrict]
  congr 2
  group

private theorem nsmul_cancel {F : Type u} [Field F]
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (hA : IsSplitTorus A.toGrp)
    {n : ℕ} (hn : 0 < n) {x y : characterLattice A} (h : n • x = n • y) : x = y := by
  by_contra hne
  have hzero : n • (x - y) = 0 • (x - y) := by
    rw [nsmul_sub, h, sub_self, zero_smul]
  exact hn.ne' (hA.nsmul_character_injective (sub_ne_zero.mpr hne) hzero)

variable (ha : IsLargestSplitSubtorus (CommGroupScheme.groupHom a))

include ha

private theorem restrict_galois_congr [IsAffineHom (Tℓ).X.hom] [LocallyOfFiniteType (Tℓ).X.hom]
    (hT : IsTorus (Tℓ).toGrp) (τ : K ≃ₐ[k] K) {χ ψ : characterLattice TK}
    (h : R χ = R ψ) : R (ρ τ χ) = R (ρ τ ψ) := by
  have hzero : aK ≫ e (χ - ψ) = 0 := by
    rw [← restrict_eq_tower, map_sub, h, sub_self]
  have ht := ha.galoisOrbitSum_character_eq_zero K hT (e (χ - ψ)) hzero
  rw [← transport_trace, ← map_zero e] at ht
  have htrace : Tr (χ - ψ) = 0 := (e).injective ht
  have hr := restrict_trace a ha.1.1 (ρ τ (χ - ψ))
  rw [trace_galois, htrace, map_zero, map_zero] at hr
  apply nsmul_cancel (ha.1.1.baseChange bK) (n := N) Fintype.card_pos
  exact sub_eq_zero.mp (by simpa only [map_sub, nsmul_sub] using hr.symm)

/-- The two positive-multiple tests determine the transport of every upper character
on the corresponding ray. The multiplier of the upper character is preserved. -/
theorem restrict_galois_of_nsmul [IsAffineHom (Tℓ).X.hom] [LocallyOfFiniteType (Tℓ).X.hom]
    (hT : IsTorus (Tℓ).toGrp) (τ : K ≃ₐ[k] K)
    {c : characterLattice Tℓ} {n : ℕ} {b b' : characterLattice S}
    (hn : 0 < n) (hb : a ≫ c = n • b) (hb' : a ≫ ρℓ (τ.restrictNormal ℓ) c = n • b')
    (χ : characterLattice TK) (m : ℕ) (hχ : R χ = m • χS b) :
    R (ρ τ χ) = m • χS b' := by
  have h : R (n • χ) = R (m • (e).symm (χT c)) := by
    rw [map_nsmul, map_nsmul, restrict_extend, hb, map_nsmul, hχ, smul_comm]
  have ht := restrict_galois_congr a ha hT τ h
  simp only [map_nsmul, ← extend_galois, restrict_extend, hb', smul_comm m n] at ht
  exact nsmul_cancel (ha.1.1.baseChange bK) hn ht

/-- Every character of the largest split subtorus has a positive multiple that
comes from the intermediate torus, with the same multiplier for all coefficient translates. -/
theorem exists_galois_restriction_multiple [IsAffineHom (Tℓ).X.hom]
    (hT : IsSplitTorus (TK).toGrp) (b : characterLattice S) :
    ∃ (c : characterLattice Tℓ) (n : ℕ), 0 < n ∧ a ≫ c = n • b ∧
      ∀ τ : K ≃ₐ[k] K, ∃ b' : characterLattice S, a ≫ ρℓ (τ.restrictNormal ℓ) c = n • b' := by
  have hS := ha.1.1
  have hTK : IsSplitTorus (TℓK).toGrp :=
    IsSplitTorus.of_iso (CommGroupScheme.groupIso (torusTowerIso k ℓ K T).symm) hT
  let : IsClosedImmersion (CommGroupScheme.groupHom aK).hom.hom.left :=
    ha.1.2.baseChange bK
  have hmono : Mono (CommGroupScheme.groupHom aK).hom.hom.left :=
    SurjectiveOnStalks.mono_of_injective
      (IsClosedImmersion.isClosedEmbedding (CommGroupScheme.groupHom aK).hom.hom.left).injective
  obtain ⟨ψ, hψ⟩ := @IsSplitTorus.characterRestrict_surjective_of_mono K _
    (SK).toGrp (TℓK).toGrp (hS.baseChange bK) hTK (CommGroupScheme.groupHom aK) hmono (χS b)
  let χ := (e).symm ψ
  have hχ : R χ = χS b := by
    rw [restrict_eq_tower, LinearEquiv.apply_symm_apply]
    exact hψ
  let tr := CharacterAveraging.galoisOrbitSum ℓ K Tℓ ψ
  obtain ⟨c, hc⟩ := (galoisInvariantLattices ℓ K Tℓ).1.surjective
    ⟨tr, CharacterAveraging.galoisOrbitSum_fixed ℓ K Tℓ ψ⟩
  have hc' : (e).symm (χT c) = Tr χ := by
    apply (e).injective
    rw [LinearEquiv.apply_symm_apply, transport_trace, LinearEquiv.apply_symm_apply]
    exact congrArg Subtype.val hc
  refine ⟨c, N, Fintype.card_pos, ?_, ?_⟩
  · apply (hS.characterLattice_baseChange_bijective bK S).injective
    rw [← restrict_extend, hc', restrict_trace a hS, hχ, map_nsmul]
  · intro τ
    obtain ⟨b', hb'⟩ := (hS.characterLattice_baseChange_bijective bK S).surjective (R (ρ τ χ))
    refine ⟨b', (hS.characterLattice_baseChange_bijective bK S).injective ?_⟩
    rw [← restrict_extend, extend_galois, hc', ← trace_galois, restrict_trace a hS, ← hb',
      map_nsmul]

end SplitPartCharacter

end Langlands.GroupScheme
