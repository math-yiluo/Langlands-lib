import Langlands.GroupScheme.Torus.CocharacterFieldTransport
import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof
import Langlands.GroupScheme.Reductive.TitsKernelIndexData
import Langlands.GroupScheme.Reductive.GaloisPinningBaseChange

/-! # Character restriction to an intermediate largest split torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.GroupScheme

variable {k K E : Type u} [Field k] [Field K] [Field E]
  [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {S : CommGroupScheme (Spec (CommRingCat.of K))}

local notation "b" => algebraBaseMap K E
local notation "BC" => CommGroupScheme.baseChange b
local notation "TK" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k K)) T
local notation "TE" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k E)) T
local notation "SE" => Functor.obj BC S
local notation "e" => torusTowerIso k K E T

/-- Base change of a morphism to the intermediate torus, with target the direct
base change of the original torus. -/
def torusTowerMap (s : S ⟶ TK) : SE ⟶ TE :=
  (BC).map s ≫ (e).inv

theorem torusTowerMap_precomp_towerCharacter (s : S ⟶ TK) (χ : characterLattice TK) :
    torusTowerMap (E := E) s ≫
        (characterTowerEquiv k K E T).symm (characterLattice.baseChange b TK χ) =
      characterLattice.baseChange b S (s ≫ χ) := by
  rw [characterTowerEquiv_symm_apply, characterLattice.baseChange_precomp, torusTowerMap,
    Category.assoc, Iso.inv_hom_id_assoc]

private theorem cocharacter_congr_comp_torusTowerMap (s : S ⟶ TK)
    (ν : cocharacterLattice SE) :
    cocharacterLattice.congr (e) (ν ≫ torusTowerMap (E := E) s) =
      ν ≫ (BC).map s := by
  change (ν ≫ (BC).map s ≫ (e).inv) ≫ (e).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable [IsGalois K E] [IsAffineHom T.X.hom]

private instance affineIntermediate : IsAffineHom (TK).X.hom := by
  change IsAffineHom (Limits.pullback.snd T.X.hom (algebraBaseMap k K))
  infer_instance

/-- The extended intermediate largest split torus maps onto the cocharacters
of the split upper torus that are fixed over the intermediate field. -/
theorem IsLargestSplitSubtorus.exists_cocharacter_comp_torusTowerMap_iff
    {s : S ⟶ TK} (hs : IsLargestSplitSubtorus (CommGroupScheme.groupHom s))
    (hT : IsSplitTorus (TE).toGrp) (ν : cocharacterLattice TE) :
    (∃ η : cocharacterLattice SE, η ≫ torusTowerMap (E := E) s = ν) ↔
      ∀ τ : E ≃ₐ[K] E,
        cocharacterLattice.galoisRepresentation k E T (τ.restrictScalars k) ν = ν := by
  have hact (τ : E ≃ₐ[K] E) :
      cocharacterLattice.congr (e)
          (cocharacterLattice.galoisRepresentation k E T (τ.restrictScalars k) ν) =
        cocharacterLattice.galoisRepresentation K E TK τ (cocharacterLattice.congr (e) ν) :=
    cocharacterLattice.galoisRepresentation_scalarExtension k K E T hT τ ν
  constructor
  · rintro ⟨η, hη⟩ τ
    have hS : IsSplitTorus S.toGrp := hs.1.1
    obtain ⟨η₀, rfl⟩ := (hS.cocharacterLattice_baseChange_bijective b S).surjective η
    apply (cocharacterLattice.congr (e)).injective
    rw [hact, ← hη, cocharacter_congr_comp_torusTowerMap,
      ← cocharacterLattice.baseChange_comp, cocharacterLattice.galoisRepresentation_baseChange]
  · intro hν
    have hν' (τ : E ≃ₐ[K] E) :
        cocharacterLattice.galoisRepresentation K E TK τ (cocharacterLattice.congr (e) ν) =
          cocharacterLattice.congr (e) ν := by
      rw [← hact τ, hν τ]
    obtain ⟨ν₀, hν₀⟩ :=
      (galoisInvariantLattices K E TK).2.surjective ⟨cocharacterLattice.congr (e) ν, hν'⟩
    have hν₀' : cocharacterLattice.baseChange b TK ν₀ = cocharacterLattice.congr (e) ν :=
      congrArg Subtype.val hν₀
    obtain ⟨η₀, hη₀, _⟩ := hs.2 (Gm (Spec (CommRingCat.of K)))
      (CommGroupScheme.groupHom ν₀) isSplitTorus_gm
    let η : cocharacterLattice S := Additive.ofMul η₀
    have hη : η ≫ s = ν₀ := hη₀
    refine ⟨cocharacterLattice.baseChange b S η, (cocharacterLattice.congr (e)).injective ?_⟩
    rw [cocharacter_congr_comp_torusTowerMap, ← cocharacterLattice.baseChange_comp, hη, hν₀']

variable [Normal k K]

omit [IsGalois K E] [IsAffineHom T.X.hom] in
private theorem cocharacter_galois_fixed_over_intermediate
    (ν : cocharacterLattice TE)
    (hν : ∀ τ : E ≃ₐ[K] E,
      cocharacterLattice.galoisRepresentation k E T (τ.restrictScalars k) ν = ν)
    (σ : E ≃ₐ[k] E) (τ : E ≃ₐ[K] E) :
    cocharacterLattice.galoisRepresentation k E T (τ.restrictScalars k)
      (cocharacterLattice.galoisRepresentation k E T σ ν) =
        cocharacterLattice.galoisRepresentation k E T σ ν := by
  let τ' : E ≃ₐ[K] E :=
    { toRingEquiv := (σ⁻¹ * τ.restrictScalars k * σ).toRingEquiv
      commutes' := fun x => by
        change σ⁻¹ (τ (σ (algebraMap K E x))) = algebraMap K E x
        rw [← AlgEquiv.restrictNormal_commutes σ K, τ.commutes]
        rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.coe_inv, AlgEquiv.symm_apply_apply] }
  have hτ' : τ'.restrictScalars k = σ⁻¹ * τ.restrictScalars k * σ :=
    AlgEquiv.ext fun _ => rfl
  have h := hν τ'
  rw [hτ', map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply] at h
  have hh := congrArg (cocharacterLattice.galoisRepresentation k E T σ) h
  simpa only [Representation.self_inv_apply] using hh

/-- Coefficient conjugation preserves equality after restriction to the largest
split torus over a normal intermediate field. -/
theorem IsLargestSplitSubtorus.torusTowerMap_precomp_galois_eq
    {s : S ⟶ TK} (hs : IsLargestSplitSubtorus (CommGroupScheme.groupHom s))
    (hT : IsSplitTorus (TE).toGrp) (σ : E ≃ₐ[k] E) (χ ψ : characterLattice TE)
    (h : torusTowerMap (E := E) s ≫ χ = torusTowerMap (E := E) s ≫ ψ) :
    torusTowerMap (E := E) s ≫ characterLattice.galoisRepresentation k E T σ χ =
      torusTowerMap (E := E) s ≫ characterLattice.galoisRepresentation k E T σ ψ := by
  have hS := hs.1.1.baseChange b
  apply hS.isPerfPair_latticePairing.bijective_left.injective
  ext η
  change latticePairing SE (_ ≫ _) η = latticePairing SE (_ ≫ _) η
  rw [latticePairing_precomp, latticePairing_precomp]
  let ν : cocharacterLattice TE := η ≫ torusTowerMap (E := E) s
  have hν := (hs.exists_cocharacter_comp_torusTowerMap_iff hT ν).mp ⟨η, rfl⟩
  obtain ⟨η', hη'⟩ := (hs.exists_cocharacter_comp_torusTowerMap_iff hT
    (cocharacterLattice.galoisRepresentation k E T σ⁻¹ ν)).mpr
      (cocharacter_galois_fixed_over_intermediate ν hν σ⁻¹)
  have hpair := congrArg (fun c => latticePairing SE c η') h
  rw [latticePairing_precomp, latticePairing_precomp, hη',
    latticePairing_galoisRepresentation_right, latticePairing_galoisRepresentation_right,
    inv_inv] at hpair
  exact hpair

end Langlands.GroupScheme
