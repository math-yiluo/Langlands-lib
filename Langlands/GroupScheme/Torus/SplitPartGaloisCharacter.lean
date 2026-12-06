import Langlands.GroupScheme.Torus.SplitPartTowerCharacter
import Langlands.GroupScheme.Torus.CharacterTraceRestriction
import Langlands.GroupScheme.Rational.SplitTorusCharacterRestriction

/-! # Conjugating characters of an intermediate split part -/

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
  [Normal k K]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {S : CommGroupScheme (Spec (CommRingCat.of K))}

local notation "b" => algebraBaseMap K E
local notation "BC" => CommGroupScheme.baseChange b
local notation "TK" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k K)) T
local notation "TE" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k E)) T
local notation "SE" => Functor.obj BC S
local notation "e" => torusTowerIso k K E T
local notation "aE" => characterLattice.baseChange b S
local notation "cE" c:arg => LinearEquiv.symm (characterTowerEquiv k K E T)
  (characterLattice.baseChange b TK c)
local notation "act" => characterLattice.galoisRepresentation k E T

/-- Extending an intermediate character to the direct base change commutes
with compatible coefficient automorphisms. -/
theorem characterLattice.towerExtension_restrictNormal
    (σ : E ≃ₐ[k] E) (c : characterLattice TK) :
    cE (characterLattice.galoisRepresentation k K T (σ.restrictNormal K) c) =
      act σ (cE c) := by
  have hcomm : b ≫ galoisBaseMap k K (σ.restrictNormal K) = galoisBaseMap k E σ ≫ b := by
    change Spec.map (CommRingCat.ofHom (algebraMap K E)) ≫
      Spec.map (CommRingCat.ofHom (σ.restrictNormal K).toRingHom) =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap K E))
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x => σ.restrictNormal_commutes K x
  exact StarActionFiniteStage.towerCharacterOf_transport (algebraBaseMap k K) b T
    (algebraBaseMap k E) (algebraBaseMap_comp_algebraBaseMap k K E)
    (galoisBaseMap k K (σ.restrictNormal K)) (galoisBaseMap_over k K (σ.restrictNormal K))
    (galoisBaseMap k E σ) (galoisBaseMap_over k E σ) hcomm c

variable [IsGalois K E] [Fintype (E ≃ₐ[K] E)] [IsAffineHom T.X.hom]

private instance affineIntermediate : IsAffineHom (TK).X.hom := by
  change IsAffineHom (Limits.pullback.snd T.X.hom (algebraBaseMap k K))
  infer_instance

/-- Conjugate a character of the largest split subtorus by lifting it to the
split upper torus. The paired characters have the same restriction multipliers
for corresponding upper characters. A single intermediate character and its
conjugate witness a common positive multiple of the pair. -/
theorem IsLargestSplitSubtorus.exists_galois_character_pair
    {s : S ⟶ TK} (hs : IsLargestSplitSubtorus (CommGroupScheme.groupHom s))
    (hT : IsSplitTorus (TE).toGrp) (σ : E ≃ₐ[k] E) (a : characterLattice S) :
    ∃ a' : characterLattice S,
      (∀ (χ : characterLattice TE) (m : ℕ),
        torusTowerMap (E := E) s ≫ χ = m • aE a ↔
          torusTowerMap (E := E) s ≫ act σ χ = m • aE a') ∧
      (a ≠ 0 ↔ a' ≠ 0) ∧
      ∃ (c : characterLattice TK) (n : ℕ), 0 < n ∧
        s ≫ c = n • a ∧
        s ≫ characterLattice.galoisRepresentation k K T (σ.restrictNormal K) c = n • a' := by
  let f := torusTowerMap (E := E) s
  have hS : IsSplitTorus S.toGrp := hs.1.1
  have hSE : IsSplitTorus (SE).toGrp := hS.baseChange b
  let : IsClosedImmersion ((GroupScheme.baseChange b).map
      (CommGroupScheme.groupHom s)).hom.hom.left :=
    hs.1.2.baseChange b
  let eGrp : (TE).toGrp ≅ ((BC).obj TK).toGrp :=
    { hom := CommGroupScheme.groupHom (e).hom
      inv := CommGroupScheme.groupHom (e).inv
      hom_inv_id := congrArg Additive.toMul (e).hom_inv_id
      inv_hom_id := congrArg Additive.toMul (e).inv_hom_id }
  let : IsIso (CommGroupScheme.groupHom (e).inv).hom.hom.left :=
    ((Grp.forget _ ⋙ Over.forget _).mapIso eGrp).isIso_inv
  let : Mono (CommGroupScheme.groupHom f).hom.hom.left := by
    change Mono (((GroupScheme.baseChange b).map
      (CommGroupScheme.groupHom s)).hom.hom.left ≫ (CommGroupScheme.groupHom (e).inv).hom.hom.left)
    infer_instance
  obtain ⟨χ₀, hχ⟩ := hSE.characterRestrict_surjective_of_mono hT
    (CommGroupScheme.groupHom f) (aE a)
  have hχ₀ : f ≫ χ₀ = aE a := hχ
  have hbij := hS.characterLattice_baseChange_bijective b S
  obtain ⟨a', ha'⟩ := hbij.surjective (f ≫ act σ χ₀)
  have hconj (χ ψ : characterLattice TE) : f ≫ χ = f ≫ ψ ↔
      f ≫ act σ χ = f ≫ act σ ψ := by
    refine ⟨hs.torusTowerMap_precomp_galois_eq hT σ χ ψ, fun h => ?_⟩
    simpa only [Representation.inv_self_apply] using
      hs.torusTowerMap_precomp_galois_eq hT σ⁻¹ (act σ χ) (act σ ψ) h
  have hmul (χ : characterLattice TE) (m : ℕ) :
      f ≫ χ = m • aE a ↔ f ≫ act σ χ = m • aE a' := by
    rw [← hχ₀, ha']
    change (characterLattice.precompose f) χ = m • (characterLattice.precompose f) χ₀ ↔
      (characterLattice.precompose f) (act σ χ) =
        m • (characterLattice.precompose f) (act σ χ₀)
    rw [← map_nsmul, ← map_nsmul, ← map_nsmul]
    exact hconj χ (m • χ₀)
  refine ⟨a', hmul, ?_, ?_⟩
  · have hzero := hmul 0 1
    change (characterLattice.precompose f) 0 = 1 • aE a ↔
      (characterLattice.precompose f) (act σ 0) = 1 • aE a' at hzero
    simp only [one_nsmul, map_zero] at hzero
    have hiff (x : characterLattice S) : aE x = 0 ↔ x = 0 := by
      rw [← map_zero aE, hbij.injective.eq_iff]
    exact not_congr ((hiff a).symm.trans (eq_comm.trans (hzero.trans (eq_comm.trans (hiff a')))))
  · let ψ := characterTowerEquiv k K E T χ₀
    have hψ : (BC).map s ≫ ψ = aE a := by
      simpa only [ψ, characterTowerEquiv_apply, f, torusTowerMap, Category.assoc] using hχ₀
    obtain ⟨c, _, hc⟩ := characterLattice.exists_orbitSum_restrict s hS ψ a hψ
    let n := Fintype.card (E ≃ₐ[K] E)
    refine ⟨c, n, Fintype.card_pos, hc, hbij.injective ?_⟩
    have hcE : f ≫ cE c = n • aE a := by
      rw [torusTowerMap_precomp_towerCharacter, hc, map_nsmul]
    rw [map_nsmul, ← torusTowerMap_precomp_towerCharacter,
      characterLattice.towerExtension_restrictNormal]
    exact (hmul (cE c) n).mp hcE

end Langlands.GroupScheme
