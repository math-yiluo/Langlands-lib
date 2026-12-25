import Langlands.Endoscopy.Tempered.QuotientLatticeVolumeStatement
import Langlands.Endoscopy.Tempered.LatticeFiberVolumeProof
import Langlands.Endoscopy.Tempered.DualLatticeVolumeProof
import Langlands.HarmonicAnalysis.Bicharacter.CompactOpenDuality

/-! # Annihilators and volumes for a lattice self-dual modulo a subspace -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory Module HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open LinearMap (BilinForm)

namespace QuotientLatticeVolume

private theorem annihilator {F : Type*} [Field F] [TopologicalSpace F]
    {Y : Type*} [AddCommGroup Y] [Module F Y]
    {B : Type*} [AddCommGroup B] [Module F B] [TopologicalSpace B]
    (ψ : UnitaryAdditiveCharacter F) (γ : BilinForm F B) (ω : BilinForm F Y)
    (C : B →ₗ[F] Y) (R : Y →ₗ[F] B) (L : AddSubgroup Y) (K : AddSubgroup B)
    (he : IsSelfDualBicharacter (pairingCharacter ψ γ)) (hRC : Function.LeftInverse R C)
    (hω : ∀ b y, ω (C b) y = 0)
    (hL : ∀ y, (∀ z ∈ L, ψ.complex (ω z y) = 1) ↔ ∃ b, y - C b ∈ L) :
    {y | ∀ z ∈ latticeWithFiber C.toAddMonoidHom R.toAddMonoidHom L K,
      ψ.complex ((γ.comp R R + ω) z y) = 1} =
      (latticeWithFiber C.toAddMonoidHom R.toAddMonoidHom L
        (he.annihilator (K : Set B)) : Set Y) := by
  ext y
  rw [Set.mem_ofPred_eq, SetLike.mem_coe, LatticeFiberVolume.mem_iff, he.mem_annihilator]
  change (∀ z ∈ latticeWithFiber C.toAddMonoidHom R.toAddMonoidHom L K,
    ψ.complex (γ (R z) (R y) + ω z y) = 1) ↔
      (∃ b, y - C b ∈ L) ∧ ∀ b ∈ K, ψ.complex (γ b (R y)) = 1
  rw [← hL]
  have hsub (z : Y) (b : B) : ω (z - C b) y = ω z y := by
    rw [map_sub, LinearMap.sub_apply, hω, sub_zero]
  constructor
  · intro h
    constructor
    · intro z hz
      have hp := h (z - C (R z)) (LatticeFiberVolume.mem_iff.mpr
        ⟨⟨-R z, by simpa⟩, by change R (z - C (R z)) ∈ K; rw [map_sub, hRC _, sub_self]; exact K.zero_mem⟩)
      simpa only [map_sub R, hRC _, sub_self, map_zero, LinearMap.zero_apply,
        zero_add, hsub] using hp
    · intro b hb
      have hp := h (C b) (LatticeFiberVolume.mem_iff.mpr
        ⟨⟨b, by simp⟩, by change R (C b) ∈ K; rwa [hRC _]⟩)
      rwa [hRC _, hω, add_zero] at hp
  · rintro ⟨hl,hk⟩ z hz
    obtain ⟨⟨b,hb⟩,ht⟩ := LatticeFiberVolume.mem_iff.mp hz
    have hw := hl (z - C b) hb
    rw [hsub] at hw
    rw [AddChar.map_add_eq_mul, hk (R z) ht, hw, one_mul]

end QuotientLatticeVolume

theorem quotientLatticeVolume : QuotientLatticeVolumeStatement := by
  intro F _ _ _ _ Y _ _ _ _ _ _ _ B _ _ _ _ _ _ _ ψ μ _ ν _ β γ ω C R I _ _ M D L
    hβ nβ hγ nγ hRC hω hD hdet hLo hLc hL
  let : IsFiniteDimensionalOverLocalField F Y := ⟨inferInstance, inferInstance⟩
  let : IsFiniteDimensionalOverLocalField F B := ⟨inferInstance, inferInstance⟩
  let := IsModuleTopology.isTopologicalAddGroup F Y
  let := IsModuleTopology.isTopologicalAddGroup F B
  have hC := continuous_of_linearMap' C
  have hR := continuous_of_linearMap' R
  let K := L.comap C.toAddMonoidHom
  have hKo : IsOpen (K : Set B) := hLo.preimage hC
  have hKc : IsCompact (K : Set B) := isCompact_preimage_of_injective C hRC.injective hLc
  have he := isSelfDualBicharacter_pairingCharacter ψ hγ nγ
  let H := he.annihilator (K : Set B)
  let A := latticeWithFiber C.toAddMonoidHom R.toAddMonoidHom L
  have hvol (T : AddSubgroup B) := latticeFiberVolume μ ν C.toAddMonoidHom R.toAddMonoidHom
    L T hC hR hRC hLo hLc
  obtain ⟨ho,hc,hK⟩ := hvol K hKo hKc
  have hH := (hvol H (he.isOpen_annihilator hKc)
    (he.isCompact_annihilator_compactOpen K hKo hKc)).2.2
  have hμ := dualLatticeVolume ψ μ β (γ.comp R R + ω) M D (A K) hβ nβ hD hdet ho hc
  rw [QuotientLatticeVolume.annihilator ψ γ ω C R L K he hRC hω hL] at hμ
  rw [hμ, DualLatticeVolume.fourierConstant he ν hKo hKc]
  let d := LocalField.residueNormalizedAbsoluteValue F D
  change d * μ.real (A K : Set Y) * μ.real (A H : Set Y) * ν.real (K : Set B) ^ 2 =
    d * μ.real (L : Set Y) ^ 2 * (ν.real (K : Set B) * ν.real (H : Set B))
  calc
    _ = d * (μ.real (A K : Set Y) * ν.real (K : Set B)) *
        (μ.real (A H : Set Y) * ν.real (K : Set B)) := by ring
    _ = _ := by rw [hK, hH]; ring

end Langlands.Endoscopy.Tempered
