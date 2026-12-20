import Langlands.Ngo.DeltaCodimension.UniformStrata
import Langlands.Ngo.DeltaCodimension.DefectLabelsProof
import Langlands.Ngo.DeltaCodimension.GeometricJetsProof
import Langlands.Ngo.DeltaCodimension.GeneratorExtensionProof
import Langlands.Ngo.DeltaCodimension.RootCodimensionProof
import Langlands.Ngo.GoodCharacteristicProof
import Langlands.Algebra.RootValuation.BoundedLabels
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Ring

/-! # Uniform root valuation strata for bounded defect -/

set_option autoImplicit false

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation AffineJet

universe u v w z t

/-- The numerical identity defining a defect label makes the index division exact. -/
private lemma index_of_label {ℓ s c δ : ℕ} (hℓ : 0 < ℓ) (hs : s = ℓ * (2 * δ + c)) :
    (s + ℓ * c) / (2 * ℓ) = δ + c := by
  rw [hs, show ℓ * (2 * δ + c) + ℓ * c = 2 * ℓ * (δ + c) by ring,
    Nat.mul_div_cancel_left _ (Nat.mul_pos (by decide) hℓ)]

/-- A common geometric jet test with the extra unit of codimension at positive defect. -/
theorem uniformStrata : UniformStrataStatement.{u, v, w, z, t} := by
  intro k ι X Y _ _ _ _ _ _ _ _ _ P _ _ b hk F B N
  let : NeZero (Nat.card P.weylGroup : k) := ⟨(weylOrderUnit k ι X Y P b hk).2.ne_zero⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k (Nat.card P.weylGroup)
  have hrot (w : P.weylGroup) : IsPrimitiveRoot (rootRotation P ξ w) (orderOf w) :=
    hξ.pow Nat.card_pos (Nat.div_mul_cancel (orderOf_dvd_natCard w)).symm
  have hrank : finrank k (Local.toralLie k X) = finrank ℤ X := by
    rw [finrank_eq_card_basis (cartanBasis k (finBasis ℤ X)), Fintype.card_fin]
  obtain ⟨hfin, bounds⟩ := boundedLabels_spec k (Local.toralLie k X) ι P.weylGroup
    (Local.lieAction k P) B
  simp only [hrank] at bounds
  refine ⟨ξ, hξ, hfin.subset ?_, ?_⟩
  · intro p hp
    obtain ⟨δ, hδ, hmem⟩ := Set.mem_iUnion₂.mp hp
    exact ⟨δ, hδ, hmem.2⟩
  intro δ hδ
  have hindex (p) (hp : p ∈ defectLabels F ξ δ) :
      stratumIndex k P p.1 p.2 = δ + conductor (Local.lieAction k P p.1) :=
    index_of_label (orderOf_pos p.1) hp.2
  have hlevel (p) (hp : p ∈ defectLabels F ξ δ) : 2 * stratumIndex k P p.1 p.2 < N := by
    rw [hindex p hp]
    exact (bounds p.1 p.2 δ hδ hp.2).1
  constructor
  · intro p hp
    obtain ⟨hreal, -, -, heq⟩ :=
      (rootCodimension k ι X Y P b hk F p.1 _ p.2 (hrot p.1) hp.1).2 N (hlevel p hp)
    refine ⟨hreal, fun hpos => ?_⟩
    obtain ⟨_, y, hy, -⟩ := hp.1
    rw [heq, hindex p hp, ENat.natCast_le_natCast]
    exact (bounds p.1 p.2 δ hδ hp.2).2.2 (rootForm k P) _ ⟨y, hy⟩ hpos
  · intro K _ _ φ a
    have test (G : ToralGenerators K P) (hG : CompatibleGenerators φ F G)
        (p) (hp : p ∈ defectLabels F ξ δ) :=
      (geometricJets k K φ ι X Y P b hk F G hG p.1 _ p.2 (hrot p.1)).2 hp.1 N (hlevel p hp) a
    rw [defectLabels_iff k K φ ι X Y P b hk ξ hξ F a δ]
    constructor
    · rintro ⟨G, hG, p, hp, ha⟩
      exact ⟨p, hp, (test G hG p hp).mp ha⟩
    · rintro ⟨p, hp, ha⟩
      obtain ⟨G, hG, -⟩ := (generatorExtension k K φ ι X Y P F).1
      exact ⟨G, hG, p, hp, (test G hG p hp).mpr ha⟩

end Langlands.Ngo.DeltaCodimension
