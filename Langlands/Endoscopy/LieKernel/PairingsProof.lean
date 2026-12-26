import Langlands.Endoscopy.LieKernel.Pairings
import Langlands.Endoscopy.LieKernel.PairingDescent
import Langlands.Endoscopy.LieKernel.ToralAverage
import Langlands.Endoscopy.Nonstandard.TripleClassesProof

/-! # Compatible invariant pairings for a Levi triple -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.PairingsProof

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Nonstandard LocalDuality Langlands.Ngo.Nonstandard
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie

/-- The torus map of a Levi triple intertwines each Weyl element of the first datum with its
partner in the second. -/
theorem lieMap_comp_weyl {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero K]
    {A B : DiagramPinned F K} (T : LeviTriple A B) (w : A.datum.datum.weylGroup)
    (U : ToralPoint A.datum K) :
    T.lieMap (U.comp w.val.weightEquiv.toLinearMap) =
      (T.lieMap U).comp (T.weyl w).val.weightEquiv.toLinearMap := by
  have he : IntertwinesWeyl T.j T.weyl := (weylComparison T.j).exists.choose_spec
  have h : DiagramCartanProof.Intertwines T.j (w.val.weightEquiv)⁻¹
      ((T.weyl w).val.weightEquiv)⁻¹ :=
    DiagramCartanProof.Intertwines.inv (he w)
  exact TripleClassesProof.lieMap_changePoint T _ _ h LinearMap.id U

/-- **Compatible invariant pairings.** For a Levi triple there are invariant nonsingular
symmetric forms on both rational Lie algebras whose values on rational vectors conjugate to
toral vectors correspond under the torus map. -/
theorem nonstandardPairings : NonstandardPairingsStatement := by
  intro F K _ _ _ _ _ _ _ _ _ A B T
  obtain ⟨p, hps, hpn, hpW, hpσ⟩ := ToralAverage.exists_toralForm A.pin
  let q : LinearMap.BilinForm K (ToralPoint B.datum K) := LinearMap.BilinForm.congr T.lieMap p
  have hq (U V : ToralPoint A.datum K) : q (T.lieMap U) (T.lieMap V) = p U V := by
    simp only [q, LinearMap.BilinForm.congr_apply, LinearEquiv.symm_apply_apply]
  have hqs : q.IsSymm := LinearMap.BilinForm.isSymm_def.2 fun U' V' => by
    obtain ⟨U, rfl⟩ := T.lieMap.surjective U'
    obtain ⟨V, rfl⟩ := T.lieMap.surjective V'
    rw [hq, hq, hps.eq]
  have hqn : q.Nondegenerate := hpn.congr T.lieMap
  have hqW : ∀ (w' : B.pin.toSplitPinning.rootDatum.weylGroup) (U' V' : ToralPoint B.datum K),
      q (U'.comp w'.val.weightEquiv.toLinearMap) (V'.comp w'.val.weightEquiv.toLinearMap) =
        q U' V' := by
    intro w' U' V'
    obtain ⟨U, rfl⟩ := T.lieMap.surjective U'
    obtain ⟨V, rfl⟩ := T.lieMap.surjective V'
    obtain ⟨w, rfl⟩ := T.weyl.surjective w'
    show q ((T.lieMap U).comp (T.weyl w).val.weightEquiv.toLinearMap)
        ((T.lieMap V).comp (T.weyl w).val.weightEquiv.toLinearMap) = q (T.lieMap U) (T.lieMap V)
    rw [← lieMap_comp_weyl, ← lieMap_comp_weyl, hq, hq]
    exact hpW w U V
  have hqσ : ∀ (σ : K ≃ₐ[F] K) (U' V' : ToralPoint B.datum K),
      q (IdentifiedCentralizersProof.galPoint B.pin σ U') (IdentifiedCentralizersProof.galPoint B.pin σ V') =
        σ (q U' V') := by
    intro σ U' V'
    obtain ⟨U, rfl⟩ := T.lieMap.surjective U'
    obtain ⟨V, rfl⟩ := T.lieMap.surjective V'
    have h1 : IdentifiedCentralizersProof.galPoint B.pin σ (T.lieMap U) =
        T.lieMap (IdentifiedCentralizersProof.galPoint A.pin σ U) :=
      (TripleClassesProof.lieMap_galois T σ U).symm
    have h2 : IdentifiedCentralizersProof.galPoint B.pin σ (T.lieMap V) =
        T.lieMap (IdentifiedCentralizersProof.galPoint A.pin σ V) :=
      (TripleClassesProof.lieMap_galois T σ V).symm
    rw [h1, h2, hq, hq]
    exact hpσ σ U V
  obtain ⟨P, hP⟩ := PairingDescent.exists_pairing A.pin p hps hpn hpW hpσ
  obtain ⟨Q, hQ⟩ := PairingDescent.exists_pairing B.pin q hqs hqn hqW hqσ
  refine ⟨P, Q, fun g h v w v' w' U V hv hw hv' hw' => ?_⟩
  apply (algebraMap F K).injective
  rw [hQ h v' w' _ _ hv' hw', hP g v w U V hv hw, hq]

end Langlands.Endoscopy.LieKernel.PairingsProof
