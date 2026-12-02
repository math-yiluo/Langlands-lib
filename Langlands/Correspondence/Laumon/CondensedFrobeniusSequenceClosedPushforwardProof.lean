import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CondensedFrobeniusSequenceClosedPushforward
import Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequenceInputs

/-! # Proof of the closed-pushforward input of the Frobenius sequence

`condensedFrobeniusSequenceClosedPushforward` proves
`CondensedFrobeniusSequenceClosedPushforwardStatement`. A separated `k`-scheme `X` of finite type
has a noetherian underlying space, and so does its geometric fibre
(`noetherianSpace_geometricFiber`). On such spaces, pushforward of module objects along a closed
immersion is exact (`preservesFiniteColimits_lowerStar_of_noetherianSpace`). The statement then
follows from `frobeniusSequence_lowerStar_of_isClosedImmersion`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- On a scheme with noetherian underlying space, the pushforward of module objects along a
closed immersion is exact. -/
lemma preservesFiniteColimits_lowerStar_of_noetherianSpace
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {Z Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace Y] (i : Z ⟶ Y) [IsClosedImmersion i] :
    PreservesFiniteColimits (i)_*⟦Λ⟧ := by
  let U : Y.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have : QuasiCompact U.ι := ⟨fun V _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  refine CondensedRing.preservesFiniteColimits_lowerStar_of_isCompl Λ i U.ι ?_
  rw [Scheme.Opens.range_ι]
  exact isCompl_compl

/-- The geometric fibre of a scheme of finite type over a finite field has noetherian underlying
space. -/
lemma noetherianSpace_geometricFiber {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}}
    (t : X₀ ⟶ Spec (.of k)) [LocallyOfFiniteType t] [QuasiCompact t] :
    TopologicalSpace.NoetherianSpace t.geometricFiber := by
  have h₁ : LocallyOfFiniteType (pullback.snd t (Scheme.specAlgebraicClosure k).hom) :=
    inferInstance
  have h₂ : QuasiCompact (pullback.snd t (Scheme.specAlgebraicClosure k).hom) :=
    inferInstance
  have : LocallyOfFiniteType t.geometricFiberToAlgebraicClosure := h₁
  have : QuasiCompact t.geometricFiberToAlgebraicClosure := h₂
  have : IsLocallyNoetherian t.geometricFiber :=
    LocallyOfFiniteType.isLocallyNoetherian t.geometricFiberToAlgebraicClosure
  have : CompactSpace t.geometricFiber :=
    QuasiCompact.compactSpace_of_compactSpace t.geometricFiberToAlgebraicClosure
  have : IsNoetherian t.geometricFiber := {}
  infer_instance

/-- **Closed pushforward.** `CondensedFrobeniusSequenceClosedPushforwardStatement` holds. -/
theorem condensedFrobeniusSequenceClosedPushforward :
    CondensedFrobeniusSequenceClosedPushforwardStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ Z i _ N _ h
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  have := noetherianSpace_geometricFiber X.hom
  have := preservesFiniteColimits_lowerStar_of_noetherianSpace (Profinite.padicAlgClRingObj ℓ) i
  have := preservesFiniteColimits_lowerStar_of_noetherianSpace (Profinite.padicAlgClRingObj ℓ)
    (Scheme.Hom.geometricFiberMap i (rfl : i ≫ X.hom = i ≫ X.hom))
  exact frobeniusSequence_lowerStar_of_isClosedImmersion _ X.hom i N h

end Langlands.Henniart.Laumon
