import Langlands.Endoscopy.MW.KLeviNorm
import Langlands.Endoscopy.MW.KLeviCoordsProof
import Langlands.Endoscopy.MW.LeviNormProof

/-! # The disjoint union of corresponding pairs and its Levi comparison -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer TwistedTransferFactor

attribute [local instance] componentAffine KLeviSpace.leviAffine

namespace KSpace
variable (K : KSpace) {H : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom H.X.hom]
  {θ : H ≅ H} (N : K.ChartFamily θ)

def pairsEquiv : K.Rows N ≃ K.Pairs N where
  toFun d := ⟨(d.2.val.1, ⟨d.1, d.2.val.2⟩), d.2.property⟩
  invFun d := ⟨d.val.2.1, ⟨(d.val.1, d.val.2.2), d.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem pairs_nonempty : Nonempty (K.Pairs N) ↔ ∃ i δ p, LeviNorm.D (N i) δ p := by
  constructor
  · rintro ⟨⟨⟨δ, i, p⟩, h⟩⟩
    exact ⟨i, δ, p, h⟩
  · rintro ⟨i, δ, p, h⟩
    exact ⟨⟨(δ, ⟨i, p⟩), h⟩⟩

end KSpace

theorem kLeviNorm : KLeviNormStatement := by
  intro K H _ θ N
  refine ⟨⟨K.pairsEquiv N, fun _ => rfl⟩, K.pairs_nonempty N, ?_, ?_⟩
  · intro A x y h
    have := A.toParabolicPair.mono_m
    apply (cancel_mono A.m.hom.hom).mp
    exact mul_right_cancel h
  intro L J _ φ R n wN wn align
  have comp := fun i : L.support =>
    leviNorm (L.part i).normInclusion R (n i) (N i.val) (wn i) (wN i) (align i)
  refine ⟨fun i δ p h => ((comp i).1 δ p h).1, ?_, ?_, ?_⟩
  · intro δ p hp
    exact (comp p.1).2.2.2.1 δ p.2 hp
  · intro δ p hp
    exact ⟨fun h => h.2, (comp p.1).2.2.2.2 δ p.2 hp⟩
  · intro hinj
    let f : L.StrongPairs n → K.Pairs N := fun d =>
      ⟨(R.rational d.val.1, L.embed d.val.2),
        (comp d.val.2.1).2.2.2.2 _ _ d.property.1 d.property.2⟩
    refine ⟨⟨f, ?_⟩, fun _ => rfl⟩
    intro d d' h
    have hp := congrArg Subtype.val h
    apply Subtype.ext
    exact Prod.ext (hinj (congrArg Prod.fst hp)) (L.embed_injective (congrArg Prod.snd hp))

end Langlands.Endoscopy.MW
