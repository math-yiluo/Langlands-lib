import Langlands.Endoscopy.Tempered.OrderedTests
import Langlands.Endoscopy.Tempered.SelectedTraceStatement
import Langlands.Representation.Smooth.Factorization.TwoFactorExternalTensorProof

/-! # Selected constituents of the ordered stable distribution -/

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous MeasureTheory HarmonicAnalysis Langlands.Endoscopy.Classification

universe u v w i g r o a j k G f h

namespace TablePlace

abbrev connected (L : LocalGroup.{g}) := L.identity.toSubgroup

abbrev restrictedHaar (L : LocalGroup.{g}) :=
  L.haar.comap ((↑) : connected L → L.X)

/-- Label every summand of every restricted occurrence by its chosen representative. -/
structure FactorSelection (L : LocalGroup.{g}) {I : Type o} (π : I → L.Irr.{g,r})
    {J : Type j} (C : CharacterFamily.{g,j,r} (connected L) J) where
  adm : ∀ b, IsAdmissible ((L.model (π b)).representation.comp (connected L).subtype)
  split : ∀ b, Splitting.{g,r,r,0} ((L.model (π b)).representation.comp (connected L).subtype)
  tag : ∀ b, (split b).I → J
  equiv : ∀ b d, Nonempty (((split b).rep d).Equiv (C.rep (tag b d)))

namespace FactorSelection
variable {L : LocalGroup.{g}} {I : Type o} [Fintype I] {π : I → L.Irr.{g,r}}
    {J : Type j} {C : CharacterFamily.{g,j,r} (connected L) J} (A : FactorSelection L π C)

abbrev Pieces := Σ b, (A.split b).I

abbrev label (x : A.Pieces) := A.tag x.1 x.2

def count (d : J) : ℕ := Fintype.card {x : A.Pieces // A.label x = d}

end FactorSelection

/-- The product of the two connected groups, in the given order. -/
def pairChart (L R : LocalGroup.{g}) :
    connectedPair L R ≃ₜ* (connected L × connected R) where
  toFun x := (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
  invFun x := ⟨(x.1.val,x.2.val),x.1.property,x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- External tensor products, indexed by ordered pairs of tags. -/
def orderedCharacters {L R : LocalGroup.{g}} [LocallyCompactSpace (connected L)]
    [LocallyCompactSpace (connected R)] {J : Type j} {K : Type k}
    (C : CharacterFamily.{g,j,r} (connected L) J) (D : CharacterFamily.{g,k,r} (connected R) K) :
    CharacterFamily.{g,max j k,r} (connected L × connected R) (J × K) where
  V x := C.V x.1 ⊗[ℂ] D.V x.2
  rep x := MixedProductTensor.external (C.rep x.1) (D.rep x.2)
  adm x := (admissibleExternalTensor _ _ _ _ _ _ (C.adm x.1) (D.adm x.2)).1
  irr x := (admissibleExternalTensor _ _ _ _ _ _ (C.adm x.1) (D.adm x.2)).2
    (C.irr x.1) (D.irr x.2)

end TablePlace
open TablePlace

/-- Realize the smooth target tests and count their connected diagonal blocks. -/
def OrderedBlocksStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}),
    P.pair.split.pos.param.sArthur = 0 → P.pair.split.neg.param.sArthur = 0 →
    let L := P.positiveGroup
    let R := P.negativeGroup
    ∀ [LocallyCompactSpace (connected L)] [LocallyCompactSpace (connected R)]
      [SecondCountableTopology (connected L)] [SecondCountableTopology (connected R)]
      [(restrictedHaar L).IsHaarMeasure] [(restrictedHaar R).IsHaarMeasure]
      {J : Type j} {K : Type k} [Fintype J] [Fintype K]
      (C : CharacterFamily.{g,j,r} (connected L) J) (D : CharacterFamily.{g,k,r} (connected R) K)
      (A : FactorSelection L P.pair.posPacket.label C)
      (B : FactorSelection R P.pair.negPacket.label D)
      {F : Type f} {S : Space.{G,f} F} (T : Transfer.{G,f,h} S)
      (δ : T.target.G ≃ₜ* P.orderedPair),
      (∀ t : SchwartzBruhat T.target.G, ∃ p, T.target.eval p = (t : T.target.G → ℂ)) →
      (∀ t : SchwartzBruhat T.target.G, T.distribution T.target.μ t =
        P.productForm (pairExtension L R δ t)) →
      ∃ χ : SchwartzBruhat (connected L × connected R) → T.Y,
        (∀ t y, T.target.eval (χ t) y = t (pairChart L R (δ y))) ∧
        ∀ m : ℕ, m ≠ 0 →
          let weight := fun x : J × K => (m : ℂ)⁻¹ * (A.count x.1 * (B.count x.2 : ℂ))
          Nonempty (P.StableBlocks.{u,v,w,i,g,r,o,a,g,max j k,r,o,max o r}
            ((restrictedHaar L).prod (restrictedHaar R)) (orderedCharacters C D) weight m
            (fun t => T.value (χ t)))

end Langlands.Endoscopy.Tempered
