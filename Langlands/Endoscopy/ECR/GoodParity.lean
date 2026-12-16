import Langlands.Endoscopy.ECR.Multiplicity
import Langlands.Endoscopy.Parameter.ExtremalPairing
import Langlands.Endoscopy.Parameter.ParityUniqueness

/-! # The effect of good parity on the lengths over a fixed Weil class -/

noncomputable section
namespace Langlands.Endoscopy
open Parameter LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil Langlands.FiniteRepresentation
open scoped Classical
universe u v w i l g r
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {s : QuadraticWeilLift F E} {ε : ℂ}

namespace Parameter

theorem QuadraticWeilLift.wdWeil_hasParity (s : QuadraticWeilLift F E) {N : ℕ}
    (φ : LRep nonarchimedean (weilSubgroup F E) N) (h : HasParity s.lData φ.val ε) :
    HasParity s.weilData (wdWeil (artinNorm F E) φ) ε := by
  refine h.pullback ((MonoidHom.id _).prod (artinNorm F E).diagonal)
    (1, ((padicNorm F).diagonal s.w)⁻¹) ?_ ?_ ?_ ?_
  · intro w
    exact Prod.ext rfl (s.diagonal_action w)
  · exact Prod.ext (map_one s.weilData.c) rfl
  · intro w
    exact Prod.ext ((Commute.one_left _).eq) (s.diagonal_commute w).inv_left.eq
  · apply Prod.ext
    · exact (one_mul _).trans (one_mul _)
    · change ((padicNorm F).diagonal s.w)⁻¹ *
        (((padicNorm F).diagonal s.w)⁻¹ * (artinNorm F E).diagonal s.square) = 1
      rw [s.diagonal_square, sq, inv_mul_cancel_left, inv_mul_cancel]

namespace WeilArthurBlock
variable {m n m' n' : ℕ+} (X : WeilArthurBlock F E m n) (Y : WeilArthurBlock F E m' n')

theorem parity_base (h : HasParity s.aData X.A.val ε) :
    HasParity s.weilData (wdWeil (artinNorm F E) X.φ) (ε * (-1) ^ (n.val - 1)) :=
  s.wdWeil_hasParity X.φ (X.tensor.parity_first (D := s.lData) h)

theorem equiv_of_base_eq (h : X.base = Y.base) :
    Nonempty (FiniteRepresentation.Equiv X.weil.val Y.weil.val) := by
  have he := congrArg (Langlands.VirtualRepresentation.Weil.underlyingClass _) h
  exact Quotient.exact he

theorem even_iff_of_base_eq (hX : HasParity s.aData X.A.val ε)
    (hY : HasParity s.aData Y.A.val ε) (h : X.base = Y.base) : Even n.val ↔ Even n'.val := by
  obtain ⟨e⟩ := X.equiv_of_base_eq Y h
  have hε : ε ≠ 0 := by rcases hX.1 with rfl | rfl <;> norm_num
  have he := mul_left_cancel₀ hε (HasParity.unique X.simple (X.parity_base hX)
    (HasParity.pull e (Y.parity_base hY)))
  have he' := congrArg (fun z : ℂ => z * (-1)) he
  rw [← pow_succ, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ n.val from n.property),
    Nat.sub_add_cancel (show 1 ≤ n'.val from n'.property)] at he'
  have hn : (-1 : ℂ) ≠ 1 := by norm_num
  rw [← neg_one_pow_eq_one_iff_even hn, he', neg_one_pow_eq_one_iff_even hn]

end WeilArthurBlock
end Parameter

namespace ECR
open Packet
variable {C : Catalog.{u,v,w}} {R : WeilCatalog C s} {P : Parameter.{u,v,w,i} C}
    {S : Spectrum.{u,v,w,g,r} C}

/-- Construct the Weil decomposition from tensor presentations of common parity on the
specified good summands and equivalences on the paired summands. -/
def WeilDecomposition.ofParity
    (good : ∀ j, WeilArthurBlock F E ⟨_,C.lPos (P.block j)⟩ ⟨_,C.arthurPos (P.block j)⟩)
    (realizes : ∀ j, R.realize (P.block j) = aClassOf (good j).A)
    (parity : ∀ j, HasParity s.aData (good j).A.val ε)
    (paired : ∀ b ∈ P.bad, ∃ (m m' n : ℕ+) (X : WeilArthurBlock F E m n) (Y : WeilArthurBlock F E m' n),
      (⟨_,R.realize b⟩ : SizedArthur F E) = ⟨_,aClassOf X.A⟩ ∧
      (⟨_,R.realize (C.dualConj b)⟩ : SizedArthur F E) = ⟨_,aClassOf Y.A⟩ ∧
      Nonempty (FiniteRepresentation.Equiv Y.weil.val (dual (restrict s.action.toMonoidHom X.weil.val)))) :
    WeilDecomposition R P where
  good := good
  realizes := realizes
  pairing j := by
    obtain ⟨_,B,hB,_⟩ := (good j).parity_base (parity j)
    exact ⟨B,hB⟩
  paired := paired

theorem WeilAubert.pairing_generator_of_parity (B : WeilAubert R S P)
    (hp : ∀ j, HasParity s.aData (B.blocks.good j).A.val ε) (j : P.I) (z : B.old.Occ) :
    B.data.packet.pairing z (P.family.centralRelations.mkQ (e j)) =
      (if Even (C.arthurDim (P.block j)) then 1 else
        -(-1 : ℂ) ^ R.multiplicity P.blocks (B.blocks.good j).base) *
          B.old.pairing z (P.family.centralRelations.mkQ (e j)) :=
  B.pairing_generator j z fun k =>
    (B.blocks.good k).even_iff_of_base_eq (B.blocks.good j) (hp k) (hp j)

end ECR
end Langlands.Endoscopy
