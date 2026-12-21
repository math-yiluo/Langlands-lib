import Langlands.Endoscopy.CoTempered.InitialUnitary
import Langlands.Endoscopy.Packet.CharacterExtension

/-! # Isolated rank-one splitting from the packet induction identity -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet ECR Finsupp
open scoped Classical

universe w v a i l o

/-- Packet data for induction by a new self-dual pair. The homomorphism
on component groups takes each old generator to the corresponding one. -/
structure InitialPairPacket {W : Type w} {U : Type a} (S : DerivativeSystem.{w,v} W)
    (j : S.Rep ↪ U) (b : W) (I : Module.End ℕ (U →₀ ℕ)) (t : S.Rep) where
  ι : Type i
  [finite : Fintype ι]
  old : GoodFamily ι
  new : GoodFamily (ι ⊕ Bool)
  compat : ∀ p q, new.iso.r (.inl p) (.inl q) → old.iso.r p q
  fresh : ∀ p s, ¬new.iso.r (.inl p) (.inr s)
  pair : ∀ s s', new.iso.r (.inr s) (.inr s')
  L : PairedPacket.{v,i,l} S.Rep old.Full
  P : PairedPacket.{a,i,o} U new.Full
  src : L.Occ
  source : L.label src = t
  injective : Function.Injective L.pairing
  bijective : Function.Bijective P.pairing
  simple : P.MultiplicityFree
  q : old.Full →+ new.Full
  keeps : ∀ p, q (old.gen p) = new.gen (.inl p)
  branch : L.Branching P q (fun r => DerivativeRank.toComplex (I (single (j r) 1)))
  occ : P.Occ → S.Rep
  code : ∀ x, P.label x = j (occ x)
  param : ∀ x, S.param (occ x) = S.param t + Multiset.replicate 2 (b,1)
  value : ∀ x, S.gen (occ x) b 1 = P.pairing x (new.gen (.inr false))

attribute [instance] InitialPairPacket.finite

/-- At a missing length-one class the packet identity and the unitary
Jacquet rule determine the two summands, signs and first derivatives. -/
def InitialIsolatedStatement : Prop :=
  ∀ {W : Type w} {U : Type a} (S : DerivativeSystem.{w,v} W)
    (j : S.Rep ↪ U) (b : W) (F I : Module.End ℕ (U →₀ ℕ)) (t : S.Rep),
    (b,1) ∉ S.param t →
    UnitaryLine S j F I (Multiset.replicate 2 (b,1)) 2 →
    InitialPairPacket.{w,v,a,i,l,o} S j b I t →
    InitialIsolatedSplit S j b F I t ∧
    ∀ σ, single (j σ) 1 ≤ I (single (j t) 1) → F (single (j σ) 1) = single (j t) 1

end Langlands.Endoscopy.CoTempered
