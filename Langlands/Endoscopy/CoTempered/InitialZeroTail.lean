import Langlands.Endoscopy.CoTempered.InitialSorting

/-! # Moving the zero singletons into the residual induction -/

noncomputable section
set_option maxHeartbeats 1600000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet Finsupp Induction.BinaryTensor
open scoped Classical

universe g r i o w t v k l
attribute [local instance 2000] CommSemiring.toSemiring CommRing.toCommSemiring
namespace InitialZeroTail
variable {Λ : Type l} {W : Type w} {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {G : LocalGroup.{g}} {S : StandardModules.{g,max g r,l} Λ}

/-- Insert only the positive interval. -/
def positive (ρ : Λ) (y : ℕ) (M : HalfMultisegment Λ) : HalfMultisegment Λ :=
  if 0 < y then ⟨ρ,y,⟨y+1,by omega⟩⟩ ::ₘ M else M

/-- The zero singletons before and after passage to the opposite induction. -/
def point (ρ : Λ) : HalfSegment Λ := ⟨ρ,0,1⟩

def augmented (ρ : Λ) (n y : ℕ) (M : HalfMultisegment Λ) : HalfMultisegment Λ :=
  positive ρ y M + Multiset.replicate n (point ρ)

/-- A parabolic identification when a suffix of zero singletons is grouped
with the residual representation. The preceding blocks retain their order. -/
structure Split (t : TableIrr B) {m : HalfMultisegment Λ}
    (R : S.Induced G (B.Y.group t.1) m) (J : TableIrr B →₀ ℕ)
    (M : HalfMultisegment Λ) (u : List (HalfSegment Λ)) where
  a : B.C.G
  L : S.Induced G (B.Y.group a) (S.opposite M)
  order : List.ofFn L.seg = u
  Y : SmoothRep.{0,g,max g r} ℂ (B.Y.group a).X
  finite : Y.HasFiniteLength
  adm : Y.IsAdmissible
  unitary : IsUnitarizable Y.representation
  count : ∀ π : (B.Y.group a).Irr.{g,max g r}, J ⟨a,π⟩ =
    SmoothRep.IrreducibleGrothendieckProof.compositionMultiplicity ⟨Y,finite⟩ ((B.Y.group a).model π)
  stages : Representation.Equiv (R.ind t.2) (InitialSorting.induced L Y)

/-- Flatten the smaller opposite induction inside the outer parabolic. -/
def Join (S : StandardModules.{g,max g r,l} Λ) (G : LocalGroup.{g}) (p t : TableIrr B)
    (ρ : Λ) (n y : ℕ) (M : HalfMultisegment Λ) (gl : LocalGroup.{g})
    (blocks : SmoothRep.{0,g,max g r} ℂ gl.X)
    (outer : ParabolicModel G.X (gl.X × (B.Y.group p.1).X)) : Prop :=
  ∀ L : S.Induced (B.Y.group p.1) (B.Y.group t.1) (S.opposite M),
    ∃ R : S.Induced G (B.Y.group t.1) (S.opposite (augmented ρ n y M)),
      Nonempty (Representation.Equiv (outer.ind (external blocks.representation (L.ind t.2))) (R.ind t.2))

/-- The packed product as an outer induction, its transitivity with the
smaller opposite induction, and the local GL and suffix presentations. -/
structure Data (S : StandardModules.{g,max g r,l} Λ) (f : Λ → W)
    (G : LocalGroup.{g}) (P : SmoothRep.{0,g,max g r} ℂ G.X) (p t : TableIrr B)
    (I : Module.End ℕ (TableIrr B →₀ ℕ)) (b : W) (n y : ℕ) (M : HalfMultisegment Λ) where
  ρ : Λ
  line : f ρ = b
  gl : LocalGroup.{g}
  blocks : SmoothRep.{0,g,max g r} ℂ gl.X
  outer : ParabolicModel G.X (gl.X × (B.Y.group p.1).X)
  packed : P.representation.Equiv (outer.ind
    (external blocks.representation ((B.Y.group p.1).model p.2).representation))
  join : Join S G p t ρ n y M gl blocks outer
  pairs : InitialSorting.Pairs S G (B.Y.group t.1) (S.opposite (augmented ρ n y M))
    ((B.Y.group t.1).model t.2)
  split : ∀ (R : S.Induced G (B.Y.group t.1) (S.opposite (augmented ρ n y M))) (u : List (HalfSegment Λ)),
    (u : Multiset (HalfSegment Λ)) = S.opposite (positive ρ y M) →
    List.ofFn R.seg = u ++ List.replicate n (point (S.dual ρ)) →
    Nonempty (Split t R ((I ^ n) (single t 1)) (positive ρ y M) u)

end InitialZeroTail

/-- Recover the ordered family using the smaller embedding and parabolic
identifications, sorting all segments before splitting off the zero part. -/
def InitialZeroTailStatement : Prop :=
  InitialOrderingStatement.{g,r,i,o,w,t,v,k,l} →
  ∀ {W : Type w} {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {f : Λ → W}
    {G : LocalGroup.{g}} {P : SmoothRep.{0,g,max g r} ℂ G.X} {p t : TableIrr B}
    {I : Module.End ℕ (TableIrr B →₀ ℕ)} {b : W} {n y : ℕ} {M : HalfMultisegment Λ},
    InitialNested.Nested M → InitialLanglands.Standard S p M t →
    S.Embeds (H := B.Y.group p.1) (K := B.Y.group t.1) p.2 M t.2 →
    InitialZeroTail.Data S f G P p t I b n y M →
    Nonempty (InitialPacking.Ordered S f G P ((I ^ n) (single t 1)) b y M)

end Langlands.Endoscopy.CoTempered
