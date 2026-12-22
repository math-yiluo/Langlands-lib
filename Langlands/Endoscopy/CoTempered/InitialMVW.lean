import Langlands.Endoscopy.CoTempered.InitialLanglands
import Langlands.Endoscopy.ECR.MVWQuotient

/-! # Opposite standard modules by smooth duality -/

noncomputable section
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR InitialLanglands MeasureTheory
open scoped Classical

universe g r i o w t v k l
namespace InitialMVW
variable {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {G H : LocalGroup.{g}}
  {m n : HalfMultisegment Λ}

/-- The opposite order retains the positions of the factors. -/
def Matches (L : S.Induced G H m) (R : S.Induced G H (S.opposite m)) : Prop :=
  ∃ h : R.t = L.t, ∀ j, R.seg j =
    ⟨S.dual (L.seg (j.cast h)).ρ, -(L.seg (j.cast h)).mid, (L.seg (j.cast h)).len⟩

/-- A change of parabolic coordinates. The intertwiner compares the normalized
inflations on the parabolic itself, before smooth induction. -/
structure Transport (π : G.Irr.{g,r}) (τ : H.Irr.{g,r})
    (L : S.Induced G H m) (R : S.Induced G H n) where
  unimodular : ∀ x : G.X, Measure.modularCharacter x = 1
  compact : CompactSpace (Induction.LeftQuotient L.model.P)
  square : letI : LocallyCompactSpace L.model.P := L.model.closed.locallyCompactSpace
           ∀ x : L.model.P, (L.model.half.toMonoidHom x : ℂ) * L.model.half.toMonoidHom x =
             ((Measure.modularCharacter x : ℝ) : ℂ)
  θ : G.X ≃ₜ* G.X
  fixed : Nonempty ((twistedDual θ (G.model π)).Equiv (G.model π).representation)
  e : R.model.P ≃* L.model.P
  restricts : ∀ x : R.model.P, (e x : G.X) = θ x
  factors : Nonempty (Representation.Equiv
    (twist R.model.half.toMonoidHom ((S.inducing R.seg τ).comp R.model.project))
    ((twist L.model.half.toMonoidHom
      ((smoothContragredient (S.inducing L.seg τ)).comp L.model.project)).comp e.toMonoidHom))

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  (S : StandardModules.{g,r,l} Λ) (B : PacketTable.{t,v,k,i,g,r,o} K)

/-- Classification data on the positive side and changes of coordinates for
both directions of the duality argument. -/
structure Inputs : Prop where
  tempered : ∀ t : TableOcc B, (B.Y.group t.code.1).Tempered t.code.2
  empty : ∀ t : TableOcc B, ∃ L : S.Induced (B.Y.group t.code.1) (B.Y.group t.code.1) 0,
    Nonempty (((B.Y.group t.code.1).model t.code.2).representation.Equiv (L.ind t.code.2))
  unique : ∀ (q x y : TableIrr B) m n,
    Standard S q m x → Standard S q n y → m = n ∧ x = y
  head : ∀ (a : B.C.G) (t : TableOcc B) (m : HalfMultisegment Λ), m.Positive →
    ∀ L : S.Induced (B.Y.group a) (B.Y.group t.code.1) m, Antitone (fun j => (L.seg j).mid) →
      ∃ π : (B.Y.group a).Irr.{g,r}, HasHead (L.ind t.code.2) π
  forward : ∀ (q : TableIrr B) (H : LocalGroup.{g}) (τ : H.Irr.{g,r}) (m : HalfMultisegment Λ)
    (L : S.Induced (B.Y.group q.1) H m), Antitone (fun j => (L.seg j).mid) →
    ∃ R : S.Induced (B.Y.group q.1) H (S.opposite m), Matches L R ∧ Nonempty (Transport q.2 τ L R)
  backward : ∀ (q : TableIrr B) (t : TableOcc B) (m : HalfMultisegment Λ), m.Positive →
    ∀ R : S.Induced (B.Y.group q.1) (B.Y.group t.code.1) (S.opposite m),
    Monotone (fun j => (R.seg j).mid) →
    ∃ L : S.Induced (B.Y.group q.1) (B.Y.group t.code.1) m,
      Matches L R ∧ Nonempty (Transport q.2 t.code.2 R L)

end InitialMVW

/-- Passage between an irreducible head and an ordered opposite embedding. -/
def InitialMVWStatement : Prop :=
  ∀ {W : Type w} {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {Λ : Type l} (S : StandardModules.{g,r,l} Λ) (f : Λ → W),
    (∀ ρ, f (S.dual (S.dual ρ)) = f ρ) → InitialMVW.Inputs S B →
    Comparison S f B ∧ ∀ q : TableIrr B, HeadAt S f q

end Langlands.Endoscopy.CoTempered
