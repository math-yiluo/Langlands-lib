import Langlands.Endoscopy.ECR.MiddleCharacter
import Langlands.Endoscopy.ECR.ExtensionFactor

/-! # The two small packet factors from the twisted constituent formula -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet DerivativeRank ProductFactorization MeasureTheory HarmonicAnalysis BaseChange
universe u v w i g r o t z a b c d e f h l

variable {H : Type a} {K : Type b} [Group H] [Group K] [TopologicalSpace H]
    [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K]
    [TotallyDisconnectedSpace K] [MeasurableSpace K] [BorelSpace K]
    {α : MulAut H} {β : MulAut K}

/-- The input to the selection of an outer type on the fixed tensor constituents.
The indices count occurrences. -/
structure Selection (α : MulAut H) (β : MulAut K) where
  R : Type c
  [add : AddCommGroup R]
  [scalars : Module ℂ R]
  τ : Representation ℂ H R
  A : TwistedExtension α τ
  adm : IsAdmissible τ
  simple : τ.IsIrreducible
  I : Type h
  [finite : Fintype I]
  parts : I → TensorPiece.{a,b,d,e,f} α β

attribute [instance] Selection.add Selection.scalars Selection.finite

namespace Selection
variable (B : Selection.{a,b,c,d,e,f,h} α β)
    (μ : Measure K) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

def value : Distribution K := ∑ j, (B.parts j).character μ B.A B.adm B.simple

def Absent : Prop := ∀ j, ¬ Nonempty (B.τ.Equiv (B.parts j).σ)

theorem value_zero (hn : B.Absent) : B.value μ = 0 :=
  TensorPiece.sum_zero μ B.A B.adm B.simple B.parts hn

/-- Vanishing on the next group follows from the absence of the selected type
in an expansion of the next derivative. -/
theorem reduced {X : Type*} [AddCommGroup X] [Module ℂ X] {D : Module.End ℂ X} {x : X}
    (ι : Distribution K →ₗ[ℂ] X) (expansion : D x = ι (B.value μ)) (hn : B.Absent) : D x = 0 := by
  rw [expansion, B.value_zero μ hn, map_zero]

/-- Both ordinary factor identifications at the sole selected occurrence. -/
structure Single {W : Type l} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ K W) where
  index : B.I
  outer : B.τ.Equiv (B.parts index).σ
  middle : π.Equiv (B.parts index).π
  unique : ∀ j, j ≠ index → ¬ Nonempty (B.τ.Equiv (B.parts j).σ)

variable {B} {W : Type l} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ K W}
    (m : B.Single π)

theorem Single.value_eq : B.value μ = (B.parts m.index).character μ B.A B.adm B.simple :=
  TensorPiece.sum_single μ B.A B.adm B.simple B.parts m.index m.unique

def Single.equiv : π.Equiv (multiplicityRepresentation (B.parts m.index).ρ B.τ) :=
  m.middle.trans (MiddleIdentification.equiv ((B.parts m.index).reindex m.outer) B.adm B.simple)

end Selection

namespace Spectrum.SmallFactor
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P Q : Parameter.{u,v,w,i} C} {L : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P}
    {M : Spectrum.PacketAt.{u,v,w,i,g,r,o} S Q}
    {U : Type t} {F : Module.End ℕ (U →₀ ℕ)} {src : S.Irr P.group ↪ U} {tgt : S.Irr Q.group ↪ U}
    (A : StableSubspace.{z,t} F) (start : packet src L ∈ A.stable)

/-- The order-zero endpoint is the original packet. -/
def ofReduced (hm : L.MultiplicityFree) (j : L.Occ) (hz : A.K (A.T ⟨packet src L, start⟩) = 0) :
    SmallFactor.{u,v,w,i,g,r,o,t,z} S :=
  ⟨P, P, L, L, ∅, by simp, hm, j, U, F, src, src, A, start, start, 1, Or.inl rfl,
    by simp, by simpa using hz⟩

variable {W : Type l} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ K W}
    (μ : Measure K) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

/-- At order one the whole expansion reduces to a single multiplicity space.
The sign and the next vanishing follow from the twisted comparison. -/
def ofPieces (finish : packet tgt M ∈ A.stable) (copies : Finset P.I) (hk : copies.card = 1)
    (hm : M.MultiplicityFree) (j : M.Occ) (B : Selection.{a,b,c,d,e,f,h} α β)
    (m : B.Single π) (T : TwistedExtension β π) (ha : IsAdmissible π) (hi : π.IsIrreducible)
    (ι : Distribution K →ₗ[ℂ] A.W)
    (target : A.T ⟨packet tgt M, finish⟩ = ι (twistedDistribution μ π ha T.op.toLinearMap))
    (expansion : A.K (A.T ⟨packet src L, start⟩) = ι (B.value μ))
    (hz : A.K (A.T ⟨packet tgt M, finish⟩) = 0) : SmallFactor.{u,v,w,i,g,r,o,t,z} S := by
  refine ofExtensions μ copies hk.le hm j A start finish T ((B.parts m.index).T.middle B.A)
    ha hi ((B.parts m.index).admissible B.adm B.simple) m.equiv ι target ?_ hz
  rw [hk, divided_one, expansion, m.value_eq μ]
  rfl

end Spectrum.SmallFactor
end Langlands.Endoscopy.ECR
