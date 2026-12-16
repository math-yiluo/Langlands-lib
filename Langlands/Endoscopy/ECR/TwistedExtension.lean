import Langlands.BaseChange.TwistedCharacter.FiniteOrder
import Langlands.Endoscopy.WhittakerTwist
import Langlands.Endoscopy.ECR.SmallFactor

/-! # Comparing the twisted character of a derivative with the normalized target -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet DerivativeRank MeasureTheory BaseChange HarmonicAnalysis
universe u v w i g r o t z a b c

section Extension
variable {G : Type a} [Group G] {V : Type b} [AddCommGroup V] [Module ℂ V]
    {W : Type c} [AddCommGroup W] [Module ℂ W]
    {θ : MulAut G} {ρ : Representation ℂ G V} {π : Representation ℂ G W}

/-- An operator giving the order-two action above the automorphism `θ`. -/
structure TwistedExtension (θ : MulAut G) (ρ : Representation ℂ G V) where
  op : V ≃ₗ[ℂ] V
  intertwine : ∀ g v, op (ρ g v) = ρ (θ g) (op v)
  involutive : Function.Involutive op

namespace TwistedExtension

def equiv (A : TwistedExtension θ ρ) : ρ.Equiv (ρ.comp θ.toMonoidHom) :=
  Representation.Equiv.mk A.op fun g => LinearMap.ext (A.intertwine g)

theorem square (A : TwistedExtension θ ρ) : A.equiv.toLinearMap ^ 2 = 1 := by
  rw [pow_two]
  exact LinearMap.ext A.involutive

open Whittaker in
def ofWhittaker {N : Subgroup G} {χ : N →* ℂˣ} {Ω : functionals N χ ρ}
    (A : WhittakerTwist θ ρ Ω) (hθ : Function.Involutive θ)
    (hi : Function.Injective (coefficientMap ρ Ω)) : TwistedExtension θ ρ :=
  ⟨A.op, A.intertwine, A.involutive hθ hi⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

/-- A single sign relates the distributions on the entire twisted component. -/
theorem signed (A : TwistedExtension θ ρ) (B : TwistedExtension θ π)
    (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible) (hb : IsAdmissible π) (e : ρ.Equiv π) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ twistedDistribution μ π hb B.op.toLinearMap =
      ε • twistedDistribution μ ρ ha A.op.toLinearMap := by
  obtain ⟨ε,hε,h⟩ := exists_rootOfUnity_twistedDistribution_eq_smul_of_equiv μ θ
    ha hi hb e A.equiv B.equiv A.square B.square
  exact ⟨ε, sq_eq_one_iff.mp hε, h⟩

end TwistedExtension
end Extension

namespace StableSubspace
variable {U I J B C : Type*} [AddCommGroup B] [AddCommGroup C]
    {F : Module.End ℕ (U →₀ ℕ)} {s : I ↪ U} {t : J ↪ U} {L : PairedPacket I B}
    {M : PairedPacket J C} (A : StableSubspace F)

theorem next_zero {x y : A.W} {k : ℕ} (he : divided A.K k x = y) (hz : A.K y = 0) :
    divided A.K (k+1) x = 0 := by
  rw [← he, divided, LinearMap.smul_apply, map_smul] at hz
  have hn := inv_ne_zero (Nat.cast_ne_zero (R := ℂ) |>.mpr (Nat.factorial_ne_zero k))
  rw [divided, LinearMap.smul_apply, pow_succ', Module.End.mul_apply,
    (smul_eq_zero.mp hz).resolve_left hn, smul_zero]

variable {G : Type a} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] {V : Type b} [AddCommGroup V] [Module ℂ V]
    {W : Type c} [AddCommGroup W] [Module ℂ W] {θ : MulAut G}
    {ρ : Representation ℂ G V} {π : Representation ℂ G W}

/-- Eliminate the sign ambiguity on passing to the twisted component.
The realization takes the two distributions into the same twisted space. -/
theorem top_of_extensions (hL : packet s L ∈ A.stable) (hM : packet t M ∈ A.stable)
    {k : ℕ} (hk : k ≤ 1) (hm : M.MultiplicityFree) (j : M.Occ)
    (T : TwistedExtension θ ρ) (D : TwistedExtension θ π) (ha : IsAdmissible ρ)
    (hi : ρ.IsIrreducible) (hb : IsAdmissible π) (e : ρ.Equiv π)
    (ι : Distribution G →ₗ[ℂ] A.W)
    (target : A.T ⟨packet t M, hM⟩ = ι (twistedDistribution μ ρ ha T.op.toLinearMap))
    (derived : divided A.K k (A.T ⟨packet s L, hL⟩) =
      ι (twistedDistribution μ π hb D.op.toLinearMap))
    (hz : A.K (A.T ⟨packet t M, hM⟩) = 0) :
    divided A.K k (A.T ⟨packet s L, hL⟩) = A.T ⟨packet t M, hM⟩ := by
  obtain ⟨ε, hs, he⟩ := T.signed μ D ha hi hb e
  rw [he, map_smul, ← target] at derived
  have hnext := A.next_zero derived (by rw [map_smul, hz, smul_zero])
  let H := A.diagram hL hM (Function.Embedding.refl U) k ε _ _ rfl rfl derived hnext
  rw [H.positive_sign hk hm j hs, one_smul] at derived
  exact derived

end StableSubspace
end Langlands.Endoscopy.ECR
