import Langlands.Endoscopy.ECR.TwistedExtension
import Langlands.Endoscopy.ArthurQuotientProof

/-! # Normalized quotient extensions and factors of order at most one -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet DerivativeRank MeasureTheory BaseChange HarmonicAnalysis Whittaker
universe u v w i g r o t z a b c

variable {G : Type a} [Group G] {θ : MulAut G}
    {V : Type b} [AddCommGroup V] [Module ℂ V] {W : Type c} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {π : Representation ℂ G W}

namespace TwistedExtension
variable {N : Subgroup G} {χ : N →* ℂˣ} {Ω : functionals N χ ρ}

/-- Descend the action from the generic module. The resulting extension is
characterized by compatibility with maps out of that module. -/
def ofQuotient (T : WhittakerTwist θ ρ Ω) (hT : Function.Involutive T.op)
    (q : ρ.IntertwiningMap π) (hq : Function.Surjective q)
    (hm : ∀ r : ρ.IntertwiningMap π, ∃ a : ℂ, ∀ x, r x = a • q x)
    (S : W ≃ₗ[ℂ] W) (hS : ∀ g y, S (π g y) = π (θ g) (S y)) :
    {A : TwistedExtension θ π // ∀ (r : ρ.IntertwiningMap π) x, A.op (r x) = r (T.op x)} := by
  have h := (arthurQuotient θ ρ π T hT q hq hm S hS).exists
  exact ⟨⟨h.choose, h.choose_spec.2.1, h.choose_spec.1⟩, h.choose_spec.2.2⟩

/-- Compatibility with even a single surjection determines the action. -/
theorem op_eq_of_quotient (T : WhittakerTwist θ ρ Ω)
    (q : ρ.IntertwiningMap π) (hq : Function.Surjective q) (A B : TwistedExtension θ π)
    (hA : ∀ x, A.op (q x) = q (T.op x)) (hB : ∀ x, B.op (q x) = q (T.op x)) : A.op = B.op := by
  ext y
  obtain ⟨x,rfl⟩ := hq y
  exact (hA x).trans (hB x).symm

end TwistedExtension

namespace Spectrum.SmallFactor
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

/-- Construct a factor from the underlying group equivalence and realization
of the two twisted characters. There is no sign to choose. -/
def ofExtensions {P Q : Parameter.{u,v,w,i} C}
    {L : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P} {M : Spectrum.PacketAt.{u,v,w,i,g,r,o} S Q}
    (copies : Finset P.I) (hk : copies.card ≤ 1) (hm : M.MultiplicityFree) (j : M.Occ)
    {U : Type t} {F : Module.End ℕ (U →₀ ℕ)} {src : S.Irr P.group ↪ U} {tgt : S.Irr Q.group ↪ U}
    (A : StableSubspace.{z,t} F) (start : packet src L ∈ A.stable) (finish : packet tgt M ∈ A.stable)
    (T : TwistedExtension θ ρ) (D : TwistedExtension θ π) (ha : IsAdmissible ρ)
    (hi : ρ.IsIrreducible) (hb : IsAdmissible π) (e : ρ.Equiv π)
    (ι : Distribution G →ₗ[ℂ] A.W)
    (target : A.T ⟨packet tgt M, finish⟩ = ι (twistedDistribution μ ρ ha T.op.toLinearMap))
    (derived : divided A.K copies.card (A.T ⟨packet src L, start⟩) =
      ι (twistedDistribution μ π hb D.op.toLinearMap))
    (hz : A.K (A.T ⟨packet tgt M, finish⟩) = 0) : SmallFactor.{u,v,w,i,g,r,o,t,z} S := by
  have he := A.top_of_extensions μ start finish hk hm j T D ha hi hb e ι target derived hz
  exact ⟨P, Q, L, M, copies, hk, hm, j, U, F, src, tgt, A, start, finish, 1,
    Or.inl rfl, by rw [he, one_smul], A.next_zero he hz⟩

end Spectrum.SmallFactor
end Langlands.Endoscopy.ECR
