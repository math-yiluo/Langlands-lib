import Langlands.Endoscopy.TwistedTransferFactor.MatchingOrbit
import Langlands.Endoscopy.TwistedTransferFactor.DiscriminantProof
import Langlands.Endoscopy.SimultaneousTransfer.NormalizerRegular

/-! # Transport of matching equations and regularity -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer

universe u

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H}

section Chart
variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

private theorem moveStrong (N : NormData α θ) {d e} (h : geometricConjugate θ d e) :
    N.Strong d → N.Strong e := by
  obtain ⟨z, hz⟩ := h
  rintro ⟨p, ⟨t, x, y, hx, hy⟩, m⟩
  refine ⟨p, ⟨t, x, y * z, hx, ?_⟩, m⟩
  rw [TwistedSpace.conj_mul, hy, hz]

private theorem moveRelation (N : NormData α θ) {d e} (h : geometricConjugate θ d e)
    {p q} (k : geometricConjugate α p q) : N.Related d p → N.Related e q := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨w, hw⟩ := k
  rintro ⟨t, x, y, hx, hy⟩
  refine ⟨t, x * w, y * z, ?_, ?_⟩
  · rw [TwistedSpace.conj_mul, hx, hw]
  · rw [TwistedSpace.conj_mul, hy, hz]

end Chart

theorem rational_geometric (α : G ≅ G) (x p : rationalPoints G) :
    geometricConjugate α p ((rationalTwist α).conj x p) := by
  exact (StableRepresentatives.geometricConjugate_iff α _ _).mpr
    ⟨_, (StableRepresentatives.conj_ext α x p).symm⟩

private theorem regular_conj_iff (α : G ≅ G) (x p : rationalPoints G) :
    Nonempty (RegularModel α p) ↔ Nonempty (RegularModel α ((rationalTwist α).conj x p)) := by
  have move (g a : rationalPoints G) (m : RegularModel α a) :=
    m.transport (G.innerIso g) (adjointAt_conj α g a)
  refine ⟨fun ⟨m⟩ => ⟨move x p m⟩, fun ⟨m⟩ => ?_⟩
  have h := move x⁻¹ _ m
  rw [← TwistedSpace.conj_mul, mul_inv_cancel, TwistedSpace.conj, inv_one,
    TwistedSpace.one_left, TwistedSpace.right_one] at h
  exact ⟨h⟩

theorem matchingOrbit : MatchingOrbitStatement.{u} := by
  intro F _ G H J _ _ α θ φ N E
  have strong {d e} (h : geometricConjugate θ d e) : N.Strong d ↔ N.Strong e :=
    ⟨moveStrong N h, moveStrong N h.symm⟩
  have rel {d e} (h : geometricConjugate θ d e) {p q} (k : geometricConjugate α p q) :
      N.Related d p ↔ N.Related e q := ⟨moveRelation N h k, moveRelation N h.symm k.symm⟩
  refine ⟨fun _ _ h => ⟨strong h, fun _ _ => rel h⟩, ?_⟩
  intro δ ε c hc
  have h := geometric_project E _ _ hc
  rw [project_translate] at h
  have rows : δ ∈ N.rows E ↔ ε ∈ N.rows E := strong h
  refine ⟨rows, ?_, ?_⟩
  · intro p q k
    exact and_congr rows (and_congr (iff_of_true p.property q.property) (rel h k))
  · intro x p
    exact and_congr rows (and_congr (regular_conj_iff α x p) (rel h (rational_geometric α x p)))

end Langlands.Endoscopy.TwistedTransferFactor
