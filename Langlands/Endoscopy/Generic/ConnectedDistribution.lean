import Langlands.Endoscopy.Generic.Connected
import Langlands.Endoscopy.Packet.SpComparison
import Langlands.Endoscopy.Packet.EvenComparison

/-! # Connected signs and character sums on the identity component -/

namespace Langlands.Endoscopy.Generic
open Packet ECR
open scoped Classical

universe u v w i g r o b t j

variable {C : Catalog.{u,v,w}} (P : Parameter.{u,v,w,i} C)

private theorem presentsIdentity (hne : C.kind P.group ≠ .evenO)
    (hz : C.kind P.group = .symplectic → P.family.det (z P.I) = 1) :
    PresentsConnected P (AddMonoidHom.id P.family.Full) := by
  refine ⟨Function.injective_id, fun y => ⟨fun _ => ?_, fun _ => ⟨y, rfl⟩⟩⟩
  by_cases hsp : C.kind P.group = .symplectic
  · obtain ⟨E, hE⟩ := spComparison P.family (hz hsp)
    obtain ⟨x, rfl⟩ := E.surjective y
    rw [hE]
    obtain ⟨s, rfl⟩ := (P.family.relations.comap P.family.plus.subtype).mkQ_surjective x
    exact ⟨s.val, fun _ => s.property, rfl⟩
  · obtain ⟨s, rfl⟩ := P.family.centralRelations.mkQ_surjective y
    exact ⟨s, fun h => (h.elim hsp hne).elim, rfl⟩

private theorem presentsEven (he : C.kind P.group = .evenO)
    (hz : P.family.det (z P.I) = 0) :
    PresentsConnected P (P.family.evenMap hz).toAddMonoidHom := by
  obtain ⟨E, hE⟩ := (evenComparison P.family hz).1
  constructor
  · intro x y h
    apply E.injective
    exact Subtype.ext ((hE x).trans (h.trans (hE y).symm))
  · intro y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨s, rfl⟩ := (P.family.centralRelations.comap P.family.plus.subtype).mkQ_surjective x
      exact ⟨s.val, fun _ => s.property, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Submodule.Quotient.mk (⟨s, hs (.inr he)⟩ : P.family.plus), rfl⟩

/-- Connected sign presentations, nonzero lifts and the normalized restriction
of both tempered packet sums. -/
theorem connectedDistribution : ConnectedDistributionStatement.{u,v,w,i,g,r,o,b,t,j} := by
  intro C P
  refine ⟨presentsIdentity P, presentsEven P, ?_⟩
  intro B _ q hq
  constructor
  · intro x hx
    obtain ⟨s, hs, he⟩ := (hq.2 (q x)).mp ⟨x, rfl⟩
    exact ⟨s, hs, he, fun h => hx (hq.1 (he.symm.trans (h.trans (map_zero q).symm)))⟩
  intro S R Irr Q ρ hArthur hpair f θ hres
  have hindex : ((C.kind P.group).index : ℂ) ≠ 0 := by
    cases C.kind P.group <;> norm_num [Kind.index]
  have weighted (s : A P.I) (x : B) (he : P.family.centralRelations.mkQ s = q x) :
      S.distribution P R s f.val = ∑ a, Q.pairing a x * θ a := by
    rw [Spectrum.distribution, hArthur, add_zero, he, inv_mul_eq_iff_eq_mul₀ hindex,
      ← Fintype.sum_fiberwise ρ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_left_comm _ (Q.pairing a x), ← hres a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hpair, d.property]
  constructor
  · simpa only [Spectrum.connectedValue, AddChar.map_zero_eq_one, one_mul] using
      weighted 0 0 ((map_zero _).trans (map_zero q).symm)
  · intro s x hs he
    refine ⟨?_, weighted s x he⟩
    intro heven
    exact ⟨fun _ => f.property, fun h => (h (hs (.inr heven))).elim⟩

end Langlands.Endoscopy.Generic
