import Langlands.Endoscopy.SimultaneousTransfer.MatchingRows
import Langlands.Endoscopy.SimultaneousTransfer.StableRepresentatives
import Langlands.Endoscopy.Weighted.MatchingFibresCount
import Langlands.GroupScheme.Rational.LocalToricComponentH1
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme Weighted.MatchingFibresCount

universe u

variable {F : Type u} [Field F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} (N : NormData α θ) (E : Auxiliary θ φ)

/-- A finite covering by rational orbits gives representatives in the locus itself,
even if the points used for the covering are outside it. -/
theorem NormData.representatives_of_cover (δ : Regular φ) {n : ℕ}
    (s : Fin n → rationalPoints G)
    (cover : ∀ q ∈ N.locus E δ, ∃ i, ∃ x, (rationalTwist α).conj x (s i) = q) :
    Nonempty (N.Representatives E δ) := by
  classical
  let B := rationalTwist α
  let L := N.locus E δ
  let R : Setoid L := {
    r := fun p q => B.IsConjugate ⊤ p.val q.val
    iseqv := ⟨fun p => ⟨1, Subgroup.mem_top _, conj_one B p.val⟩,
      fun h => isConjugate_symm B h, fun h k => isConjugate_trans B h k⟩ }
  have h (a : Quotient R) : ∃ i, B.IsConjugate ⊤ (s i) a.out.val := by
    obtain ⟨i, x, hx⟩ := cover _ a.out.property
    exact ⟨i, x, Subgroup.mem_top _, hx⟩
  choose i hi using h
  have : Finite (Quotient R) := Finite.of_injective i (by
    intro a b hab
    have ha := hi a
    rw [hab] at ha
    exact (Quotient.out_eq a).symm.trans ((Quotient.sound (s := R)
      (isConjugate_trans B (isConjugate_symm B ha) (hi b))).trans (Quotient.out_eq b)))
  let rep (a : Quotient R) : Regular α := ⟨a.out.val, a.out.property.2.1⟩
  let t := (Set.finite_range rep).toFinset
  have ht (p : Regular α) : p ∈ t ↔ ∃ a, rep a = p := Set.Finite.mem_toFinset _
  refine ⟨⟨t, ⟨?_, ?_, ?_⟩⟩⟩
  · rintro ⟨p, hp⟩
    obtain ⟨a, rfl⟩ := (ht p).mp hp
    exact a.out.property
  · intro p hp
    let a := Quotient.mk R (⟨p, hp⟩ : L)
    exact ⟨⟨rep a, (ht _).mpr ⟨a, rfl⟩⟩, Quotient.exact (Quotient.out_eq a)⟩
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ hconj
    obtain ⟨a, rfl⟩ := (ht p).mp hp
    obtain ⟨b, rfl⟩ := (ht q).mp hq
    have e : a = b := (Quotient.out_eq a).symm.trans
      ((Quotient.sound (s := R) (a := a.out) (b := b.out) hconj).trans (Quotient.out_eq b))
    exact Subtype.ext (congrArg rep e)

/-- Finitely many rational twisted conjugacy classes contribute to each matching row. -/
theorem matchingFinite : MatchingFiniteStatement.{u} := by
  intro norm k _ _ _ _ _ A B C _ _ α θ φ _ N E δ
  by_cases h : (N.locus E δ.val).Nonempty
  · obtain ⟨p, hp⟩ := h
    obtain ⟨m⟩ := hp.2.1
    have : Smooth A.X.hom :=
      (IsConnectedReductive.of_fieldExtension (k := k) (K := AlgebraicClosure k)
        (G := A) N.chart.P.isConnectedReductive).smooth
    obtain ⟨n, s, _, cover⟩ := StableRepresentatives.exists_finite_family α p m.represents
      (localToricComponentH1Finiteness k (AlgebraicClosure k) m.Z m.commutative m.torus)
    apply N.representatives_of_cover E δ.val s
    intro q hq
    apply cover q
    exact norm _ _ _ _ N.chart N.weyl _ _ _ hp.2.2 hq.2.2
  · exact N.representatives_of_cover E δ.val (Fin.elim0 : Fin 0 → rationalPoints A)
      (fun q hq => (h ⟨q, hq⟩).elim)

end Langlands.Endoscopy.SimultaneousTransfer
