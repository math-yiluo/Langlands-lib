import Langlands.BaseChange.TwistedCharacter.SupportSelection

/-! # Finitely many invariant twist orbits over an exact cuspidal support -/

noncomputable section

namespace Langlands.BaseChange

open CategoryTheory GeneralLinear Classification PadicField.TopologicalData

universe u v z

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} (T : E.TopologicalData)
  {F : Type u} [Field F] [TopologicalSpace F] [Algebra F E.Carrier]
  (σ : E.Carrier ≃ₐ[F] E.Carrier)

/-- Above the determinant-twist orbit of one exact cuspidal support, the
admissible irreducible σ-stable representations lie in finitely many invariant
unramified twist orbits. -/
def ExactSupportTwistFinitenessStatement : Prop :=
  letI := T.topology
  IsModuleTopology F E.Carrier →
    ∀ (n : ℕ), 0 < n →
      ∀ (s : Multiset (CuspidalDatum.{z,v} T)), (s.map CuspidalDatum.rank).sum = n →
        ∃ S : Finset (SmoothRep.{0,v,z} ℂ (GeneralLinear n E.Carrier)),
          (∀ Q ∈ S, Q.IsAdmissible ∧ Q.IsIrreducible ∧
            IsSigmaStable σ n Q.representation) ∧
          ∀ (W : Type z) [AddCommGroup W] [Module ℂ W]
            (π : Representation ℂ (GeneralLinear n E.Carrier) W),
              IsAdmissible π → π.IsIrreducible → IsSigmaStable σ n π →
              supportTwistSelection T n s W π →
              ∃ Q ∈ S, IsUnramifiedTwistOf (entrywiseAut σ n) Q.representation π

set_option maxHeartbeats 600000 in
/-- Use the composition factors of finitely many cuspidal products at the exact
support and choose their admissible σ-stable realizations in the given carrier
universe. -/
theorem exactSupportTwistFiniteness : ExactSupportTwistFinitenessStatement.{u,v,z} T σ := by
  classical
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro hModule n hn s hrank
  let := hModule
  let := T.generalLinearTopologicalGroup n
  let := LocalFieldTopology.generalLinear_t2Space E.Carrier n
  let := LocalFieldTopology.generalLinear_locallyCompactSpace E.Carrier n
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E.Carrier n
  obtain ⟨I, _, P, hP, hcover⟩ := exists_finite_cuspidalProducts_covering T hn s hrank
  let J (i : I) := SmoothRep.IrreducibleGrothendieckProof.chosenSeries ⟨P i, hP i⟩
  let C := Σ i, Fin (J i).1
  let D (j : C) := SmoothRep.IrreducibleGrothendieckProof.gradedSmooth (J j.1).2.val j.2
  let R (j : C) (Q : SmoothRep.{0,v,z} ℂ (GeneralLinear n E.Carrier)) : Prop :=
    Q.IsAdmissible ∧ Q.IsIrreducible ∧ IsSigmaStable σ n Q.representation ∧
      Nonempty (Q.representation.Equiv (D j).representation)
  let C' := {j : C // ∃ Q, R j Q}
  let Q (j : C') := j.property.choose
  have hQ (j : C') := j.property.choose_spec
  refine ⟨Finset.univ.image Q, ?_, ?_⟩
  · intro A hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨(hQ j).1, (hQ j).2.1, (hQ j).2.2.1⟩
  · intro W _ _ π hπ hi hσ hsel
    obtain ⟨hs, c, hS⟩ := hsel
    let θ := entrywiseAut σ n
    let ψ := determinantUnramified E.Carrier n c
    have hψ : IsUnramifiedCharacter ψ := isUnramifiedCharacter_determinantUnramified E.Carrier n c
    have hψσ (g : GeneralLinear n E.Carrier) : ψ (θ g) = ψ g :=
      determinantUnramified_entrywiseAut E.Carrier σ n c g
    let ρ := twist ψ π
    have hρ : IsAdmissible ρ := (isAdmissible_twist_iff ψ π hψ.isOpen_ker).mpr hπ
    let A := SmoothRep.of ρ hρ.1
    have hAi : A.IsIrreducible := (isIrreducible_twist_iff ψ π).mpr hi
    have hAσ : IsSigmaStable σ n A.representation :=
      ⟨twistTwistedIntertwiner θ ψ hψσ hσ.some⟩
    obtain ⟨i, _, ⟨U, V, ⟨e⟩⟩⟩ := hcover _ hS
    obtain ⟨k, ⟨e'⟩⟩ := simpleSubquotientFactor ℂ (GeneralLinear n E.Carrier)
      (P i) (J i).1 (J i).2.val (J i).2.property A U V hAi
      ⟨(universeLiftEquiv.{v} ρ).trans (SmoothRep.equivOfIso e)⟩
    let j : C' := ⟨⟨i, k⟩, A, hρ, hAi, hAσ, ⟨e'⟩⟩
    let eQ := (hQ j).2.2.2.some
    have eA : A.representation.Equiv (Q j).representation := e'.trans eQ.symm
    have et := twistEquiv ψ⁻¹ eA
    rw [show twist ψ⁻¹ A.representation = π from twist_inv_twist ψ π] at et
    refine ⟨Q j, Finset.mem_image_of_mem _ (Finset.mem_univ j), ψ⁻¹, hψ.inv, ?_, ⟨et⟩⟩
    intro g
    change (ψ (θ g))⁻¹ = (ψ g)⁻¹
    rw [hψσ]

end Langlands.BaseChange
