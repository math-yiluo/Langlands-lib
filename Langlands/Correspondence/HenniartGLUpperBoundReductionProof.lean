import Langlands.Correspondence.HenniartGLUpperBoundReductionStatement
import Langlands.Correspondence.BushnellKutzkoLabelCountProof
import Langlands.LocalField.Normalization.Proof

/-!
# Proof of the supercuspidal stratum upper bound from maximal simple types

`supercuspidalStratumUpperBoundReduction` proves
`Langlands.Henniart.SupercuspidalStratumUpperBoundReductionStatement`: the four
Bushnell–Kutzko statements on maximal simple types imply input (I1),
`SupercuspidalStratumUpperBoundStatement`. This is the counting argument of Remark
`rem:upper` of the numerical local Langlands route note. Each orbit of the refined stratum
is sent to the label of a maximal simple type contained in a chosen class of the orbit;
the map is injective, and `bushnellKutzkoLabelCount` counts the labels.
-/

namespace Langlands.Henniart.UpperBoundReduction

open Langlands.BushnellKutzko Langlands.Henniart.Numerical Langlands.VirtualRepresentation

universe uK uV uT

section
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p)

/-- The residue cardinality used by the label bound, formed with the canonical valuative
relation of `K`, is `K.canonicalTopologicalData.residueCardinality`. -/
theorem residueCard_eq :
    letI := K.canonicalTopologicalData.valuativeRel
    Nat.card (IsLocalRing.ResidueField ↥(Valuation.integer (ValuativeRel.valuation K.Carrier))) =
      K.canonicalTopologicalData.residueCardinality := rfl

/-- The unramified twist of orbit basis elements acts on the class by
`supercuspidalUnramifiedTwist`. -/
theorem twist_eq (k : ℕ) (z : ℂˣ)
    (π : Correspondence.SupercuspidalAutomorphicClass.{uK, uV} K k.succPNat) :
    PadicSupercuspidal.unramifiedTwistBasisEquiv K z ⟨k.succPNat, π⟩ =
      ⟨k.succPNat, supercuspidalUnramifiedTwist K k z π⟩ := rfl

/-- A supercuspidal class has at most one Swan exponent. -/
theorem swan_unique {k : ℕ} {π : Correspondence.SupercuspidalAutomorphicClass.{uK, uV} K k.succPNat}
    {s s' : ℕ} (h : HasSupercuspidalSwan K π s) (h' : HasSupercuspidalSwan K π s') : s = s' := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨a', ha', rfl⟩ := h'
  have : (a : WithTop ℕ) = a' := ha.symm.trans ha'
  have : a = a' := WithTop.coe_injective this
  subst this; rfl

/-- The residue cardinality of a `p`-adic field is a prime power. -/
theorem residueCard_isPrimePow : IsPrimePow K.canonicalTopologicalData.residueCardinality := by
  rw [K.canonicalTopologicalData.residueCardinality_eq_pow]
  exact (Nat.Prime.isPrimePow (Fact.out)).pow K.canonicalTopologicalData.residueDegree_pos.ne'

end

/-- Existence of maximal simple types in supercuspidal classes, the invariants they
determine, the unramified twists between classes containing conjugate types and the
labelling of conjugacy classes of maximal simple types together bound the refined
supercuspidal orbit stratum `S_K(k + 1, s, f)` by `polarPartCount q (k + 1) f s`. -/
theorem supercuspidalStratumUpperBoundReduction :
    SupercuspidalStratumUpperBoundReductionStatement.{uK, uV, uT} := by
  intro hA1 hA2 hA3 hQ3 p _ K k s f
  let := K.canonicalTopologicalData.topology
  let := K.canonicalTopologicalData.valuativeRel
  let := K.canonicalTopologicalData.localField
  have hq := residueCard_isPrimePow K
  obtain ⟨hQa, hQb⟩ := hQ3 K.Carrier (k + 1) (by omega)
  set S := supercuspidalRefinedStratum.{uK, uV} K k s f with hS
  have hmem : ∀ c : S, ∃ π : Correspondence.SupercuspidalAutomorphicClass.{uK, uV} K k.succPNat,
      PadicSupercuspidal.unramifiedOrbitClass K ⟨k.succPNat, π⟩ = c.1 ∧
        HasSupercuspidalSwan K π s ∧ supercuspidalTorsionNumber K π = f := fun c => c.2
  choose π hπ using hmem
  have key : ∀ c c' : S, (∃ z, supercuspidalUnramifiedTwist K k z (π c) = π c') → c = c' := by
    rintro c c' ⟨z, hz⟩
    apply Subtype.ext
    rw [← (hπ c).1, ← (hπ c').1, ← hz]
    exact (PadicSupercuspidal.unramifiedOrbitClass_twist K z ⟨k.succPNat, π c⟩).symm
  rcases S.eq_empty_or_nonempty with hE | ⟨c0, hc0⟩
  · rw [hE, Set.encard_empty]; exact bot_le
  rcases Nat.eq_zero_or_pos s with hs0 | hs1
  · -- level zero
    subst hs0
    have hx : ∀ c : S, ∃ x ∈ glMaximalLevelZeroSimpleTypes.{uK, uT} (k + 1) K.Carrier,
        SupercuspidalClassContainsType K (π c) x.2 := by
      intro c
      rcases hA1 p K k (π c) with ⟨t, m, ht1, htd, hm1, x, hxT, hxc⟩ | h
      · obtain ⟨-, -, hsw⟩ := (hA2 p K k (π c)).1 t m ht1 hm1 x hxT hxc
        have h0 := swan_unique K hsw (hπ c).2.1
        have hpos : 0 < (k + 1) / t := Nat.div_pos (Nat.le_of_dvd (by omega) htd) (by omega)
        exact absurd h0 (Nat.mul_ne_zero (by omega) (by omega))
      · exact h
    choose x hxT hxc using hx
    have hf : f = k + 1 := by
      have := ((hA2 p K k (π ⟨c0, hc0⟩)).2 (x ⟨c0, hc0⟩) (hxT _) (hxc _)).1
      rw [← (hπ ⟨c0, hc0⟩).2.2, this]
    subst hf
    obtain ⟨L₀, hL₀⟩ := hQb
    let g : S → degenerateLabelSet (k + 1) K.canonicalTopologicalData.residueCardinality :=
      fun c => L₀ ⟨x c, hxT c⟩
    have hg : Function.Injective g := by
      intro c c' hcc
      have hconj := hL₀ _ _ hcc
      exact key c c' (hA3 p K k (x c) (x c') (Or.inr (hxT c)) hconj (π c) (π c') (hxc c) (hxc c'))
    calc S.encard = ENat.card S := rfl
      _ ≤ ENat.card (degenerateLabelSet (k + 1) K.canonicalTopologicalData.residueCardinality) :=
          ENat.card_le_card_of_injective hg
      _ = _ := (bushnellKutzkoLabelCount _ hq (k + 1) (k + 1) (by omega) (by omega) dvd_rfl).2
  · -- positive depth
    have hx : ∀ c : S, ∃ t m : ℕ, 1 ≤ t ∧ t ∣ k + 1 ∧ 1 ≤ m ∧ (k + 1) / t = f ∧ m * f = s ∧
        ∃ x ∈ glMaximalSimpleTypesAt.{uK, uT} (k + 1) K.Carrier t m,
          SupercuspidalClassContainsType K (π c) x.2 := by
      intro c
      rcases hA1 p K k (π c) with ⟨t, m, ht1, htd, hm1, x, hxT, hxc⟩ | ⟨x, hxT, hxc⟩
      · obtain ⟨-, htors, hsw⟩ := (hA2 p K k (π c)).1 t m ht1 hm1 x hxT hxc
        have hf : (k + 1) / t = f := htors.symm.trans (hπ c).2.2
        have hsm : m * ((k + 1) / t) = s := swan_unique K hsw (hπ c).2.1
        exact ⟨t, m, ht1, htd, hm1, hf, hf ▸ hsm, x, hxT, hxc⟩
      · obtain ⟨-, hsw⟩ := (hA2 p K k (π c)).2 x hxT hxc
        have := swan_unique K hsw (hπ c).2.1
        omega
    obtain ⟨t0, m0, ht01, ht0d, hm01, hf0, hs0, -⟩ := hx ⟨c0, hc0⟩
    have hfpos : 1 ≤ f := by
      rw [← hf0]; exact Nat.div_pos (Nat.le_of_dvd (by omega) ht0d) (by omega)
    have hfd : f ∣ k + 1 := by rw [← hf0]; exact Nat.div_dvd_of_dvd ht0d
    have hfs : f ∣ s := ⟨m0, by rw [← hs0, mul_comm]⟩
    have hT : ∀ c : S, ∃ x ∈ glMaximalSimpleTypesAt.{uK, uT} (k + 1) K.Carrier ((k + 1) / f) (s / f),
        SupercuspidalClassContainsType K (π c) x.2 := by
      intro c
      obtain ⟨t, m, ht1, htd, hm1, hf, hsm, x, hxT, hxc⟩ := hx c
      have ht : (k + 1) / f = t := by rw [← hf]; exact Nat.div_div_self htd (by omega)
      have hm : s / f = m := by rw [← hsm]; exact Nat.mul_div_cancel m (by omega)
      rw [ht, hm]; exact ⟨x, hxT, hxc⟩
    choose x hxT hxc using hT
    have hm1 : 1 ≤ s / f := Nat.div_pos (Nat.le_of_dvd hs1 hfs) (by omega)
    have ht1 : 1 ≤ (k + 1) / f := Nat.div_pos (Nat.le_of_dvd (by omega) hfd) (by omega)
    obtain ⟨L, hLe, hL⟩ := hQa ((k + 1) / f) (s / f) ht1 (Nat.div_dvd_of_dvd hfd) hm1
    have hdd : (k + 1) / ((k + 1) / f) = f := Nat.div_div_self hfd (by omega)
    let g : S → {y ∈ extendedLabelSet (s / f) ((k + 1) / f) f
        K.canonicalTopologicalData.residueCardinality | y.1.e = 1} :=
      fun c => ⟨(L ⟨x c, hxT c⟩).1, by
        have h : (L ⟨x c, hxT c⟩).1 ∈ extendedLabelSet (s / f) ((k + 1) / f)
            ((k + 1) / ((k + 1) / f)) K.canonicalTopologicalData.residueCardinality :=
          (L ⟨x c, hxT c⟩).2
        refine ⟨?_, hLe _⟩
        generalize (L ⟨x c, hxT c⟩).1 = y at h ⊢
        rw [hdd] at h
        exact h⟩
    have hg : Function.Injective g := by
      intro c c' hcc
      have h1 : (g c).1 = (g c').1 := by rw [hcc]
      have hcc' : L ⟨x c, hxT c⟩ = L ⟨x c', hxT c'⟩ := Subtype.ext h1
      have hconj := hL _ _ hcc'
      exact key c c' (hA3 p K k (x c) (x c') (Or.inl ⟨_, _, ht1, hm1, hxT c⟩) hconj (π c) (π c')
        (hxc c) (hxc c'))
    calc S.encard = ENat.card S := rfl
      _ ≤ ENat.card {y ∈ extendedLabelSet (s / f) ((k + 1) / f) f
            K.canonicalTopologicalData.residueCardinality | y.1.e = 1} :=
          ENat.card_le_card_of_injective hg
      _ = _ := (bushnellKutzkoLabelCount _ hq (k + 1) f (by omega) hfpos hfd).1 (s / f) hm1
      _ = _ := by rw [Nat.mul_div_cancel' hfs]

end Langlands.Henniart.UpperBoundReduction
