import Langlands.JacquetLanglands.TransferInputs.TwoPlaceReduction
import Langlands.Representation.Smooth.IrreducibleRealization

/-! # Grouping a finite two-place character identity -/

noncomputable section

namespace Langlands.JacquetLanglands

open Classification

universe u uV uW

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {D : Type u} [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] [IsModuleTopology F D]
  {F₂ : Type} [Field F₂] [ValuativeRel F₂] [TopologicalSpace F₂]
  [IsNonarchimedeanLocalField F₂] [CharZero F₂]
  {D₂ : Type} [DivisionRing D₂] [Algebra F₂ D₂] [FiniteDimensional F₂ D₂]
  [Algebra.IsCentral F₂ D₂] [TopologicalSpace D₂] [IsModuleTopology F₂ D₂]

/-- Group a finite weighted product of division characters by its first factor
and then, within each group, by its second factor. The resulting multiplicities
are positive and the group containing the distinguished term is retained. -/
theorem hasTwoPlaceCharacterIdentity_of_finite_family {n : ℕ}
    (hn₂ : Module.finrank F₂ D₂ = n ^ 2)
    (π₁ : SmoothRep.{0, u, uV} ℂ (GeneralLinear n F))
    (π₂ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear n F₂))
    (h₁ : IsSquareIntegrable π₁.representation) (h₂ : IsSquareIntegrable π₂.representation)
    (hπ₁ : π₁.representation.IsIrreducible) (hπ₂ : π₂.representation.IsIrreducible)
    {I : Type} [Fintype I]
    (τ : I → SmoothRep.{0, u, uW} ℂ Dˣ) (σ : I → SmoothRep.{0, 0, 0} ℂ D₂ˣ)
    (hτ : ∀ i, IsAdmissible (τ i).representation)
    (hσ : ∀ i, IsAdmissible (σ i).representation)
    (hτirr : ∀ i, (τ i).representation.IsIrreducible)
    (hσirr : ∀ i, (σ i).representation.IsIrreducible)
    (m : I → ℕ) (hm : ∀ i, 0 < m i)
    (i₀ : I) (B : SmoothRep.{0, u, uW} ℂ Dˣ)
    (hB : Nonempty ((τ i₀).representation.Equiv B.representation))
    (htriv : Nonempty ((σ i₀).representation.Equiv (Representation.trivial ℂ D₂ˣ ℂ))) :
    haveI := generalLinear_t2Space F n
    haveI := generalLinear_locallyCompactSpace F n
    haveI := generalLinear_totallyDisconnectedSpace F n
    haveI := units_isTopologicalGroup F D
    haveI := units_t2Space F D
    haveI := units_locallyCompactSpace F D
    haveI := units_totallyDisconnectedSpace F D
    haveI := generalLinear_t2Space F₂ n
    haveI := generalLinear_locallyCompactSpace F₂ n
    haveI := generalLinear_totallyDisconnectedSpace F₂ n
    haveI := units_isTopologicalGroup F₂ D₂
    haveI := units_t2Space F₂ D₂
    haveI := units_locallyCompactSpace F₂ D₂
    haveI := units_totallyDisconnectedSpace F₂ D₂
    (∀ (x : GeneralLinear n F) (x' : Dˣ) (y : GeneralLinear n F₂) (y' : D₂ˣ),
      Corresponds F D x x' → Corresponds F₂ D₂ y y' →
      ∃ (a b : ℂ) (c d : I → ℂ),
        HasCharacterValue π₁.representation h₁.isAdmissible x a ∧
        HasCharacterValue π₂.representation h₂.isAdmissible y b ∧
        (∀ i, HasCharacterValue (τ i).representation (hτ i) x' (c i)) ∧
        (∀ i, HasCharacterValue (σ i).representation (hσ i) y' (d i)) ∧
        a * b = ∑ i, c i * ((m i : ℂ) * d i)) →
    HasTwoPlaceCharacterIdentity.{u, uV, uW} (F := F) n B := by
  classical
  have := generalLinear_t2Space F n
  have := generalLinear_locallyCompactSpace F n
  have := generalLinear_totallyDisconnectedSpace F n
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  have := generalLinear_t2Space F₂ n
  have := generalLinear_locallyCompactSpace F₂ n
  have := generalLinear_totallyDisconnectedSpace F₂ n
  have := units_isTopologicalGroup F₂ D₂
  have := units_t2Space F₂ D₂
  have := units_locallyCompactSpace F₂ D₂
  have := units_totallyDisconnectedSpace F₂ D₂
  intro hid
  let s₁ : Setoid I := Setoid.ker fun i => SmoothRep.irreducibleIsoClass (τ i) (hτirr i)
  let Q := Quotient s₁
  let qIndex : I → Q := Quotient.mk s₁
  let first : Q → I := Quotient.out
  have hfirst (q : Q) : qIndex (first q) = q := Quotient.out_eq q
  let Iq (q : Q) := {i : I // qIndex i = q}
  let s₂ (q : Q) : Setoid (Iq q) :=
    Setoid.ker fun i => SmoothRep.irreducibleIsoClass (σ i.val) (hσirr i.val)
  let K (q : Q) := Quotient (s₂ q)
  let kIndex (q : Q) : Iq q → K q := Quotient.mk (s₂ q)
  let second (q : Q) : K q → Iq q := Quotient.out
  have hsecond (q : Q) (k : K q) : kIndex q (second q k) = k := Quotient.out_eq k
  let : Fintype Q := Fintype.ofFinite Q
  let : ∀ q, Fintype (K q) := fun q => Fintype.ofFinite (K q)
  let mult (q : Q) (k : K q) := ∑ i : {i : Iq q // kIndex q i = k}, m i.val.val
  have hmult (q : Q) (k : K q) : 0 < mult q k := by
    let i : {i : Iq q // kIndex q i = k} := ⟨second q k, hsecond q k⟩
    exact lt_of_lt_of_le (hm i.val.val)
      (Finset.single_le_sum (f := fun j : {i : Iq q // kIndex q i = k} => m j.val.val)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
  have efirst (q : Q) (i : Iq q) :
      Nonempty ((τ (first q)).representation.Equiv (τ i.val).representation) :=
    (SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv _ _).mp
      (Quotient.exact ((hfirst q).trans i.property.symm))
  have esecond (q : Q) (k : K q) (i : {i : Iq q // kIndex q i = k}) :
      Nonempty ((σ (second q k).val).representation.Equiv (σ i.val.val).representation) :=
    (SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv _ _).mp
      (Quotient.exact ((hsecond q k).trans i.property.symm))
  let q₀ := qIndex i₀
  let j₀ : Iq q₀ := ⟨i₀, rfl⟩
  let k₀ := kIndex q₀ j₀
  refine ⟨F₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    D₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hn₂, π₁, π₂, h₁, h₂, Q, inferInstance, fun q => τ (first q), fun q => hτ (first q),
    K, inferInstance, fun q k => σ (second q k).val, fun q k => hσ (second q k).val,
    mult, q₀, k₀, hπ₁, hπ₂, fun q => hτirr (first q), fun q k => hσirr (second q k).val,
    ?_, ?_, hmult, ?_, ?_, ?_⟩
  · intro q r hqr he
    apply hqr
    exact (hfirst q).symm.trans ((Quotient.sound
      ((SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv _ _).mpr he)).trans (hfirst r))
  · intro q k l hkl he
    apply hkl
    exact (hsecond q k).symm.trans ((Quotient.sound
      ((SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv _ _).mpr he)).trans (hsecond q l))
  · exact ⟨(efirst q₀ j₀).some.trans hB.some⟩
  · exact ⟨(esecond q₀ k₀ ⟨j₀, rfl⟩).some.trans htriv.some⟩
  · intro x x' y y' hx hy
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hab⟩ := hid x x' y y' hx hy
    refine ⟨a, b, fun q => c (first q), fun q k => d (second q k).val, ha, hb,
      fun q => hc (first q), fun q k => hd (second q k).val, ?_⟩
    have hc_eq (q : Q) (i : Iq q) : c i.val = c (first q) := by
      obtain ⟨e⟩ := efirst q i
      exact (hc i.val).unique ((hasCharacterValue_iff_of_equivariant _ _ _ _ e.toLinearEquiv
        e.toIntertwiningMap.isIntertwining x' _).mp (hc (first q)))
    have hd_eq (q : Q) (k : K q) (i : {i : Iq q // kIndex q i = k}) :
        d i.val.val = d (second q k).val := by
      obtain ⟨e⟩ := esecond q k i
      exact (hd i.val.val).unique ((hasCharacterValue_iff_of_equivariant _ _ _ _ e.toLinearEquiv
        e.toIntertwiningMap.isIntertwining y' _).mp (hd (second q k).val))
    rw [hab, ← Fintype.sum_fiberwise qIndex (fun i => c i * ((m i : ℂ) * d i))]
    apply Finset.sum_congr rfl
    intro q _
    change (∑ i : Iq q, c i.val * ((m i.val : ℂ) * d i.val)) =
      c (first q) * ∑ k, (mult q k : ℂ) * d (second q k).val
    rw [Finset.mul_sum, ← Fintype.sum_fiberwise (kIndex q)
      (fun i : Iq q => c i.val * ((m i.val : ℂ) * d i.val))]
    apply Finset.sum_congr rfl
    intro k _
    change (∑ i : {i : Iq q // kIndex q i = k}, c i.val.val * ((m i.val.val : ℂ) * d i.val.val)) =
      c (first q) * ((mult q k : ℂ) * d (second q k).val)
    simp only [mult, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum, hc_eq q, hd_eq q k]

end Langlands.JacquetLanglands
