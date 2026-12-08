import Langlands.Global.Factors.GLPoleRegionTransport
import Langlands.Representation.Shahidi.JacquetStatements
import Langlands.Representation.RankinSelberg.GenericModel
import Langlands.Representation.RankinSelberg.NormalizedProductWhittakerTypeProof
import Langlands.Representation.RankinSelberg.TwoBlockJacquetConvergenceStatement

/-! # Whittaker multiplicity one for the Shahidi induced representations -/

namespace Langlands.PadicField.TopologicalData

open GeneralLinear HarmonicAnalysis RankinSelberg Shahidi Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

private theorem normalizedProductWhittakerTypeForShape
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (r : ℕ) (D : BlockShape (r + 1)) (d : Fin D.length → ℕ)
    (hd : ∀ i, D.size i = d i + 1)
    {V : Fin D.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (σ : ∀ i, Representation ℂ (GeneralLinear (D.size i) F.Carrier) (V i))
    (hσ : letI := F.canonicalTopologicalData.topology;
      ∀ i, IsOfWhittakerType (d i) (standardCharacter ψ (d i)) (hd i ▸ σ i)) :
    letI := F.canonicalTopologicalData.topology
    IsOfWhittakerType r (standardCharacter ψ r) (F.canonicalNormalizedProductInduced D σ) := by
  cases D with
  | mk k size hpos hsum =>
    dsimp only at d hd V σ hσ ⊢
    have hs : size = fun i => d i + 1 := funext hd
    subst size
    exact normalizedProductWhittakerType p F ψ r k d hsum σ hσ

private theorem determinantTwist_whittakerType
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    {a : ℕ} {W : Type uV} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (GeneralLinear (a + 1) F.Carrier) W}
    (hπ : letI := F.canonicalTopologicalData.topology; IsGeneric ψ a π) (t : ℂ) :
    letI := F.canonicalTopologicalData.topology
    IsOfWhittakerType a (standardCharacter ψ a)
      (twist (F.canonicalTopologicalData.determinantComplexPower (a + 1) t) π) := by
  let T := F.canonicalTopologicalData
  let := T.topology
  exact (isOfWhittakerType_twist_iff _ _ π (T.isOpen_ker_determinantComplexPower (a + 1) t)
    (determinantComplexPower_upperUnipotent F (a + 1) t)).mpr
    (isOfWhittakerType_of_isGeneric F hπ)

private abbrev positivePairShape (m n r : ℕ) (h : m + 1 + (n + 1) = r + 1) :
    BlockShape (r + 1) :=
  ⟨2, ![m + 1, n + 1], by
    intro i
    fin_cases i <;> exact Nat.succ_pos _, by simpa using h⟩

private theorem normalizedTwistedPairWhittakerType
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (m n r : ℕ) (h : m + 1 + (n + 1) = r + 1)
    {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
    (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)
    (h₁ : letI := F.canonicalTopologicalData.topology; IsGeneric ψ m π₁)
    (h₂ : letI := F.canonicalTopologicalData.topology; IsGeneric ψ n π₂)
    (s : ℂ) :
    letI := F.canonicalTopologicalData.topology
    IsOfWhittakerType r (standardCharacter ψ r)
      (F.canonicalNormalizedProductInduced (positivePairShape m n r h)
        (V := pairCarrier V₁ V₂) (F.canonicalTopologicalData.shahidiTwistedPair s π₁ π₂)) := by
  let d : Fin 2 → ℕ := ![m, n]
  have hd (i : Fin 2) : (positivePairShape m n r h).size i = d i + 1 := by
    fin_cases i <;> rfl
  apply normalizedProductWhittakerTypeForShape ψ r (positivePairShape m n r h) d hd
    (V := pairCarrier V₁ V₂) (F.canonicalTopologicalData.shahidiTwistedPair s π₁ π₂)
  intro i
  fin_cases i
  · exact determinantTwist_whittakerType ψ h₁ (s / 2)
  · exact determinantTwist_whittakerType ψ h₂ (-(s / 2))

private theorem spans_of_equiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    {S : Submodule ℂ W} (h : Nonempty (S ≃ₗ[ℂ] ℂ)) :
    ∀ w ∈ S, w ≠ 0 → ∀ w' ∈ S, ∃ a : ℂ, w' = a • w := by
  obtain ⟨e⟩ := h
  intro w hw hw₀ w' hw'
  let u : S := ⟨w, hw⟩
  let u' : S := ⟨w', hw'⟩
  have he : e u ≠ 0 := by
    intro he
    exact hw₀ (congrArg Subtype.val (e.injective (he.trans e.map_zero.symm)))
  have heq : u' = (e u' / e u) • u := by
    apply e.injective
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ he]
  exact ⟨e u' / e u, congrArg (fun x : S => x.val) heq⟩

/-- The standard Whittaker space on each side of the Shahidi intertwiner is a line. -/
theorem shahidiInducedWhittakerMultiplicityOne (T : F.TopologicalData) (m n : ℕ) :
    T.ShahidiInducedWhittakerMultiplicityOneStatement.{uF, uV} m n := by
  rw [eq_canonicalTopologicalData T]
  intro ψ _ V₁ V₂ _ _ _ _ π₁ π₂ h₁ h₂ s
  constructor
  · exact spans_of_equiv (normalizedTwistedPairWhittakerType ψ m n (m + 1 + n)
      rfl π₁ π₂ h₁ h₂ s).2.2
  · exact spans_of_equiv (normalizedTwistedPairWhittakerType ψ n m (m + 1 + n)
      (Nat.add_comm (n + 1) (m + 1)) π₂ π₁ h₂ h₁ (-s)).2.2

end Langlands.PadicField.TopologicalData
