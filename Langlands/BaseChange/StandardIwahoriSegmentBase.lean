import Langlands.BaseChange.StandardIwahoriInducedBlocks
import Langlands.BaseChange.StandardIwahoriSupercuspidalVanishing
import Langlands.Representation.Category.ClassInvariants
import Langlands.Representation.Classification.HighestDerivativeSupportShiftProof
import Langlands.Representation.Classification.LocalFieldUnitaryGenericExhaustionProof
import Langlands.Representation.Compact.CharZeroAverage

/-! # Supercuspidal bases of segment quotients with standard Iwahori fixed vectors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko.SplitTypeJacquet Classification GeneralLinear ValuativeRel

universe u v

section Iwahori

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem compactOpen_standardIwahori (n : ℕ) (hn : 0 < n) :
    ∃ K : OpenSubgroup (GeneralLinear n F),
      K.toSubgroup = J0 F (blkOf (BlockShape.singletons n)) ∧
        IsCompact (K : Set (GeneralLinear n F)) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
    exact ⟨rotationParahoric hϖ _, rfl, isCompact_rotationParahoric hϖ _⟩

private theorem inducedBlocks_positiveRank {n : ℕ} (hn : 0 < n) (B : BlockShape n)
    {V : Fin B.length → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
    (hfix : fixedVectors ((LocalFieldData.ofInstances F).normalizedProductInduced B ρ)
      (J0 F (blkOf (BlockShape.singletons n))) ≠ ⊥) :
    ∀ i, fixedVectors (ρ i) (J0 F (Fin.val : Fin (B.size i) → ℕ)) ≠ ⊥ := by
  cases n with
  | zero => omega
  | succ n => exact standardIwahoriInducedBlocks F B ρ hfix

private theorem supercuspidal_rank_eq_one {n : ℕ} (hn : 0 < n)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear n F) V) (hρ : IsSupercuspidal ρ)
    (hfix : fixedVectors ρ (J0 F (Fin.val : Fin n → ℕ)) ≠ ⊥) : n = 1 := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      exfalso
      apply hfix
      rw [← funext (IwahoriSliceTrace.blkOf_singletons (m := n + 1))]
      exact standardIwahoriSupercuspidalVanishing ρ hρ

end Iwahori

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)
  (Δ : T.Segment.{v,u})
  (π : letI := T.topology
    SmoothRep.{0,u,max u v} ℂ (GeneralLinear Δ.degree F.Carrier))
  (A : letI := T.topology
    SupercuspidalRep.{u,v} (F := F.Carrier) (n := Δ.rank))

/-- A standard Iwahori fixed vector in a segment quotient forces the
supercuspidal base to have rank one and to have a nonzero Iwahori fixed space. -/
def StandardIwahoriSegmentBaseStatement : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  T.IsSegmentQuotient Δ π → Δ.base.IsRepresentedBy A →
    fixedVectors π.representation (J0 F.Carrier (blkOf (BlockShape.singletons Δ.degree))) ≠ ⊥ →
      Δ.rank = 1 ∧
        fixedVectors A.obj.representation (J0 F.Carrier (Fin.val : Fin Δ.rank → ℕ)) ≠ ⊥

set_option maxHeartbeats 850000 in
theorem standardIwahoriSegmentBase : StandardIwahoriSegmentBaseStatement T Δ π A := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro hπ hA hfix
  let I := J0 F.Carrier (blkOf (BlockShape.singletons Δ.degree))
  obtain ⟨K, hKI, hK⟩ := compactOpen_standardIwahori (F := F.Carrier) Δ.degree Δ.degree_pos
  let X := T.segmentInduced A.obj Δ.length Δ.rank_pos
  obtain ⟨q, hq⟩ := ((T.isSegmentQuotient_iff Δ π A hA).mp hπ).2
  obtain ⟨y, hy, hy₀⟩ := (fixedVectors π.representation I).ne_bot_iff.mp hfix
  have hyK : y ∈ fixedVectors π.representation K.toSubgroup := hKI.symm ▸ hy
  obtain ⟨x, hx⟩ := Compact.CharZero.fixedVectorMap_surjective X.representation
    π.representation X.isSmooth π.isSmooth K hK q hq ⟨y, hyK⟩
  have hxy : q x.val = y := congrArg Subtype.val hx
  have hX : fixedVectors X.representation I ≠ ⊥ := by
    apply (Submodule.ne_bot_iff _).mpr
    refine ⟨x.val, ?_, ?_⟩
    · change x.val ∈ fixedVectors X.representation
        (J0 F.Carrier (blkOf (BlockShape.singletons Δ.degree)))
      rw [← hKI]
      exact x.property
    · intro hz
      apply hy₀
      rw [← hxy, hz, map_zero]
  let B : BlockShape Δ.degree := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos
  let ρ := fun i : Fin B.length => (T.segmentFactors A.obj Δ.length Δ.rank_pos i).representation
  obtain ⟨e⟩ := nonempty_equiv_toLocalFieldData_normalizedProductInduced T B ρ
  have hD : fixedVectors ((LocalFieldData.ofInstances F.Carrier).normalizedProductInduced B ρ) I ≠ ⊥ :=
    (fixedVectors_ne_bot_iff_of_equiv e I).mp hX
  let i : Fin B.length := ⟨0, Δ.length_pos⟩
  have hb := inducedBlocks_positiveRank Δ.degree_pos B ρ hD i
  change fixedVectors (twist (T.determinantPowerCharacter Δ.rank ((0 : ℕ) : ℝ))
    A.obj.representation) (J0 F.Carrier (Fin.val : Fin Δ.rank → ℕ)) ≠ ⊥ at hb
  rw [Nat.cast_zero] at hb
  change fixedVectors (realPowerTwist (T.determinantNorm Δ.rank) 0 A.obj.representation)
    (J0 F.Carrier (Fin.val : Fin Δ.rank → ℕ)) ≠ ⊥ at hb
  rw [realPowerTwist_zero] at hb
  exact ⟨supercuspidal_rank_eq_one Δ.rank_pos A.obj.representation A.property.2 hb, hb⟩

end Langlands.BaseChange
