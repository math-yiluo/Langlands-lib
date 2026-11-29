import Langlands.BaseChange.SupercuspidalFixedLevelTwistFiniteness
import Langlands.BaseChange.SigmaDiscreteFixedLevelFiniteness
import Langlands.Representation.Classification.SegmentEssentialSquareIntegrableClassificationProof
import Langlands.Representation.Classification.SegmentConstituentCharacterTwistCompatibilityProof
import Langlands.Representation.Classification.SegmentSocleDecreasingHead
import Langlands.Representation.Compact.CharZeroAverage
import Langlands.Representation.Category.UniverseLift
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.LocalField.PadicBridge

/-! # Square-integrable unramified twist orbits at a fixed level -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange

open GeneralLinear Classification PadicField.TopologicalData

universe u v z

section Padic

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
  (T : E.TopologicalData)

private theorem fixedLevel_segmentStart {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    letI := T.topology
    ∀ (K : OpenSubgroup (GeneralLinear (s * r) E.Carrier)),
      IsCompact (K : Set (GeneralLinear (s * r) E.Carrier)) →
      ∃ J : OpenSubgroup (GeneralLinear r E.Carrier),
        IsCompact (J : Set (GeneralLinear r E.Carrier)) ∧
        ∀ (A : SupercuspidalRep.{v,max v z} (F := E.Carrier) (n := r))
          (P : SmoothRep.{0,v,max v z} ℂ (GeneralLinear (s * r) E.Carrier)),
          IsIrreducibleHead (T.segmentInduced A.obj s hr).representation P.representation →
          fixedVectors P.representation K.toSubgroup ≠ ⊥ →
          fixedVectors A.obj.representation J.toSubgroup ≠ ⊥ := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro K hK
  let B := BlockShape.uniform s r hr
  have hLevels : InducedBlockFixedLevelStatement.{v,max v z} E.Carrier B K :=
    inducedBlockFixedLevel E.Carrier B K
  unfold InducedBlockFixedLevelStatement at hLevels
  obtain ⟨J, hJ, hfix⟩ := hLevels
  let j : Fin B.length := ⟨0, hs⟩
  refine ⟨J j, hJ j, ?_⟩
  intro A P hHead hVisible
  let M := T.segmentInduced A.obj s hr
  obtain ⟨_, q, hq, _⟩ := hHead
  obtain ⟨w, hw, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVisible
  obtain ⟨x, hx⟩ := Compact.CharZero.fixedVectorMap_surjective
    M.representation P.representation M.isSmooth P.isSmooth K hK q hq ⟨w, hw⟩
  have hxq : q x.val = w := congrArg Subtype.val hx
  have hM : fixedVectors M.representation K.toSubgroup ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨x.val, x.property, fun h => hw₀ (by rw [← hxq, h, map_zero])⟩
  let A' (i : Fin B.length) := T.segmentFactors A.obj s hr i
  have hfactor := hfix (fun i => A' i) (fun i => (A' i).representation) hM j
  change fixedVectors (twist (T.determinantPowerCharacter r ((j.val : ℕ) : ℝ))
    A.obj.representation)
    (J j).toSubgroup ≠ ⊥ at hfactor
  have hj : ((j.val : ℕ) : ℝ) = 0 := Nat.cast_zero
  rw [hj] at hfactor
  change fixedVectors (twist (realPowerCharacter (T.determinantNorm r) 0) A.obj.representation)
    (J j).toSubgroup ≠ ⊥ at hfactor
  rwa [realPowerCharacter_zero, twist_one] at hfactor

private theorem segmentHead_detTwist {r s : ℕ} (hr : 0 < r) :
    letI := T.topology
    ∀ (A B : SupercuspidalRep.{v,max v z} (F := E.Carrier) (n := r))
      (P Q : SmoothRep.{0,v,max v z} ℂ (GeneralLinear (s * r) E.Carrier))
      (a : ℂˣ),
      Nonempty (A.obj.representation.Equiv
        (twist (T.toLocalFieldData.determinantUnramifiedCharacter r a) B.obj.representation)) →
      IsIrreducibleHead (T.segmentInduced A.obj s hr).representation P.representation →
      IsIrreducibleHead (T.segmentInduced B.obj s hr).representation Q.representation →
      Nonempty (P.representation.Equiv
        (twist (T.toLocalFieldData.determinantUnramifiedCharacter (s * r) a) Q.representation)) := by
  let := T.topology
  rintro A B P Q a ⟨e⟩ hP hQ
  let U := T.toLocalFieldData
  let χ : Induction.SmoothCharacter ℂ E.Carrierˣ :=
    ⟨U.unramifiedCharacter a, U.isOpen_ker_unramifiedCharacter a⟩
  let ψ := U.determinantUnramifiedCharacter (s * r) a
  let hχ := U.isOpen_ker_determinantUnramifiedCharacter r a
  let B' := B.obj.twist (U.determinantUnramifiedCharacter r a) hχ
  have eB : B' ≅ A.obj := SmoothRep.mkIso e.symm
  let eInd := (T.segmentInducedCharacterTwistEquiv B.obj s hr χ hχ).trans
    (SmoothRep.equivOfIso (T.segmentInducedIso eB s hr))
  have hQ' := (isIrreducibleHead_twist_iff ψ _ _).mpr hQ
  have hQ'' := hQ'.of_equiv eInd
  obtain ⟨hPi, q, hq, _⟩ := hP
  exact hQ''.nonempty_equiv_of_quotient hPi q hq

private theorem determinantTwists_mul_cancel {r : ℕ} :
    letI := T.topology
    ∀ (a b : ℂˣ), T.toLocalFieldData.determinantUnramifiedCharacter r (a * b⁻¹) *
        T.toLocalFieldData.determinantUnramifiedCharacter r b =
      T.toLocalFieldData.determinantUnramifiedCharacter r a := by
  let := T.topology
  intro a b
  apply MonoidHom.ext
  intro g
  let j := T.ord (determinant g : E.Carrier)
  change (a * b⁻¹) ^ j * b ^ j = a ^ j
  rw [← mul_zpow, mul_assoc, inv_mul_cancel, mul_one]

private def HasSegmentHeadWithStart {r s : ℕ} (hr : 0 < r)
    (A : letI := T.topology; SupercuspidalRep.{v,max v z} (F := E.Carrier) (n := r))
    (P : letI := T.topology; SmoothRep.{0,v,z} ℂ (GeneralLinear (s * r) E.Carrier)) : Prop :=
  letI := T.topology
  IsIrreducibleHead (T.segmentInduced A.obj s hr).representation
    P.universeLift.{v}.representation

set_option maxHeartbeats 140000 in
private theorem fixedSegmentShape_finiteCover {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    letI := T.topology
    ∀ (K : OpenSubgroup (GeneralLinear (s * r) E.Carrier)),
      IsCompact (K : Set (GeneralLinear (s * r) E.Carrier)) →
      ∃ S : Finset (SmoothRep.{0,v,z} ℂ (GeneralLinear (s * r) E.Carrier)),
        (∀ Q ∈ S, Q.IsIrreducible ∧ T.IsSquareIntegrable Q.representation) ∧
        ∀ P : SmoothRep.{0,v,z} ℂ (GeneralLinear (s * r) E.Carrier), P.IsIrreducible →
          T.IsSquareIntegrable P.representation → fixedVectors P.representation K.toSubgroup ≠ ⊥ →
          (∃ A, HasSegmentHeadWithStart T hr A P) →
          ∃ Q ∈ S, ∃ a : ℂˣ, Nonempty (P.representation.Equiv
            (twist (T.toLocalFieldData.determinantUnramifiedCharacter (s * r) a) Q.representation)) := by
  classical
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro K hK
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  let U := T.toLocalFieldData
  obtain ⟨J, hJ, hSeed⟩ := fixedLevel_segmentStart.{v,z} T hr hs K hK
  have hFamilies : SupercuspidalFixedLevelTwistFinitenessStatement.{v,max v z}
      E.Carrier d J := supercuspidalFixedLevelTwistFiniteness E.Carrier d J
  unfold SupercuspidalFixedLevelTwistFinitenessStatement at hFamilies
  obtain ⟨C, hC⟩ := hFamilies hJ
  let Covers (B : SupercuspidalRep.{v,max v z} (F := E.Carrier) (n := d + 1))
      (P : SmoothRep.{0,v,z} ℂ (GeneralLinear (s * (d + 1)) E.Carrier)) :=
    P.IsIrreducible ∧ T.IsSquareIntegrable P.representation ∧
      ∃ A, HasSegmentHeadWithStart T hr A P ∧
        ∃ a : ℂˣ, Nonempty (A.obj.representation.Equiv
          (twist (U.determinantUnramifiedCharacter (d + 1) a) B.obj.representation))
  let I := {B : C // ∃ P, Covers B.val P}
  let R (i : I) := i.property.choose
  let S : Finset (SmoothRep.{0,v,z} ℂ (GeneralLinear (s * (d + 1)) E.Carrier)) :=
    Finset.univ.image R
  refine ⟨S, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ
    exact ⟨i.property.choose_spec.1, i.property.choose_spec.2.1⟩
  · rintro P hPi hPsq hPvis ⟨A, hA⟩
    let eP := P.universeLiftEquiv.{v}
    have hPvis' := (fixedVectors_ne_bot_iff_of_equiv eP K.toSubgroup).mp hPvis
    obtain ⟨B, hB, a, ⟨eA⟩⟩ := hC A (hSeed A P.universeLift.{v} hA hPvis')
    let i : I := ⟨⟨B, hB⟩, P, hPi, hPsq, A, hA, a, ⟨eA⟩⟩
    let Q := R i
    obtain ⟨D, hD, b, ⟨eD⟩⟩ := i.property.choose_spec.2.2
    let c := a * b⁻¹
    let χ := U.determinantUnramifiedCharacter (d + 1) c
    have eAD : A.obj.representation.Equiv (twist χ D.obj.representation) := by
      have e' := twistEquiv χ eD.symm
      rw [twist_twist, determinantTwists_mul_cancel T a b] at e'
      exact eA.trans e'
    obtain ⟨e⟩ := segmentHead_detTwist.{v,z} T hr A D P.universeLift.{v} Q.universeLift.{v}
      c ⟨eAD⟩ hA hD
    exact ⟨Q, Finset.mem_image_of_mem R (Finset.mem_univ i), c,
      ⟨eP.trans (e.trans (twistEquiv _ Q.universeLiftEquiv.{v}.symm))⟩⟩

private theorem fixedSegmentShape_finiteCover_at {r s n : ℕ}
    (hr : 0 < r) (hs : 0 < s) (h : s * r = n) :
    letI := T.topology
    ∀ (K : OpenSubgroup (GeneralLinear n E.Carrier)),
      IsCompact (K : Set (GeneralLinear n E.Carrier)) →
      ∃ S : Finset (SmoothRep.{0,v,z} ℂ (GeneralLinear n E.Carrier)),
        (∀ Q ∈ S, Q.IsIrreducible ∧ T.IsSquareIntegrable Q.representation) ∧
        ∀ P : SmoothRep.{0,v,z} ℂ (GeneralLinear n E.Carrier), P.IsIrreducible →
          T.IsSquareIntegrable P.representation → fixedVectors P.representation K.toSubgroup ≠ ⊥ →
          (∃ A, HasSegmentHeadWithStart T hr A (h.symm ▸ P)) →
          ∃ Q ∈ S, ∃ a : ℂˣ, Nonempty (P.representation.Equiv
            (twist (T.toLocalFieldData.determinantUnramifiedCharacter n a) Q.representation)) := by
  cases h
  exact fixedSegmentShape_finiteCover.{v,z} T hr hs

private theorem exists_segmentStart {n : ℕ} (hn : 0 < n) :
    letI := T.topology
    ∀ P : SmoothRep.{0,v,z} ℂ (GeneralLinear n E.Carrier), P.IsIrreducible →
      T.IsSquareIntegrable P.representation →
      ∃ (r s : ℕ) (hr : 0 < r) (_ : 0 < s) (h : s * r = n)
        (A : SupercuspidalRep.{v,max v z} (F := E.Carrier) (n := r)),
        HasSegmentHeadWithStart T hr A (h.symm ▸ P) := by
  let := T.topology
  intro P hi hsq
  let P' := P.universeLift.{v}
  have hsq' := (T.isSquareIntegrable_iff_of_equiv P.universeLiftEquiv.{v}).mp hsq
  have hclass := segmentEssentialSquareIntegrableClassification.{v,z} E T
  unfold SegmentEssentialSquareIntegrableClassification at hclass
  have hdata := (hclass n hn P' ((P.isIrreducible_universeLift_iff).mpr hi)).mp
    hsq'.isEssentiallySquareIntegrable
  obtain ⟨Δ, h, A, _, hHead⟩ := hdata
  refine ⟨Δ.rank, Δ.length, Δ.rank_pos, Δ.length_pos, h, A, ?_⟩
  cases h
  exact hHead

set_option maxHeartbeats 140000 in
private theorem squareIntegrable_finiteCover {n : ℕ} (hn : 0 < n) :
    letI := T.topology
    ∀ (K : OpenSubgroup (GeneralLinear n E.Carrier)),
      IsCompact (K : Set (GeneralLinear n E.Carrier)) →
      ∃ S : Finset (SmoothRep.{0,v,z} ℂ (GeneralLinear n E.Carrier)),
        (∀ Q ∈ S, Q.IsIrreducible ∧ T.IsSquareIntegrable Q.representation) ∧
        ∀ P : SmoothRep.{0,v,z} ℂ (GeneralLinear n E.Carrier), P.IsIrreducible →
          T.IsSquareIntegrable P.representation → fixedVectors P.representation K.toSubgroup ≠ ⊥ →
          ∃ Q ∈ S, ∃ a : ℂˣ, Nonempty (P.representation.Equiv
            (twist (T.toLocalFieldData.determinantUnramifiedCharacter n a) Q.representation)) := by
  classical
  let := T.topology
  intro K hK
  let I := {i : Fin (n + 1) × Fin (n + 1) // i.1.val * i.2.val = n}
  let s (i : I) := i.val.1.val
  let r (i : I) := i.val.2.val
  have hpos (i : I) : 0 < s i ∧ 0 < r i := by
    have hp : 0 < s i * r i := i.property.symm ▸ hn
    exact ⟨Nat.pos_of_ne_zero (fun h => by simp [h] at hp),
      Nat.pos_of_ne_zero (fun h => by simp [h] at hp)⟩
  have hshape (i : I) := fixedSegmentShape_finiteCover_at.{v,z} T (s := s i) (r := r i)
    (hpos i).2 (hpos i).1 i.property K hK
  choose S hS hcover using hshape
  refine ⟨Finset.univ.biUnion S, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hQ
    exact hS i Q hi
  · intro P hPi hPsq hPvis
    obtain ⟨a, b, ha, hb, h, A, hA⟩ := exists_segmentStart.{v,z} T hn P hPi hPsq
    have han : a ≤ n := Nat.le_of_dvd hn ⟨b, by rw [mul_comm, h]⟩
    have hbn : b ≤ n := Nat.le_of_dvd hn ⟨a, h.symm⟩
    let i : I := ⟨(⟨b, Nat.lt_succ_of_le hbn⟩, ⟨a, Nat.lt_succ_of_le han⟩), h⟩
    obtain ⟨Q, hQ, x, e⟩ := hcover i P hPi hPsq hPvis ⟨A, hA⟩
    exact ⟨Q, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hQ⟩, x, e⟩

end Padic

/-- In characteristic zero, square-integrable irreducibles visible at a fixed compact
open level are covered by finitely many determinant-twist orbits. -/
def SquareIntegrableFixedLevelFinitenessStatement.{v',z'} : Prop :=
  ∀ (E : Type v') [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [CharZero E] (n : ℕ),
      SquareIntegrableFixedLevelTwistFiniteness.{v',z'} E n

theorem squareIntegrableFixedLevelFiniteness :
    SquareIntegrableFixedLevelFinitenessStatement.{v,z} := by
  classical
  intro E _ _ _ _ _ n r hr _ K hK
  let p := CharZeroLocalField.residueChar E
  let : Fact p.Prime := ⟨CharZeroLocalField.residueChar_prime E⟩
  let T := CharZeroLocalField.topologicalData E
  let := T.topology
  obtain ⟨S, hS, hcover⟩ := squareIntegrable_finiteCover.{v,z} T hr K hK
  let e := Fintype.equivFin ↥S
  refine ⟨Fintype.card ↥S, fun i => (e.symm i).val, fun i => hS _ (e.symm i).property, ?_⟩
  intro P hPi hPsq hPvis
  obtain ⟨Q, hQ, a, h⟩ := hcover P hPi hPsq hPvis
  refine ⟨e ⟨Q, hQ⟩, a, ?_⟩
  change Nonempty (P.representation.Equiv
    (twist (T.toLocalFieldData.determinantUnramifiedCharacter r a)
      (e.symm (e ⟨Q, hQ⟩)).val.representation))
  rw [e.symm_apply_apply]
  exact h

/-- The fixed-level cover for σ-discrete series over a cyclic extension follows from
the ordinary square-integrable cover in the ranks of the inducing blocks. -/
theorem sigmaDiscreteFixedLevelTwistFiniteness
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [IsModuleTopology F E]
    (σ : E ≃ₐ[F] E) (l n : ℕ) (hE : IsCyclicAlgebra σ l) (hn : 0 < n)
    (K : OpenSubgroup (GeneralLinear n E)) :
    HasFiniteSigmaDiscreteTwistCover.{u,v,z} E σ n K := by
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  exact sigmaDiscreteFixedLevelFiniteness_of_squareIntegrable F E σ l n K hE hn
    (squareIntegrableFixedLevelFiniteness E n)

end Langlands.BaseChange
