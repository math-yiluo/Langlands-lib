import Langlands.BaseChange.SegmentOrbitFixedLevel
import Langlands.BaseChange.SigmaOrbitSegmentSupport
import Langlands.BaseChange.SigmaDiscreteSeriesOrbitDecompositionProof
import Langlands.Representation.Classification.SupercuspidalSupportCharacterTwist

/-! # Fixed fine levels and the supports of σ-discrete series -/

noncomputable section

namespace Langlands.BaseChange

open Classification GeneralLinear PadicField.TopologicalData

universe u v z

variable {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
  (T : E.TopologicalData) [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
  {n : ℕ} (S : BlockShape n)

set_option backward.isDefEq.respectTransparency.types false

/-- The exact support given by a tuple of actual supercuspidal blocks. -/
def fineBlockSupport
    (A : letI := T.topology
      ∀ j : Fin S.length, SupercuspidalRep.{v,z} (F := E.Carrier) (n := S.size j)) :
    Multiset (CuspidalDatum.{z,v} T) :=
  letI := T.topology
  Multiset.ofList (List.ofFn fun j =>
    ⟨S.size j, S.positive j, (A j).isoClass⟩)

set_option maxHeartbeats 1000000 in
private theorem sigmaDiscreteSeries_hasSegmentOrbitModel (l : ℕ)
    (hE : IsCyclicAlgebra σ l) (hn : 0 < n) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    [IsModuleTopology F E.Carrier] →
    ∀ (P : SmoothRep.{0,v,z} ℂ (GeneralLinear n E.Carrier))
      (A : ∀ j, SupercuspidalRep.{v,max v z} (F := E.Carrier) (n := S.size j)),
      IsSigmaDiscreteSeries σ n P.representation →
      T.IsSupercuspidalSupport P.universeLift.{v} (fineBlockSupport T S A) →
      ∃ (j : Fin S.length) (s t : ℕ) (hs : 0 < s) (h : t * (s * S.size j) = n),
        HasSegmentOrbitModel T σ (S.positive j) hs h (A j) P := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _ P A hP hSupport
  obtain ⟨t, m, hm, htm, X, iAdd, iMod, Q, hQi, hQsq, _, hOrbit⟩ :=
    sigmaDiscreteSeriesOrbitDecomposition.{u,v,z} F E.Carrier σ l n hE hn P P.representation hP
  let := iAdd
  let := iMod
  have ht : 0 < t := Nat.pos_of_ne_zero
    (fun h => (Nat.ne_of_gt hn) (by simpa [h] using htm.symm))
  let Q' := SmoothRep.of Q hQsq.isAdmissible.1
  obtain ⟨⟨d, s, hs⟩, hdeg, hHead, hBase⟩ :=
    sigmaOrbitSegmentSupport.{u,v,z} (F := F) T σ ht hm htm Q' P hQi hQsq hP.2.1 hOrbit
      _ hSupport
  let data (j : Fin S.length) : CuspidalDatum.{max v z,v} T :=
    ⟨S.size j, S.positive j, (A j).isoClass⟩
  have hMem : d ∈ List.ofFn data := Multiset.mem_coe.mp hBase
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp hMem
  change data j = d at hj
  subst d
  change s * S.size j = m at hdeg
  subst m
  refine ⟨j, s, t, hs, htm, Q', ?_, hOrbit⟩
  exact (T.isSegmentHead_iff ⟨data j, s, hs⟩ Q'.universeLift.{v} (A j) rfl).mp hHead

set_option maxHeartbeats 800000 in
private theorem fixedLevelCover
    (l : ℕ) (hE : IsCyclicAlgebra σ l) (hn : 0 < n) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    [IsModuleTopology F E.Carrier] →
    ∀ (J : ∀ j, OpenSubgroup (GeneralLinear (S.size j) E.Carrier)),
      (∀ j, IsCompact (J j : Set (GeneralLinear (S.size j) E.Carrier))) →
      ∃ R : Finset (SmoothRep.{0,v,z} ℂ (GeneralLinear n E.Carrier)),
        (∀ Q ∈ R, Q.IsIrreducible) ∧
        ∀ (P : SmoothRep.{0,v,z} ℂ (GeneralLinear n E.Carrier))
          (A : ∀ j, SupercuspidalRep.{v,max v z} (F := E.Carrier) (n := S.size j)),
          (∀ j, fixedVectors (A j).obj.representation (J j).toSubgroup ≠ ⊥) →
          IsSigmaDiscreteSeries σ n P.representation →
          T.IsSupercuspidalSupport P.universeLift.{v} (fineBlockSupport T S A) →
          ∃ Q ∈ R, ∃ a : ℂˣ, Nonempty (P.representation.Equiv
            (twist (T.toLocalFieldData.determinantUnramifiedCharacter n a) Q.representation)) := by
  classical
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro hModule J hJ
  let I := {i : Fin S.length × Fin (n + 1) × Fin (n + 1) //
    0 < i.2.1.val ∧ i.2.2.val * (i.2.1.val * S.size i.1) = n}
  have hshape (i : I) := segmentOrbitFixedLevel.{u,v,z} T σ hModule
    (S.positive i.val.1) i.property.1 i.property.2 (J i.val.1) (hJ i.val.1)
  choose R hRi hR using hshape
  refine ⟨Finset.univ.biUnion R, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hQ
    exact hRi i Q hi
  · intro P A hA hP hSupport
    obtain ⟨j, s, t, hs, h, hModel⟩ :=
      sigmaDiscreteSeries_hasSegmentOrbitModel T σ S l hE hn P A hP hSupport
    have ht : t ≤ n := Nat.le_of_dvd hn ⟨s * S.size j, h.symm⟩
    have hs' : s ≤ n := Nat.le_of_dvd hn ⟨t * S.size j, h.symm.trans (by ac_rfl)⟩
    let i : I := ⟨(j, ⟨s, Nat.lt_succ_of_le hs'⟩, ⟨t, Nat.lt_succ_of_le ht⟩), hs, h⟩
    obtain ⟨Q, hQ, a, e⟩ := hR i P hP.2.1 (A j) (hA j) hModel
    exact ⟨Q, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hQ⟩, a, e⟩

/-- Fixed compact open levels for the fine supercuspidal blocks bound the
determinant-twist families of essentially σ-discrete series with those supports. -/
def SigmaDiscreteSupportFixedLevelStatement
    {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} (T : E.TopologicalData)
    [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier) {n : ℕ} (S : BlockShape n) : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  [IsModuleTopology F E.Carrier] →
  ∀ (l : ℕ), IsCyclicAlgebra σ l → 0 < n →
    ∀ (J : ∀ j, OpenSubgroup (GeneralLinear (S.size j) E.Carrier)),
      (∀ j, IsCompact (J j : Set (GeneralLinear (S.size j) E.Carrier))) →
      ∃ R : Finset (SmoothRep.{0,v,z} ℂ (GeneralLinear n E.Carrier)),
        (∀ Q ∈ R, Q.IsIrreducible) ∧
        ∀ (P : SmoothRep.{0,v,z} ℂ (GeneralLinear n E.Carrier))
          (A : ∀ j, SupercuspidalRep.{v,max v z} (F := E.Carrier) (n := S.size j)),
          (∀ j, fixedVectors (A j).obj.representation (J j).toSubgroup ≠ ⊥) →
          (∃ a : ℂˣ, IsSigmaDiscreteSeries σ n
            (twist (T.toLocalFieldData.determinantUnramifiedCharacter n a) P.representation)) →
          T.IsSupercuspidalSupport P.universeLift.{v} (fineBlockSupport T S A) →
          ∃ Q ∈ R, ∃ a : ℂˣ, Nonempty (P.representation.Equiv
            (twist (T.toLocalFieldData.determinantUnramifiedCharacter n a) Q.representation))

set_option maxHeartbeats 900000 in
theorem sigmaDiscreteSupportFixedLevel :
    SigmaDiscreteSupportFixedLevelStatement.{u,v,z} T σ S := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _ l hE hn J hJ
  obtain ⟨R, hRi, hR⟩ := fixedLevelCover.{u,v,z} T σ S l hE hn J hJ
  refine ⟨R, hRi, ?_⟩
  rintro P A hA ⟨a, ha⟩ hSupport
  let U := T.toLocalFieldData
  let χ : Induction.SmoothCharacter ℂ E.Carrierˣ :=
    ⟨U.unramifiedCharacter a, U.isOpen_ker_unramifiedCharacter a⟩
  let ψ (m : ℕ) := U.determinantUnramifiedCharacter m a
  let P' := P.twist (ψ n) (U.isOpen_ker_determinantUnramifiedCharacter n a)
  let A' (j : Fin S.length) := SupercuspidalRep.twist (ψ (S.size j))
    (U.isOpen_ker_determinantUnramifiedCharacter (S.size j) a)
    (ker_determinant_le_ker_comp χ.toMonoidHom) (A j)
  have hFixed (j : Fin S.length) : fixedVectors (A' j).obj.representation (J j).toSubgroup ≠ ⊥ := by
    change fixedVectors (twist (ψ (S.size j)) (A j).obj.representation) (J j).toSubgroup ≠ ⊥
    rw [fixedVectors_twist_eq_of_le_ker _ _ _]
    · exact hA j
    · intro g hg
      apply MonoidHom.mem_ker.mpr
      change (zpowersHom ℂˣ a) (determinantOrderHom E.Carrier (S.size j) g) = 1
      rw [determinantOrderHom_eq_one_of_mem_compact E.Carrier _ _ (hJ j) hg, map_one]
  have hSupport' : T.IsSupercuspidalSupport P'.universeLift.{v} (fineBlockSupport T S A') := by
    have h := hSupport.characterTwist χ
    rw [fineBlockSupport, Multiset.map_coe, List.map_ofFn] at h
    exact h
  obtain ⟨Q, hQ, b, ⟨e⟩⟩ := hR P' A' hFixed ha hSupport'
  have e' := twistEquiv (ψ n)⁻¹ e
  change (twist (ψ n)⁻¹ (twist (ψ n) P.representation)).Equiv
    (twist (ψ n)⁻¹ (twist (U.determinantUnramifiedCharacter n b) Q.representation)) at e'
  rw [twist_inv_twist, twist_twist] at e'
  have hχ : (ψ n)⁻¹ * U.determinantUnramifiedCharacter n b =
      U.determinantUnramifiedCharacter n (a⁻¹ * b) := by
    apply MonoidHom.ext
    intro g
    let k := T.ord (determinant g : E.Carrier)
    change (a ^ k)⁻¹ * b ^ k = (a⁻¹ * b) ^ k
    rw [mul_zpow, inv_zpow]
  exact ⟨Q, hQ, a⁻¹ * b, ⟨hχ ▸ e'⟩⟩

end Langlands.BaseChange
