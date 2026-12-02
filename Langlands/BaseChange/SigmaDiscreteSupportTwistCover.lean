import Langlands.BaseChange.SigmaDiscreteSupportFixedLevel
import Langlands.BaseChange.TwistedCharacter.SupportSelection
import Langlands.Representation.Classification.SupercuspidalEmbeddingProof

/-! # Finite support orbits from fixed fine levels -/

noncomputable section

namespace Langlands.BaseChange

open CategoryTheory GeneralLinear Classification PadicField.TopologicalData

universe u v z

variable {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
  (T : E.TopologicalData) [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
  {n : ℕ} (S : BlockShape n)

/-- Fixed levels in the fine blocks give a finite determinant-twist cover of
their exact support tuples whenever the support admits an essentially
σ-discrete representative. -/
def SigmaDiscreteSupportTwistCoverStatement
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
      ∃ U : Finset (Multiset (CuspidalDatum.{max v z,v} T)),
        (∀ s ∈ U, (s.map CuspidalDatum.rank).sum = n) ∧
        ∀ (C : ∀ j, SupercuspidalRep.{v,max v z} (F := E.Carrier) (n := S.size j)),
          (∀ j, fixedVectors (C j).obj.representation (J j).toSubgroup ≠ ⊥) →
          ∀ Q : SmoothRep.{0,v,max v z} ℂ (GeneralLinear n E.Carrier),
            T.IsSupercuspidalSupport Q (fineBlockSupport T S C) →
            (∃ χ : GeneralLinear n E.Carrier →* ℂˣ, IsUnramifiedCharacter χ ∧
              (∀ g, χ (entrywiseAut σ n g) = χ g) ∧
              IsSigmaDiscreteSeries σ n (twist χ Q.representation)) →
            ∃ s ∈ U, ∃ c : ℂˣ, (fineBlockSupport T S C).map
              (CuspidalDatum.characterTwist (unramifiedFieldCharacter T c)) = s

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1200000 in
theorem sigmaDiscreteSupportTwistCover :
    SigmaDiscreteSupportTwistCoverStatement.{u,v,z} T σ S := by
  classical
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro hModule l hE hn J hJ
  let := hModule
  let := T.generalLinearTopologicalGroup n
  let := LocalFieldTopology.generalLinear_t2Space E.Carrier n
  let := LocalFieldTopology.generalLinear_locallyCompactSpace E.Carrier n
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E.Carrier n
  obtain ⟨R, hRi, hR⟩ := sigmaDiscreteSupportFixedLevel.{u,v,max v z} T σ S l hE hn J hJ
  let supp (D : R) : Multiset (CuspidalDatum.{max v z,v} T) :=
    T.supercuspidalSupport D.val.universeLift.{v}
  have hSupp (D : R) : T.IsSupercuspidalSupport D.val.universeLift.{v} (supp D) := by
    apply T.isSupercuspidalSupport_supercuspidalSupport
    obtain ⟨k, ρ, hρ⟩ := glSupercuspidalEmbedding.{max v z,v} p E T n hn
      D.val.universeLift.{v} (D.val.isIrreducible_universeLift_iff.mpr (hRi D.val D.property))
    exact ⟨↑(List.ofFn ρ), k, ρ, rfl, hρ.isCuspidalConstituent⟩
  refine ⟨R.attach.image supp, ?_, ?_⟩
  · intro s hs
    obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hs
    exact (hSupp D).sum_rank
  · rintro C hC Q hQ ⟨χ, hχ, _, hdis⟩
    let a := χ (Iwasawa.diagonalUnits
      (Pi.mulSingle (⟨0, hn⟩ : Fin n) (LocalFieldData.ofInstances E.Carrier).uniformizerUnit))
    have hχa : χ = T.toLocalFieldData.determinantUnramifiedCharacter n a :=
      eq_detOrderCharacter_of_isUnramified E.Carrier ⟨0, hn⟩ χ hχ
    obtain ⟨D, hD, b, e⟩ := hR Q C hC ⟨a, hχa ▸ hdis⟩
      (hQ.of_iso (SmoothRep.mkIso Q.universeLiftEquiv.{v}))
    let θ := entrywiseAut σ n
    have ht : IsUnramifiedTwistOf θ D.representation Q.representation :=
      ⟨determinantUnramified E.Carrier n b, isUnramifiedCharacter_determinantUnramified _ _ _,
        determinantUnramified_entrywiseAut E.Carrier σ n b, e⟩
    let d : R := ⟨D, hD⟩
    have hsel := supportTwistSelection_of_isUnramifiedTwistOf T hn (supp d)
      D.representation D.isSmooth (hSupp d) θ Q.representation ht
    have hQi : Q.IsIrreducible := by
      obtain ⟨_, _, _, _, _, _, hi, _⟩ := hQ
      exact hi
    obtain ⟨c, hc⟩ := (supportTwistSelection_iff T hn (supp d) (fineBlockSupport T S C)
      Q hQi hQ Q.representation (Representation.Equiv.refl Q.representation)).mp hsel
    exact ⟨supp d, Finset.mem_image_of_mem supp (Finset.mem_attach R d), c, hc⟩

end Langlands.BaseChange
