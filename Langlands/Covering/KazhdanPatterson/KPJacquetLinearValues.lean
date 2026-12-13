import Langlands.Covering.KazhdanPatterson.KPJacquetStarFormulaStatement
import Langlands.Covering.KazhdanPatterson.KPJacquetCentralTranslate
import Langlands.AllField.Representation.CuspidalSupport.CuspidalEmbeddingProof
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.BaseChange.TwistedCharacterRegularValues
import Langlands.BaseChange.ExternalTensorTwistedCharacter

/-! # Linear character values on translated block tuples -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape scalar)
open JacquetLanglands (HasCharacterValue IsRegularSemisimple)
open LocalFieldTopology

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r : ℕ}

private theorem scalarShift (τ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear r F))
    (hi : τ.representation.IsIrreducible) (a : Fˣ) :
    haveI := generalLinear_t2Space F r
    haveI := generalLinear_locallyCompactSpace F r
    haveI := generalLinear_totallyDisconnectedSpace F r
    ∃ (hτ : IsAdmissible τ.representation) (u : ℂˣ), ∀ (t : GeneralLinear r F),
      IsRegularSemisimple t → ∀ j : ℕ, HasCharacterValue τ.representation hτ
        (scalar a ^ j * t) ((u : ℂ) ^ j * kpLinearCharacter τ t) := by
  classical
  have := generalLinear_t2Space F r
  have := generalLinear_locallyCompactSpace F r
  have := generalLinear_totallyDisconnectedSpace F r
  have hτ : IsAdmissible τ.representation :=
    (AllField.CuspidalSupport.cuspidalEmbedding F (LocalFieldData.ofInstances F) r τ hi).1
  obtain ⟨χ,hχ⟩ := (admissibleSchur_centralCharacter τ.representation hτ hi).exists
  let z : Subgroup.center (GeneralLinear r F) := ⟨scalar a,
    Subgroup.mem_center_iff.mpr fun g => (Matrix.GeneralLinearGroup.scalar_commute a g).symm⟩
  refine ⟨hτ, χ z, ?_⟩
  intro t ht j
  obtain ⟨b,hb⟩ := BaseChange.ordinaryRegularSemisimpleCharacterValues_charZero F r
    τ.representation hτ hi t ht
  have hv : HasCharacterValue τ.representation hτ t (kpLinearCharacter τ t) := by
    have ex : ∃ b : ℂ, ∃ h : IsAdmissible τ.representation, HasCharacterValue τ.representation h t b :=
      ⟨b, hτ, hb⟩
    rw [kpLinearCharacter, dite_eq_left ex]
    exact ex.choose_spec.choose_spec
  apply BaseChange.hasCharacterValue_mul_left_of_scalar hv
  intro v
  have he := hχ.2 (z ^ j) v
  rw [map_pow] at he
  simpa [z] using he

variable {B : BlockShape r}

local instance blockT2 (i : Fin B.length) : T2Space (GeneralLinear (B.size i) F) :=
  generalLinear_t2Space F _
local instance blockLC (i : Fin B.length) : LocallyCompactSpace (GeneralLinear (B.size i) F) :=
  generalLinear_locallyCompactSpace F _
local instance blockTD (i : Fin B.length) : TotallyDisconnectedSpace (GeneralLinear (B.size i) F) :=
  generalLinear_totallyDisconnectedSpace F _

/-- The blockwise scalar shift has a single geometric multiplier independent of the tuple. -/
theorem kpLinearValues_external (J : SmoothRep.{0, 0, 0} ℂ (B.Levi F))
    (τ : ∀ i, SmoothRep.{0, 0, 0} ℂ (GeneralLinear (B.size i) F))
    (e : J.representation.Equiv (FiniteTensor.externalSmoothObject τ).representation)
    (hi : ∀ i, (τ i).representation.IsIrreducible) (a : Fin B.length → Fˣ) :
    let z : B.Levi F := fun i => scalar (a i)
    ∃ (hJ : IsAdmissible J.representation) (u : ℂˣ), ∀ t : B.Levi F,
      (∀ i, IsRegularSemisimple (t i)) → ∀ j : ℕ,
      HasCharacterValue J.representation hJ (z ^ j * t)
        ((u : ℂ) ^ j * ∏ i, kpLinearCharacter (τ i) (t i)) := by
  classical
  have : ∀ i, SecondCountableTopology (GeneralLinear (B.size i) F) := fun _ =>
    generalLinear_secondCountableTopology F _
  intro z
  choose hτ u hu using fun i => scalarShift (τ i) (hi i) (a i)
  have hext := FiniteTensor.isAdmissible_external _ hτ
  have hJ := isAdmissible_of_equiv e.symm hext
  refine ⟨hJ, ∏ i, u i, ?_⟩
  intro t ht j
  apply (JacquetLanglands.hasCharacterValue_iff_of_equivariant _ hJ _ hext e.toLinearEquiv
    (Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap) _ _).mpr
  have hv := BaseChange.hasTwistedCharacterValue_external (fun i => (τ i).representation) hτ
    (fun _ => 1) (z ^ j * t) (fun i => (u i : ℂ) ^ j * kpLinearCharacter (τ i) (t i))
    (fun i => (BaseChange.hasTwistedCharacterValue_one_iff _ _ _ _).mpr (hu i _ (ht i) j))
  rw [PiTensorProduct.map_one, BaseChange.hasTwistedCharacterValue_one_iff,
    Finset.prod_mul_distrib, Finset.prod_pow] at hv
  simpa using hv

/-- The character of the zero Jacquet module vanishes everywhere. -/
theorem kpLinearValues_zero {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (J : SmoothRep.{0, 0, 0} ℂ G) [Subsingleton J] :
    ∃ hJ : IsAdmissible J.representation, ∀ g : G, HasCharacterValue J.representation hJ g 0 := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have hJ : IsAdmissible J.representation := ⟨J.isSmooth, fun _ => inferInstance⟩
  refine ⟨hJ, fun g μ _ => ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun f _ => ?_⟩⟩
  rw [Character.distribution_eq_zero_of_subsingleton μ J hJ, LinearMap.zero_apply, zero_mul]

end Langlands.KazhdanPatterson
