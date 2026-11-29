import Langlands.BaseChange.LeviSigmaDiscreteFiniteness
import Langlands.BaseChange.NormalizedProductEntrywiseAut
import Langlands.BaseChange.TwistedCharacter.ExactSupportTwistFiniteness
import Langlands.Representation.CuspidalSupport.LeviAdmissibleFactorizationProof
import Langlands.Representation.Exponents.CuspidalInductionJacquetConstituentReduction
import Langlands.Representation.Tensor.ExternalSubquotient

/-! # Orbit finiteness over tuples of exact cuspidal supports on a Levi product -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Classification PadicField.TopologicalData

universe u v z

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} (T : E.TopologicalData)
  {F : Type u} [Field F] [TopologicalSpace F] [Algebra F E.Carrier]
  (σ : E.Carrier ≃ₐ[F] E.Carrier)
  {n : ℕ} (B : BlockShape n)

omit [TopologicalSpace F] in
/-- The actual admissible factorization of a σ-stable irreducible Levi
representation has σ-stable factors. -/
theorem exists_sigmaStable_leviBlockFactors (hn : 0 < n) :
    letI := T.topology
    ∀ (P : SmoothRep.{0,v,z} ℂ (B.Levi E.Carrier)),
      P.IsAdmissible → P.IsIrreducible → IsLeviSigmaStable σ B P.representation →
      ∃ A : ∀ i, SmoothRep.{0,v,z} ℂ (GeneralLinear (B.size i) E.Carrier),
        (∀ i, (A i).IsAdmissible ∧ (A i).IsIrreducible ∧
          IsSigmaStable σ (B.size i) (A i).representation) ∧
        Nonempty (P.representation.Equiv (B.blockTensor (fun i => (A i).representation))) := by
  let := T.topology
  intro P hP hi ⟨A⟩
  obtain ⟨R, hRi, hRa, ⟨e⟩⟩ :=
    CuspidalSupport.padicLeviAdmissibleFactorization.{v,z} p E T n hn B P hi hP
  let ρ := fun i => (R i).representation
  let ρ' := fun i => (ρ i).comp (entrywiseAut σ (B.size i)).toMonoidHom
  let A' := (e.symm.trans A).trans
    (FiniteTensorFiltration.compCongr e (leviAut σ B).toMonoidHom)
  let f : (FiniteTensor.external ρ).Equiv (FiniteTensor.external ρ') :=
    A'.trans (equivOfRepresentationEq (blockTensor_comp_leviAut σ B ρ))
  refine ⟨R, fun i => ⟨hRa i, hRi i, ?_⟩, ⟨e⟩⟩
  obtain ⟨fi⟩ := CuspidalInductionJacquetConstituent.nonempty_equiv_of_isSubquotient
    ((CuspidalSupport.isIrreducible_comp_mulEquiv_iff (ρ i) (entrywiseAut σ _)).mpr (hRi i))
    (hRi i) (FiniteTensor.isSubquotient_factor_of_external ρ' ρ hRi
      (WeylBranchPieces.IsSubquotient.of_equiv f.symm) i)
  exact ⟨fi.symm⟩

/-- In each block, a factor of the given representation has the specified
exact supercuspidal support after a determinant twist. -/
def leviSupportTwistSelection
    (s : Fin B.length → Multiset (CuspidalDatum.{z,v} T)) :
    letI := T.topology
    ∀ (X : Type z) [AddCommGroup X] [Module ℂ X], Representation ℂ (B.Levi E.Carrier) X → Prop := by
  let := T.topology
  intro X _ _ π
  exact ∃ A : ∀ i, SmoothRep.{0,v,z} ℂ (GeneralLinear (B.size i) E.Carrier),
    (∀ i, (A i).IsAdmissible ∧ (A i).IsIrreducible ∧
      IsSigmaStable σ (B.size i) (A i).representation ∧
      supportTwistSelection T (B.size i) (s i) (A i) (A i).representation) ∧
    Nonempty (π.Equiv (B.blockTensor (fun i => (A i).representation)))

/-- The stable irreducible admissible representations lying over the
unramified orbit of a tuple of exact supports have a finite orbit cover. -/
def LeviExactSupportTwistFinitenessStatement : Prop :=
  letI := T.topology
  IsModuleTopology F E.Carrier →
    ∀ (s : Fin B.length → Multiset (CuspidalDatum.{z,v} T)),
      (∀ i, ((s i).map CuspidalDatum.rank).sum = B.size i) →
      ∃ S : Finset (SmoothRep.{0,v,z} ℂ (B.Levi E.Carrier)),
        (∀ Q ∈ S, Q.IsAdmissible ∧ Q.IsIrreducible ∧ IsLeviSigmaStable σ B Q.representation) ∧
        ∀ (X : Type z) [AddCommGroup X] [Module ℂ X] (π : Representation ℂ (B.Levi E.Carrier) X),
          leviSupportTwistSelection T σ B s X π →
            ∃ Q ∈ S, IsUnramifiedTwistOf (leviAut σ B) Q.representation π

theorem leviExactSupportTwistFiniteness :
    LeviExactSupportTwistFinitenessStatement.{u,v,z} T σ B := by
  classical
  let := T.topology
  intro hModule s hs
  have hC (i : Fin B.length) :=
    exactSupportTwistFiniteness.{u,v,z} T σ hModule (B.size i) (B.positive i) (s i) (hs i)
  choose C hC hfin using hC
  let Q (j : ∀ i, C i) : SmoothRep.{0,v,z} ℂ (B.Levi E.Carrier) :=
    FiniteTensor.externalSmoothObject (fun i => (j i).val)
  refine ⟨Finset.univ.image Q, ?_, ?_⟩
  · intro R hR
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hR
    have h (i : Fin B.length) := hC i (j i).val (j i).property
    let a := fun i => (j i).val.representation
    let : ∀ i, (a i).IsIrreducible := fun i => (h i).2.1
    exact ⟨FiniteTensor.isAdmissible_external a (fun i => (h i).1),
      FiniteTensor.isIrreducible_external a
        (fun i φ => (admissibleSchur_scalarEndomorphism _ (h i).1 (h i).2.1 φ).exists),
      isLeviSigmaStable_blockTensor σ B (fun i => (h i).2.2.some)⟩
  · rintro X _ _ π ⟨A, hA, ⟨e⟩⟩
    choose R hR ht using fun i => hfin i (A i) (A i).representation
      (hA i).1 (hA i).2.1 (hA i).2.2.1 (hA i).2.2.2
    let j : ∀ i, C i := fun i => ⟨R i, hR i⟩
    refine ⟨Q j, Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩
    obtain ⟨ψ, hψ, hψσ, ⟨e'⟩⟩ := blockTensor_isUnramifiedTwistOf σ B A R ht
    exact ⟨ψ, hψ, hψσ, ⟨e.trans e'⟩⟩

end Langlands.BaseChange
