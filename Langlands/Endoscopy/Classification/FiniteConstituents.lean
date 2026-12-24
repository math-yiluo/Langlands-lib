import Langlands.Endoscopy.Classification.SummandTrace
import Langlands.Representation.Category.Subquotients
import Langlands.Representation.Induction.PermutationInvariants
import Langlands.Representation.Unitary.AdmissibleSemisimplicityProof
import Langlands.Representation.Unitary.HermitianAdmissibleProof
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Mathlib.LinearAlgebra.DFinsupp

/-! # Finite lists of irreducible constituents with projections -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup
open SmoothRep HarmonicAnalysis
open scoped Classical
universe g r o v

/-- A finite enumeration of admissible classes, with repetitions. -/
structure ConstituentList (L : LocalGroup.{g}) where
  length : ℕ
  label : Fin length → LocalGroup.Irr.{g,r} L

namespace ConstituentList
variable {L : LocalGroup.{g}} (D : ConstituentList.{g,r} L)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ L.X V)

def classes : L.Irr →₀ ℂ := ∑ j, Finsupp.single (D.label j) 1

def Splits : Prop :=
  Nonempty (Summands ρ (fun j => (L.model (D.label j)).representation))

theorem Splits.lift {D : ConstituentList.{g,r} L} {ρ : Representation ℂ L.X V}
    (h : D.Splits ρ) :
    Nonempty (Summands ρ (fun j : ULift.{o} (Fin D.length) =>
      (L.model (D.label j.down)).representation)) := by
  obtain ⟨S⟩ := h
  refine ⟨⟨fun j => S.inc j.down, fun j => S.proj j.down,
    fun j => S.retract j.down, fun j k h => S.orthogonal j.down k.down
      (fun e => h (ULift.ext e)), ?_⟩⟩
  intro y
  exact (Equiv.sum_comp (Equiv.ulift : ULift.{o} (Fin D.length) ≃ Fin D.length)
    (fun j => S.inc j (S.proj j y))).trans (S.total y)

theorem Splits.character {D : ConstituentList.{g,r} L} {ρ : Representation ℂ L.X V}
    (h : D.Splits ρ) (ha : IsAdmissible ρ) (f : SchwartzBruhat L.X) :
    Character.distribution L.haar ρ ha f = ∑ j, L.theta (D.label j) f := by
  obtain ⟨S⟩ := h
  have ht := Summands.trace_scalar L S ha (fun j => (D.label j).property)
    LinearMap.id (fun _ => 1) (fun _ y => (one_smul ℂ _).symm) f
  simp only [one_mul] at ht
  exact ht

end ConstituentList

variable (L : LocalGroup.{g}) {V : Type r} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ L.X V)

/-- Pass from the group algebra decomposition to the chosen models of
the individual classes. All inclusion and projection identities are retained. -/
theorem constituents_of_semisimple (ha : IsAdmissible ρ)
    (hfin : Module.Finite (MonoidAlgebra ℂ L.X) ρ.asModule)
    (hs : ρ.IsSemisimpleRepresentation) :
    ∃ D : ConstituentList.{g,r} L, D.Splits ρ := by
  let R := MonoidAlgebra ℂ L.X
  let A := SmoothRep.of ρ ha.1
  have : IsSemisimpleModule R ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp hs
  obtain ⟨n,S,e,hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R ρ.asModule
  let U (j : Fin n) := Subrepresentation.ofSubmodule' (S j)
  let M (j : Fin n) := A.subrepresentation (U j)
  let E (j : Fin n) : (M j).representation.asModule ≃ₗ[R] S j :=
    LinearEquiv.ofBijective
      ((Representation.IntertwiningMap.equivLinearMapAsModule _ _
        (hom (A.subtype (U j)))).codRestrict (S j) (fun v => v.property))
      ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h),
        fun v => ⟨⟨v.val, v.property⟩, rfl⟩⟩
  have models (j : Fin n) : ∃ c : LocalGroup.Irr.{g,r} L,
      Nonempty ((L.model c).representation.Equiv (M j).representation) := by
    have hi : (M j).IsIrreducible :=
      (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
        ((E j).isSimpleModule_iff.mpr (hS j))
    have had := isAdmissible_of_injective (hom (A.subtype (U j))) (A.subtype_injective (U j)) ha
    let c := irreducibleIsoClass (M j) hi
    obtain ⟨u⟩ := (irreducibleIsoClass_eq_iff_nonempty_equiv
      c.exists_eq.choose_spec.choose hi).mp c.exists_eq.choose_spec.choose_spec
    exact ⟨⟨c,isAdmissible_of_equiv u.symm had⟩,⟨u⟩⟩
  choose label u using models
  let F (j : Fin n) : (L.model (label j)).representation.asModule ≃ₗ[R] S j :=
    (Langlands.Induction.asModuleLinearEquiv (u j).some).trans (E j)
  let inc (j : Fin n) : (L.model (label j)).representation.IntertwiningMap ρ :=
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm
      (e.symm.toLinearMap.comp ((DFinsupp.lsingle j).comp (F j).toLinearMap))
  let proj (j : Fin n) : ρ.IntertwiningMap (L.model (label j)).representation :=
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm
      ((F j).symm.toLinearMap.comp ((DFinsupp.lapply j).comp e.toLinearMap))
  refine ⟨⟨n,label⟩,⟨⟨inc,proj,?_,?_,?_⟩⟩⟩
  · intro j y
    change (F j).symm (e (e.symm (DFinsupp.single j (F j y))) j) = y
    rw [e.apply_symm_apply, DFinsupp.single_eq_same]
    exact (F j).symm_apply_apply y
  · intro j k h y
    change (F j).symm (e (e.symm (DFinsupp.single k (F k y))) j) = 0
    rw [e.apply_symm_apply, DFinsupp.single_eq_of_ne h, map_zero]
  · intro y
    change ∑ j, e.symm (DFinsupp.single j (F j ((F j).symm (e y j)))) = y
    simp_rw [LinearEquiv.apply_symm_apply]
    rw [← map_sum, ← DFinsupp.sum_of_support_subset (f := e y) (g := DFinsupp.single)
      (Finset.subset_univ _) (fun j _ => DFinsupp.single_zero j), DFinsupp.sum_single]
    exact e.symm_apply_apply y

theorem constituents_of_unitary (ha : IsAdmissible ρ)
    (hfin : Module.Finite (MonoidAlgebra ℂ L.X) ρ.asModule) (hu : IsUnitarizable ρ) :
    ∃ D : ConstituentList.{g,r} L, D.Splits ρ :=
  L.constituents_of_semisimple ρ ha hfin (admissibleUnitarySemisimplicity L.X
    (Renard.CompactRepresentation.HermitianProof.compactOpenCofinal L.X) V ρ ha hu)

end Langlands.Endoscopy.Classification.LocalGroup
