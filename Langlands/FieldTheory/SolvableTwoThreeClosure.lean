import Langlands.FieldTheory.SolvablePrimeClosure
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! # Polynomials of degree at most four over the solvable {2,3}-compositum -/

noncomputable section

open IntermediateField Polynomial

namespace Langlands.FieldTheory

universe u v w

variable {k : Type u} {Ω : Type v} [Field k] [Field Ω] [Algebra k Ω]

private theorem IsSolvablePrimeStage.iSup_finite {ι : Type*} [Finite ι] {P : ℕ → Prop}
    (F : ι → IntermediateField k Ω) (hF : ∀ i, IsSolvablePrimeStage P (F i)) :
    IsSolvablePrimeStage P (⨆ i, F i) := by
  classical
  let := Fintype.ofFinite ι
  have hsup (s : Finset ι) : IsSolvablePrimeStage P (s.sup F) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using IsSolvablePrimeStage.bot (P := P)
    | insert i s hi ih =>
        rw [Finset.sup_insert]
        exact (hF i).sup ih
  simpa only [Finset.sup_eq_iSup, Finset.mem_univ, iSup_pos] using hsup Finset.univ

private theorem IsSolvablePrimeStage.of_tower {P : ℕ → Prop} {E F : IntermediateField k Ω}
    (hE : IsSolvablePrimeStage P E) [Algebra E F] [IsScalarTower k E F]
    [FiniteDimensional E F] [IsGalois k F] [Group.IsSolvable (F ≃ₐ[E] F)]
    (hF : ∀ p : ℕ, p.Prime → p ∣ Module.finrank E F → P p) : IsSolvablePrimeStage P F := by
  rcases hE with ⟨hEfin, hEgal, hEsolv, hEprime⟩
  have hsolv : Group.IsSolvable (F ≃ₐ[k] F) := by
    let f : (F ≃ₐ[E] F) →* (F ≃ₐ[k] F) := AlgEquiv.restrictScalarsHom k
    let g : (F ≃ₐ[k] F) →* (E ≃ₐ[k] E) := AlgEquiv.restrictNormalHom E
    apply Group.isSolvable_of_ker_le_range f g
    rw [show g = AlgEquiv.restrictNormalHom E from rfl, AlgEquiv.ker_restrictNormalHom]
    intro σ hσ
    let τ : F ≃ₐ[E] F := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun a =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ (algebraMap E F a) ⟨a, rfl⟩)
    exact ⟨τ, AlgEquiv.ext fun _ => rfl⟩
  refine ⟨FiniteDimensional.trans k E F, inferInstance, hsolv, fun p hp hdiv => ?_⟩
  rw [← Module.finrank_mul_finrank k E F] at hdiv
  exact (hp.dvd_mul.mp hdiv).elim (hEprime p hp) (hF p hp)

private theorem splittingField_stage_of_natDegree_le_four [CharZero k] [IsAlgClosed Ω]
    (p : k[X]) (hdeg : p.natDegree ≤ 4) :
    IsSolvablePrimeStage (fun l => l = 2 ∨ l = 3) (IntermediateField.adjoin k (p.rootSet Ω)) := by
  let S := IntermediateField.adjoin k (p.rootSet Ω)
  have hs : Fact ((p.map (algebraMap k Ω)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hsp : p.IsSplittingField k S := IntermediateField.adjoin_rootSet_isSplittingField hs.1
  have hdim : FiniteDimensional k S := Polynomial.IsSplittingField.finiteDimensional S p
  have hgal : IsGalois k S := {
    to_isSeparable := inferInstance
    to_normal := Normal.of_isSplittingField p }
  have hcard : Nat.card (p.rootSet Ω) ≤ 4 := (p.ncard_rootSet_le Ω).trans hdeg
  have hsolv : Group.IsSolvable (Equiv.Perm (p.rootSet Ω)) := Equiv.Perm.isSolvable hcard
  let e : S ≃ₐ[k] p.SplittingField := Polynomial.IsSplittingField.algEquiv S p
  let f := (Polynomial.Gal.galActionHom p Ω).comp e.autCongr.toMonoidHom
  have hf : Function.Injective f := (Polynomial.Gal.galActionHom_injective p Ω).comp e.autCongr.injective
  refine ⟨hdim, hgal, Group.isSolvable_of_isSolvable_injective hf, fun l hl hdiv => ?_⟩
  have hcardDvd := Subgroup.card_dvd_of_injective f hf
  rw [IsGalois.card_aut_eq_finrank k S, Nat.card_perm] at hcardDvd
  have hle := ((hl.dvd_factorial.mp (hdiv.trans hcardDvd))).trans hcard
  have htwo := hl.two_le
  have hcases : l = 2 ∨ l = 3 ∨ l = 4 := by omega
  rcases hcases with he | he | rfl
  · exact Or.inl he
  · exact Or.inr he
  · exact False.elim ((by decide : ¬Nat.Prime 4) hl)

private theorem map_mem_conjugate_rootSet {E : IntermediateField k Ω} [Normal k E]
    (q : E[X]) (τ : E ≃ₐ[k] E) (σ : Ω ≃ₐ[k] Ω) {x : Ω}
    (hx : x ∈ (q.map τ.toRingHom).rootSet Ω) :
    σ x ∈ (q.map (τ.trans (σ.restrictNormal E)).toRingHom).rootSet Ω := by
  rw [Polynomial.mem_rootSet] at hx ⊢
  have hq : q ≠ 0 := fun h => hx.1 (by rw [h, Polynomial.map_zero])
  refine ⟨Polynomial.map_ne_zero hq, ?_⟩
  have hcomp : (algebraMap E Ω).comp (τ.trans (σ.restrictNormal E)).toRingHom =
      σ.toRingHom.comp ((algebraMap E Ω).comp τ.toRingHom) := by
    apply RingHom.ext
    intro a
    exact AlgEquiv.restrictNormal_commutes σ E (τ a)
  have hroot : q.eval₂ ((algebraMap E Ω).comp τ.toRingHom) x = 0 := by
    rw [← eval₂_map, ← aeval_def]
    exact hx.2
  rw [aeval_def, eval₂_map, hcomp]
  calc
    _ = σ.toRingHom (q.eval₂ ((algebraMap E Ω).comp τ.toRingHom) x) :=
      (Polynomial.hom_eval₂ q ((algebraMap E Ω).comp τ.toRingHom) σ.toRingHom x).symm
    _ = 0 := by rw [hroot, map_zero]

private theorem exists_stage_containing_small_roots [CharZero k] [IsAlgClosed Ω] [Normal k Ω]
    {E : IntermediateField k Ω} (hE : IsSolvablePrimeStage (fun l => l = 2 ∨ l = 3) E)
    (q : E[X]) (hdeg : q.natDegree ≤ 4) :
    ∃ F : IntermediateField k Ω, IsSolvablePrimeStage (fun l => l = 2 ∨ l = 3) F ∧
      q.rootSet Ω ⊆ F := by
  classical
  have hEfin := hE.1
  have hEgal := hE.2.1
  let S : Set Ω := ⋃ τ : E ≃ₐ[k] E, (q.map τ.toRingHom).rootSet Ω
  let M : IntermediateField E Ω := IntermediateField.adjoin E S
  have hM : IsSolvablePrimeStage (fun l => l = 2 ∨ l = 3) M := by
    change IsSolvablePrimeStage _ (IntermediateField.adjoin E S)
    rw [show S = ⋃ τ : E ≃ₐ[k] E, (q.map τ.toRingHom).rootSet Ω from rfl,
      IntermediateField.adjoin_iUnion]
    apply IsSolvablePrimeStage.iSup_finite
    intro τ
    exact splittingField_stage_of_natDegree_le_four _ (by simpa only [natDegree_map] using hdeg)
  have hnormal : Normal k (M.restrictScalars k) := by
    apply IntermediateField.normal_iff_forall_map_le'.mpr
    intro σ
    rw [show M = IntermediateField.adjoin E S from rfl, IntermediateField.restrictScalars_adjoin_eq_sup,
      IntermediateField.map_sup, IntermediateField.normal_iff_forall_map_eq'.mp hEgal.to_normal σ,
      IntermediateField.adjoin_map]
    refine sup_le le_sup_left (IntermediateField.adjoin_le_iff.mpr ?_)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨τ, hτ⟩ := Set.mem_iUnion.mp hx
    have hle : IntermediateField.adjoin k S ≤ E ⊔ IntermediateField.adjoin k S := le_sup_right
    exact hle (IntermediateField.subset_adjoin k S
      (Set.mem_iUnion.mpr ⟨τ.trans (σ.restrictNormal E), map_mem_conjugate_rootSet q τ σ hτ⟩))
  let : Algebra E ↥(M.restrictScalars k) := (inferInstance : Algebra E M)
  have : IsScalarTower k E ↥(M.restrictScalars k) := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional E ↥(M.restrictScalars k) := hM.1
  have : Group.IsSolvable (↥(M.restrictScalars k) ≃ₐ[E] ↥(M.restrictScalars k)) := hM.2.2.1
  have : IsGalois k (M.restrictScalars k) := { to_isSeparable := inferInstance, to_normal := hnormal }
  refine ⟨M.restrictScalars k, IsSolvablePrimeStage.of_tower hE hM.2.2.2, fun x hx => ?_⟩
  exact IntermediateField.subset_adjoin E S (Set.mem_iUnion.mpr
    ⟨AlgEquiv.refl, by simpa using hx⟩)

/-- The compositum of finite solvable Galois extensions of degree supported on `2` and `3`. -/
abbrev solvableTwoThreeClosure : IntermediateField k Ω :=
  solvablePrimeClosure (fun q => q = 2 ∨ q = 3)

/-- Over the solvable `{2,3}`-compositum in a characteristic-zero algebraic closure,
every polynomial of degree at most four splits. -/
def SolvableTwoThreeClosureSplitsStatement : Prop :=
  ∀ (k : Type u) (Ω : Type v) [Field k] [Field Ω] [Algebra k Ω] [CharZero k]
    [IsAlgClosed Ω] [Normal k Ω]
    (p : (solvableTwoThreeClosure : IntermediateField k Ω)[X]),
    p.natDegree ≤ 4 → p.Splits

theorem solvableTwoThreeClosureSplits : SolvableTwoThreeClosureSplitsStatement.{u, v} := by
  intro k Ω _ _ _ _ _ _ p hp
  classical
  let C : IntermediateField k Ω := solvableTwoThreeClosure
  obtain ⟨E, hE, q, hq⟩ := exists_solvablePrimeStage_polynomial p
  have hdeg : q.natDegree ≤ 4 := by rw [← hq, natDegree_map] at hp; exact hp
  obtain ⟨F, hF, hroots⟩ := exists_stage_containing_small_roots hE q hdeg
  let : Algebra E C := (IntermediateField.inclusion (le_solvablePrimeClosure hE)).toAlgebra
  have : IsScalarTower E C Ω := IsScalarTower.of_algebraMap_eq' rfl
  have hroot : p.rootSet Ω = q.rootSet Ω := by
    rw [← hq]
    change (q.map (algebraMap E C)).rootSet Ω = q.rootSet Ω
    exact Polynomial.rootSet_map Ω C q
  refine Splits.of_splits_map C.val.toRingHom (IsAlgClosed.splits _) fun x hx => ?_
  have hx' : x ∈ p.rootSet Ω := by
    rw [Polynomial.rootSet_def, Polynomial.aroots_def, Finset.mem_coe, Multiset.mem_toFinset]
    exact hx
  rw [hroot] at hx'
  exact ⟨⟨x, le_solvablePrimeClosure hF (hroots hx')⟩, rfl⟩

/-- There is no proper extension of degree two, three or four of this compositum. -/
theorem solvableTwoThreeClosure_finrank_eq_one_of_le_four
    (k : Type u) (Ω : Type v) [Field k] [Field Ω] [Algebra k Ω] [CharZero k]
    [IsAlgClosed Ω] [Normal k Ω] (L : Type w) [Field L]
    [Algebra (solvableTwoThreeClosure : IntermediateField k Ω) L]
    [FiniteDimensional (solvableTwoThreeClosure : IntermediateField k Ω) L]
    (hL : Module.finrank (solvableTwoThreeClosure : IntermediateField k Ω) L ≤ 4) :
    Module.finrank (solvableTwoThreeClosure : IntermediateField k Ω) L = 1 := by
  let C : IntermediateField k Ω := solvableTwoThreeClosure
  obtain ⟨x, hx⟩ := Field.exists_primitive_element C L
  have hxi := IsIntegral.of_finite C x
  have hdeg : (minpoly C x).natDegree = Module.finrank C L := by
    rw [← IntermediateField.adjoin.finrank hxi, hx, IntermediateField.finrank_top']
  rw [← hdeg]
  exact (solvableTwoThreeClosureSplits k Ω _ (hdeg.trans_le hL)).natDegree_eq_one_of_irreducible
    (minpoly.irreducible hxi)

end Langlands.FieldTheory
