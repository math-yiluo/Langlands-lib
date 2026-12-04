import Langlands.Automorphic.InducedReciprocityIrreducible
import Langlands.Automorphic.InducedReciprocityLocalClass
import Langlands.Automorphic.Unramified.InductionBaseChangeHeckeFamily
import Langlands.Combinatorics.FiniteOccurrenceMatching
import Langlands.Correspondence.RankOneReciprocityBijection
import Langlands.VirtualRepresentation.ExactMackey
import Langlands.VirtualRepresentation.Global.RelativeImages
import Langlands.VirtualRepresentation.Weil.ExactCoefficients

/-! # Restriction of an induced reciprocity class to the top completion -/

noncomputable section

set_option autoImplicit false

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

open NumberField
open Langlands.Automorphic.Unramified
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open Langlands.LocalFactor.RankOne Langlands.VirtualRepresentation Langlands.Weil.Local
open ExactGrothendieckGroup RelativeGlobal
open scoped NumberField

variable {F M L : Type} [Field F] [NumberField F] [Field M] [NumberField M]
  [Field L] [NumberField L] [Algebra F M] [Algebra F L] [Algebra M L]
  [IsScalarTower F M L] [IsGalois F L] {c : FundamentalClass.ClassFamily.{0}}
  {v : Global.FinitePlace F} {w : Global.FinitePlace L} [w.asIdeal.LiesOver v.asIdeal]

section Discrete

attribute [local instance] relativeGaloisTopology

set_option maxHeartbeats 1400000 in
private theorem restrict_inducedReciprocity_eq_sum_normConjugates
    (h : FundamentalClass.Restriction c) (ξ : HeckeCharacter M)
    (e : ReciprocityCandidate (towerPadicField v w))
    (j : localWeilGroup (towerPadicField v w) →ₜ* RelativeWeilGroup c F L)
    (hj : ∀ y, j y = (inclusion c F L (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w
      (reciprocityUnits (towerPadicField v w) e y)))⁻¹)
    {n : ℕ} (hn : n = Module.finrank F M) :
    ∃ ρ : Fin n → L ≃ₐ[F] L,
      continuousRestrict j
          (ofRepresentation _ ⟨inducedReciprocityRepresentation.{0, 0} c F M L h ξ,
            inducedReciprocityRepresentation_isContinuous_discrete c F M L h ξ⟩) =
        ∑ i, characterClass.{0, 0} (weilCharacter (towerPadicField v w) e
          (quasicharacterAt w (residuePrime_eq v w)
            ((WeakInduction.conjugateNormFamily ξ ρ i).finiteComponent w))) := by
  classical
  let : IsGalois M L := IsGalois.tower_top_of_isGalois F M L
  let H := (restrictionInclusion c F L M h).toMonoidHom.range
  have hcontain : (inclusion c F L).range ≤ H := by
    rintro _ ⟨b, rfl⟩
    exact ⟨inclusion c M L b, restrictionInclusion_inclusion c F L M h b⟩
  let : H.FiniteIndex := Subgroup.finiteIndex_of_le hcontain
  let : Fintype (RelativeWeilGroup c F L ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  let I := FiniteRepresentation.Induction.Cosets H
  have hcard : Fintype.card I = n := by
    change Fintype.card (Quotient (QuotientGroup.rightRel H)) = n
    rw [QuotientGroup.card_quotient_rightRel, ← Nat.card_eq_fintype_card]
    exact (index_range_restrictionInclusion c F M L h).trans hn.symm
  let order : I ≃ Fin n := Fintype.equivOfCardEq (hcard.trans (Fintype.card_fin n).symm)
  let σ (i : I) := projection c F L i.out
  let ρ (i : Fin n) := σ (order.symm i)
  let K := towerPadicField v w
  let θ (i : I) : localWeilGroup K →ₜ* ℂˣ :=
    weilCharacter K e (quasicharacterAt w (residuePrime_eq v w)
      ((WeakInduction.conjugateNormFamily ξ σ i).finiteComponent w))
  refine ⟨ρ, ?_⟩
  let A := inducedReciprocityRepresentation.{0, 0} c F M L h ξ
  let χ : H →* ℂˣ := rangeReciprocityCharacter c F M L h ξ
  let B := FiniteRepresentation.characterLine.{0, 0} χ
  let Arest : FiniteRepresentation.ContinuousObjects.{0, 0} (localWeilGroup K) :=
    ⟨FiniteRepresentation.restrict j.toMonoidHom A,
      FiniteRepresentation.isContinuous_restrict j.toMonoidHom j.continuous
        (inducedReciprocityRepresentation_isContinuous_discrete c F M L h ξ)⟩
  let iso := inducedReciprocityRepresentationEquiv.{0, 0} c F M L h ξ
  let coord := FiniteRepresentation.Induction.coordinates H B
  let eval : Arest.val ≃ₗ[ℂ] ((i : I) → (FiniteRepresentation.continuousCharacterLine.{0, 0} (θ i)).val) :=
    iso.toLinearEquiv.trans coord
  have hdiag (y : localWeilGroup K) (f : Arest.val) (i : I) :
      eval (Arest.val.representation y f) i =
        (FiniteRepresentation.continuousCharacterLine.{0, 0} (θ i)).val.representation y (eval f i) := by
    let b := IdeleClassGroup.ofAdicCompletion (𝓞 L) L w (reciprocityUnits K e y)
    let b' := ideleClassEquiv (σ i).toRingEquiv (b⁻¹)
    have hconj : i.out * j y * i.out⁻¹ = inclusion c F L b' := by
      rw [hj y]
      change i.out * (inclusion c F L b)⁻¹ * i.out⁻¹ = _
      rw [← map_inv]
      exact conjugation c F L i.out b⁻¹
    let a : H := ⟨inclusion c F L b', hcontain ⟨b', rfl⟩⟩
    have hamul : (a : RelativeWeilGroup c F L) * i.out = i.out * j y := by
      change inclusion c F L b' * i.out = _
      rw [← hconj, inv_mul_cancel_right]
    have ha : χ a = θ i y := by
      change rangeReciprocityCharacter c F M L h ξ a = _
      rw [rangeReciprocityCharacter_inclusion c F M L h ξ b']
      change (ξ (ideleClassNorm (K := M) (ideleClassEquiv (σ i).toRingEquiv b⁻¹)))⁻¹ = _
      rw [map_inv, map_inv, map_inv, inv_inv]
      rfl
    have hint := LinearMap.congr_fun (iso.isIntertwining' (j y)) f
    change coord (iso (A.representation (j y) f)) i = (θ i y : ℂ) • coord (iso f) i
    change iso (A.representation (j y) f) =
      (FiniteRepresentation.induce H B).representation (j y) (iso f) at hint
    rw [hint]
    change (iso f).val (i.out * j y) = (θ i y : ℂ) • (iso f).val i.out
    rw [← hamul]
    exact ((iso f).property a i.out).trans (by
      change (χ a : ℂ) • (iso f).val i.out = _
      rw [ha])
  unfold continuousRestrict
  rw [restrict_ofRepresentation]
  calc
    _ = ∑ i : I, characterClass.{0, 0} (θ i) :=
      ofRepresentation_eq_sum_of_equiv_pi Arest
        (fun i => FiniteRepresentation.continuousCharacterLine (θ i)) eval hdiag
    _ = ∑ i : Fin n, characterClass.{0, 0} (θ (order.symm i)) :=
      (Equiv.sum_comp order.symm (fun i => characterClass.{0, 0} (θ i))).symm

end Discrete

set_option maxHeartbeats 800000 in
/-- At the top completion, the local class of an induced reciprocity representation
restricts to the lines of the conjugate norm characters. The indexing is by right cosets,
so equal characters retain their multiplicities. -/
theorem localExactClass_restrict_eq_sum_normConjugates
    (h : FundamentalClass.Restriction c) (ξ : HeckeCharacter M)
    (e : ReciprocityCandidate (towerPadicField v w))
    (ι : KrullLocalMap c F L v) (hι : IsLocalRelativeWeilMap v w e ι)
    {n : ℕ} (hn : n = Module.finrank F M) :
    ∃ ρ : Fin n → L ≃ₐ[F] L,
      continuousRestrict (completionWeilMap v w)
          (localExactClass F L c v (inducedReciprocityRepresentation.{0, 0} c F M L h ξ)
            (inducedReciprocityRepresentation_isContinuous c F M L h ξ) ι) =
        ∑ i, characterClass.{0, 0} (weilCharacter (towerPadicField v w) e
          (quasicharacterAt w (residuePrime_eq v w)
            ((WeakInduction.conjugateNormFamily ξ ρ i).finiteComponent w))) := by
  let j : letI := relativeGaloisTopology F L
          localWeilGroup (towerPadicField v w) →ₜ* RelativeWeilGroup c F L := by
    letI := relativeGaloisTopology F L
    exact (discreteLocalMap ι).comp (completionWeilMap v w)
  obtain ⟨ρ, hρ⟩ := restrict_inducedReciprocity_eq_sum_normConjugates h ξ e j hι.2.2 hn
  refine ⟨ρ, ?_⟩
  rw [← hρ]
  unfold continuousRestrict localExactClass
  rw [restrict_ofRepresentation, restrict_ofRepresentation]
  exact ofRepresentation_eq_of_equiv _
    (FiniteRepresentation.restrictCompEquiv ι.toMonoidHom (completionWeilMap v w).toMonoidHom _)

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup

namespace Langlands.VirtualRepresentation.LocalWeil

open Langlands.Correspondence Langlands.LocalFactor.RankOne Langlands.Weil.Local
open ExactGrothendieckGroup

private theorem count_ofFn_eq_sum {α : Type*} [DecidableEq α] {n : ℕ}
    (f : Fin n → α) (a : α) : (List.ofFn f).count a = ∑ i, if f i = a then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]
    simp only [beq_iff_eq, Nat.add_comm]

/-- Equality of sums of exact local Weil classes of rank-one characters identifies
their occurrences after reindexing. -/
theorem exists_equiv_of_characterClass_sum_eq {p : ℕ} [Fact p.Prime] (K : PadicField.{0} p)
    (e : LocalFactor.RankOne.ReciprocityCandidate K) {n m : ℕ}
    (χ : Fin n → QuasiCharacter K) (η : Fin m → QuasiCharacter K)
    (heq : (∑ i, characterClass.{0, 0} (weilCharacter K e (χ i))) =
        ∑ i, characterClass.{0, 0} (weilCharacter K e (η i))) :
    ∃ f : Fin n ≃ Fin m, ∀ i, χ i = η (f i) := by
  classical
  let G := localWeilGroup K
  let b (θ : QuasiCharacter K) : Weil.IrreducibleBasis.{0, 0} G :=
    ⟨1, rankOneWeilCharacterClass K e θ⟩
  have hb : Function.Injective b := by
    intro x y h
    apply rankOneWeilCharacterClass_injective K e
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hbclass (θ : QuasiCharacter K) :
      Weil.realizeExact G (generator (b θ)) = characterClass.{0, 0} (weilCharacter K e θ) := by
    rw [Weil.realizeExact_generator]
    rfl
  have hsum : (∑ i, generator (b (χ i))) = ∑ i, generator (b (η i)) := by
    apply Weil.realizeExact_injective G
    simpa only [map_sum, hbclass] using heq
  have hcount {s : ℕ} (a : Fin s → Weil.IrreducibleBasis.{0, 0} G)
      (x : Weil.IrreducibleBasis.{0, 0} G) :
      ((∑ i, generator (a i)) : Weil.IrreducibleLattice.{0, 0} G) x =
        ((List.ofFn a).count x : ℤ) := by
    rw [count_ofFn_eq_sum, Finsupp.finsetSum_apply, Nat.cast_sum]
    simp [generator, Finsupp.single_apply, eq_comm]
  have hmulti : Multiset.ofList (List.ofFn (b ∘ χ)) =
      Multiset.ofList (List.ofFn (b ∘ η)) := by
    apply Multiset.ext.mpr
    intro x
    have hx := congrArg (fun (s : Weil.IrreducibleLattice.{0, 0} G) => s x) hsum
    rw [hcount, hcount] at hx
    simpa only [Multiset.coe_count, Function.comp_def] using Int.ofNat_injective hx
  obtain ⟨f, hf⟩ := Combinatorics.exists_equiv_of_ofFn_multiset_eq _ _ hmulti
  exact ⟨f, fun i => hb (hf i)⟩

end Langlands.VirtualRepresentation.LocalWeil
