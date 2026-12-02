import Langlands.Global.Arithmetic.HarrisProposition48GeneralMackeyConstituent
import Langlands.Global.Arithmetic.HenniartMonomialCyclicStep
import Langlands.Global.Arithmetic.HarrisProposition48MackeyGaloisProof
import Langlands.Global.Arithmetic.HarrisProposition48MackeyCharacterProof
import Langlands.Global.Arithmetic.HarrisProposition48MackeyCMProof
import Langlands.Global.HeckeConjugateInverseUnitary
import Langlands.ClassFieldTheory.Global.FundamentalClassProof
import Langlands.ClassFieldTheory.Local.LocalRelativeClassFormationProof
import Langlands.Global.AdelicFunctoriality.IdeleClassNormTowerProof
import Langlands.Automorphic.ArithmeticComapSupercuspidalComponentProof

/-!
# Weak base change of a Mackey constituent along a prime cyclic step

Let `Q` be a spaced Proposition 4.8 problem with the one-place hypotheses and condition
(4.12), and suppose that every such problem of smaller induction degree has a solution
with induced complex-place parameters. Let `K ⊆ K'` be intermediate fields of `L/E` with
`K'/K` cyclic Galois of prime degree `ℓ`. Then every Mackey constituent of `b` over `K` has
a unitary weak base change to `K'` consisting of `1` or `ℓ` cuspidal classes of the same
rank, each of which is a Mackey constituent of some element of `Gal(L/E)` and supercuspidal
at every place of `K'` above the auxiliary place.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open NumberField IsDedekindDomain Langlands.Automorphic Langlands.Automorphic.Unramified
open AdelicFunctoriality LocalFactor.CommonClosure
open CuspidalOperatorRealization (IsoClass)
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Global.RelativeWeilGroup

namespace Proposition48Problem

/-- A cuspidal class over the intermediate field `K` that is a Mackey constituent of some
element of `Gal(L/E)` and is supercuspidal at every place of `K` above `Ps.v`. -/
def IsSupercuspidalMackeyClass (Q : Proposition48Problem.{uF})
    (K : IntermediateField Q.E Q.L) [CompactSpace (AdeleQuotient K)]
    (d : PositiveRankCuspidalClass K) : Prop :=
  (∃ a : Q.L ≃ₐ[Q.E] Q.L, Q.IsMackeyConstituent.{uF, uV} K a d.2) ∧
    ∀ w : FinitePlacesAbove K Q.Ps.v, d.2.HasSupercuspidalComponent.{0, uV} w.1

/-- The Mackey character of `b` over `K'` is the Mackey character of `b` over `K ⊆ K'`
composed with the norm from `K' · b(E')` to `K · b(E')`. -/
theorem mackeyCharacter_comp_ideleClassNorm (Q : Proposition48Problem.{uF})
    {K K' : IntermediateField Q.E Q.L} (hKK' : K ≤ K') (b : Q.L ≃ₐ[Q.E] Q.L) :
    letI : Algebra (Q.mackeyField K b) (Q.mackeyField K' b) :=
      (IntermediateField.inclusion (sup_le_sup_right hKK' _)).toAlgebra
    ((Q.mackeyCharacter K b).comp
        (ideleClassNorm (K := Q.mackeyField K b) (L := Q.mackeyField K' b)) :
          HeckeCharacter (Q.mackeyField K' b)) =
      Q.mackeyCharacter K' b := by
  let : Algebra (Q.mackeyField K b) (Q.mackeyField K' b) :=
    (IntermediateField.inclusion (sup_le_sup_right hKK' _)).toAlgebra
  let A₀ := Q.conjugateField b
  let : Algebra A₀ (Q.mackeyField K b) :=
    (IntermediateField.inclusion (show A₀ ≤ Q.mackeyField K b from le_sup_right)).toAlgebra
  let : Algebra A₀ (Q.mackeyField K' b) :=
    (IntermediateField.inclusion (show A₀ ≤ Q.mackeyField K' b from le_sup_right)).toAlgebra
  let : IsScalarTower A₀ (Q.mackeyField K b) (Q.mackeyField K' b) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine ContinuousMonoidHom.ext fun x => ?_
  change Q.conjugateCharacter b (ideleClassNorm (K := A₀) (L := Q.mackeyField K b)
      (ideleClassNorm (K := Q.mackeyField K b) (L := Q.mackeyField K' b) x)) =
    Q.conjugateCharacter b (ideleClassNorm (K := A₀) (L := Q.mackeyField K' b) x)
  rw [← ideleClassNormTower A₀ (Q.mackeyField K b) (Q.mackeyField K' b) x]

/-- **The step.** Every Mackey constituent of `b` over `K` has a unitary weak base change to
the prime cyclic extension `K' ⊇ K` made of `1` or `[K' : K]` cuspidal classes of the same
rank, each a Mackey constituent of some element of `Gal(L/E)` and supercuspidal at every
place of `K'` above `Ps.v`. The classes are the Galois conjugates of one Mackey constituent
of `b` over `K'`, supplied by the solutions of smaller problems. -/
theorem exists_supercuspidalMackeyWeakBaseChange (Q : Proposition48Problem.{uF})
    (hQ : Q.IsAuxiliaryExactStabilizerValid) (hQs : Q.IsSpaced)
    (ih : ∀ R : Proposition48Problem.{uF}, R.inductionDegree < Q.inductionDegree →
      R.IsAuxiliaryExactStabilizerValid → R.IsSpaced → R.HasParameterSolution.{uF, uV})
    (K K' : IntermediateField Q.E Q.L) (hKK' : K ≤ K')
    (hGal : letI := (IntermediateField.inclusion hKK').toAlgebra; IsGalois K K')
    (hprime : letI := (IntermediateField.inclusion hKK').toAlgebra;
      (Module.finrank K K').Prime)
    (b : Q.L ≃ₐ[Q.E] Q.L) {r : ℕ}
    (T : letI := compactSpace_adeleQuotient K; IsoClass K r)
    (hT : letI := compactSpace_adeleQuotient K; Q.IsMackeyConstituent.{uF, uV} K b T) :
    letI := compactSpace_adeleQuotient K
    letI := compactSpace_adeleQuotient K'
    letI := (IntermediateField.inclusion hKK').toAlgebra
    ∃ DE : IsobaricData K', DE.IsUnitary ∧
      IsobaricData.IsWeakBaseChangeOf.{0, 0, uV, uV} DE
        (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank T)) ∧
      (∀ d ∈ DE, ∀ d' ∈ DE, d.1 = d'.1) ∧
      (Multiset.card DE = 1 ∨ Multiset.card DE = Module.finrank K K') ∧
      ∀ d ∈ DE, Q.IsSupercuspidalMackeyClass.{uF, uV} K' d := by
  classical
  have hQ' := hQ
  obtain ⟨-, -, -, hnormal, -, -, -, -, -, halg, hreg, hconj, -⟩ := hQ'
  let : IsNormalClosure Q.E Q.E' Q.L := hnormal
  let : Normal Q.E Q.L := IsNormalClosure.normal (K := Q.E')
  let : IsGalois Q.E Q.L := ⟨⟩
  let : IsCMField Q.L := CMRealization.isCMField_of_normalClosure Q.E Q.E' Q.L
  let : IsCMField K := CMRealization.isCMField_intermediateField K
  let : IsCMField K' := CMRealization.isCMField_intermediateField K'
  let : IsCMField (Q.mackeyField K b) :=
    CMRealization.isCMField_intermediateField (Q.mackeyField K b)
  let : IsCMField (Q.mackeyField K' b) :=
    CMRealization.isCMField_intermediateField (Q.mackeyField K' b)
  let : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  let : CompactSpace (AdeleQuotient K') := compactSpace_adeleQuotient K'
  let : Algebra K K' := (IntermediateField.inclusion hKK').toAlgebra
  let : IsScalarTower K K' Q.L := .of_algebraMap_eq' rfl
  let : IsGalois K K' := hGal
  let : IsGalois K Q.L := IsGalois.tower_top_of_isGalois Q.E K Q.L
  let : IsGalois K' Q.L := IsGalois.tower_top_of_isGalois Q.E K' Q.L
  set M := Q.mackeyField K b with hM
  set M₁ := Q.mackeyField K' b with hM₁
  have hKM : K ≤ M := le_sup_left
  have hMM₁ : M ≤ M₁ := sup_le_sup_right hKK' _
  have hK'M₁ : K' ≤ M₁ := le_sup_left
  let : Algebra K M := (IntermediateField.inclusion hKM).toAlgebra
  let : IsScalarTower K M Q.L := .of_algebraMap_eq' rfl
  let : Algebra K M₁ := (IntermediateField.inclusion (hKK'.trans hK'M₁)).toAlgebra
  let : IsScalarTower K M₁ Q.L := .of_algebraMap_eq' rfl
  let : Algebra M M₁ := (IntermediateField.inclusion hMM₁).toAlgebra
  let : IsScalarTower M M₁ Q.L := .of_algebraMap_eq' rfl
  let : Algebra K' M₁ := (IntermediateField.inclusion hK'M₁).toAlgebra
  -- an arithmetic family of global fundamental classes
  choose I hI using Langlands.ClassFieldTheory.Local.localRelativeClassFormation.{0}
  have hI' : ∀ (p : ℕ) [Fact p.Prime],
      (I p).RelativeClassFormation ∧ (I p).ArithmeticNormalization :=
    fun p _ => ⟨(hI p).2.1, (hI p).1⟩
  obtain ⟨cl, ⟨hgen, hres, hinf, hloc⟩, -⟩ := globalFundamentalClassStatement.{0}.2 I hI'
  have hcl : IsArithmeticClassFamily cl := ⟨I, hI', hgen, hres, hinf, hloc⟩
  -- the Mackey characters of `b` over `K` and `K'`
  obtain ⟨-, hregM, hconjM⟩ := mackeyCharacter_inherits Q K b _ halg hreg hconj
  have hξ : (Q.mackeyCharacter K b).IsUnitary :=
    HeckeConjugateInverse.isUnitary_of_isConjugateInverse _ hconjM
  obtain ⟨-, -, hconjM₁⟩ := mackeyCharacter_inherits Q K' b _ halg hreg hconj
  have hchar : ((Q.mackeyCharacter K b).comp (ideleClassNorm (K := M) (L := M₁)) :
      HeckeCharacter M₁) = Q.mackeyCharacter K' b :=
    Q.mackeyCharacter_comp_ideleClassNorm hKK' b
  have hξ₁ : HeckeCharacter.IsUnitary
      ((Q.mackeyCharacter K b).comp (ideleClassNorm (K := M) (L := M₁)) :
        HeckeCharacter M₁) := by
    rw [hchar]
    exact HeckeConjugateInverse.isUnitary_of_isConjugateInverse _ hconjM₁
  -- one Mackey constituent of `b` over `K'`
  have hK' : 1 < Module.finrank Q.E K' := by
    let : IsScalarTower Q.E K K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : Module.Free K K' := Module.Free.of_divisionRing _ _
    rw [← Module.finrank_mul_finrank Q.E K K']
    have h1 : 0 < Module.finrank Q.E K := Module.finrank_pos
    have h2 := hprime.two_le
    nlinarith
  obtain ⟨r', S', -, hS'b, hS'v, -⟩ := Q.exists_supercuspidalMackeyConstituent hQ hQs ih K' hK' b
  have hind₁ : S'.isoClass.IsWeakAutomorphicInductionOf.{0, 0, uV}
      ((Q.mackeyCharacter K b).comp (ideleClassNorm (K := M) (L := M₁)) :
        HeckeCharacter M₁) := by
    rw [hchar]
    exact hS'b
  -- the compositum `K' · (K · b(E')) = K' · b(E')`
  have hED₁ : ∀ e : K', ∃ d : M₁, algebraMap M₁ Q.L d = algebraMap K' Q.L e :=
    fun e => ⟨IntermediateField.inclusion hK'M₁ e, rfl⟩
  have hD₁ : ∀ σ : Q.L ≃ₐ[K] Q.L, (∀ d : M, σ (algebraMap M Q.L d) = algebraMap M Q.L d) →
      (∀ e : K', σ (algebraMap K' Q.L e) = algebraMap K' Q.L e) →
      ∀ d : M₁, σ (algebraMap M₁ Q.L d) = algebraMap M₁ Q.L d := by
    intro σ hσM hσK' d
    let σE : Q.L ≃ₐ[Q.E] Q.L := σ.restrictScalars Q.E
    have h1 : σE ∈ (K' ⊔ M).fixingSubgroup := by
      rw [IntermediateField.fixingSubgroup_sup]
      exact ⟨(mem_fixingSubgroup_iff _).mpr fun y hy => hσK' ⟨y, hy⟩,
        (mem_fixingSubgroup_iff _).mpr fun y hy => hσM ⟨y, hy⟩⟩
    have h2 : M₁ ≤ K' ⊔ M := sup_le le_sup_left (le_sup_right.trans le_sup_right)
    exact (mem_fixingSubgroup_iff _).mp (IntermediateField.fixingSubgroup_le h2 h1) _ d.2
  -- the Mackey constituents at every `g`, identified through the compositum
  have hcoset := fun g : RelativeWeilGroup cl K Q.L =>
    exists_mackeyReciprocityConstituent_equiv_of_compositum.{0} cl K M M₁ Q.L hres K' hED₁ hD₁
      (Q.mackeyCharacter K b) g
  choose M' f hf eM using hcoset
  let ρ : RelativeWeilGroup cl K Q.L → K' ≃ₐ[K] K' := fun g =>
    (projection cl K Q.L g).restrictNormal K'
  let τ : RelativeWeilGroup cl K Q.L → K' ≃+* K' := fun g => (ρ g).toRingEquiv
  have hτ : ∀ g (y : K'), f g (algebraMap K' (M' g) y) = algebraMap K' M₁ (τ g y) := by
    intro g y
    apply (algebraMap M₁ Q.L).injective
    rw [← hf g]
    exact (AlgEquiv.restrictNormal_commutes (projection cl K Q.L g) K' y).symm
  let πE : RelativeWeilGroup cl K Q.L → PositiveRankCuspidalClass K' := fun g =>
    PositiveRankCuspidalClass.ofFixedRank (IsoClass.arithmeticComap (τ g) S'.isoClass)
  have hind : ∀ g, (IsoClass.arithmeticComap (τ g) S'.isoClass).IsWeakAutomorphicInductionOf.{
      0, 0, uV} (HeckeCharacter.comap (f g)
        ((Q.mackeyCharacter K b).comp (ideleClassNorm (K := M) (L := M₁)))) :=
    fun g => hind₁.arithmeticComap (τ g) (f g) (hτ g)
  have hassoc : ∀ g, IsWeaklyAssociatedClass.{0, 0, uV}
      (mackeyReciprocityConstituent.{0} cl K K' M Q.L hres (Q.mackeyCharacter K b) g)
      (πE g).2 := fun g =>
    (weakInductionAssociation.{0, 0, uV} cl hcl hres K' (M' g) Q.L _ _ (hind g)).of_equiv
      (eM g).some.symm
  have hU : ∀ g, (πE g).2.toOperatorClass.IsUnitarizable := by
    intro g
    have hi := hind g
    change (IsoClass.arithmeticComap (τ g) S'.isoClass).toOperatorClass.IsUnitarizable
    generalize IsoClass.arithmeticComap (τ g) S'.isoClass = d at hi ⊢
    obtain ⟨S, rfl⟩ := d.exists_representative
    exact S.isUnitarizable_of_hasUnitaryCentralCharacter
      (Unramified.hasUnitaryCentralCharacter_of_isWeakAutomorphicInductionOf S _
        ((HeckeCharacter.isUnitary_comap_iff _ _).mpr hξ₁) hi)
  obtain ⟨k, x, hk, hrk, hunit, hwbc⟩ :=
    exists_isWeakBaseChangeOf_mackeyConstituents.{0, uV} cl K K' M Q.L hres hcl hprime
      (Q.mackeyCharacter K b) hregM hξ T hT πE hassoc hU
  refine ⟨Finset.univ.val.map (fun i => πE (x i)), hunit, hwbc, ?_, ?_, ?_⟩
  · intro d hd d' hd'
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hd
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hd'
    exact hrk i j
  · simpa using hk
  · intro d hd
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hd
    set g := x i
    -- Mackey constituent of a Galois translate of `b`
    let σ' : K' ≃ₐ[Q.E] K' := ((ρ g).restrictScalars Q.E).symm
    let τ' : Q.L ≃ₐ[Q.E] Q.L := ((projection cl K Q.L g).restrictScalars Q.E).symm
    have hστ : ∀ y : K', ((σ' y : K') : Q.L) = τ' y := by
      intro y
      have h1 := AlgEquiv.restrictNormal_commutes (projection cl K Q.L g) K' (σ' y)
      have h2 : ρ g (σ' y) = y := (ρ g).apply_symm_apply y
      change algebraMap K' Q.L (ρ g (σ' y)) = _ at h1
      rw [h2] at h1
      change ((σ' y : K') : Q.L) = (projection cl K Q.L g).symm (y : Q.L)
      change (y : Q.L) = projection cl K Q.L g ((σ' y : K') : Q.L) at h1
      rw [h1, AlgEquiv.symm_apply_apply]
    have hGc := proposition48MackeyConstituentGaloisConjugate.{uF, uV} Q K' b τ' σ' hστ r'
      S'.isoClass hS'b
    refine ⟨⟨τ' * b, hGc⟩, fun w => ?_⟩
    -- supercuspidality above `Ps.v`
    have hfix : ∀ y : Q.E, (τ g).symm (algebraMap Q.E K' y) = algebraMap Q.E K' y :=
      fun y => (ρ g).symm.commutes (algebraMap Q.E K y)
    have hw₀ : (finitePlaceEquiv (τ g).symm w.1).asIdeal.LiesOver Q.Ps.v.asIdeal := by
      have h := finitePlaceEquiv_liesOver (K := Q.E) (L := K') (K' := Q.E) (L' := K')
        (RingEquiv.refl Q.E) (τ g).symm hfix Q.Ps.v w.1 (hw := w.2)
      rwa [finitePlaceEquiv_refl, Equiv.refl_apply] at h
    have hsc := arithmeticComapSupercuspidalComponent K' K' (τ g) r' S'.isoClass _
      (hS'v ⟨finitePlaceEquiv (τ g).symm w.1, hw₀⟩)
    have hee : finitePlaceEquiv (τ g) (finitePlaceEquiv (τ g).symm w.1) = w.1 := by
      change ((finitePlaceEquiv (τ g).symm).trans (finitePlaceEquiv (τ g))) w.1 = w.1
      rw [← finitePlaceEquiv_trans, (τ g).self_trans_symm, finitePlaceEquiv_refl,
        Equiv.refl_apply]
    rw [hee] at hsc
    exact hsc

end Proposition48Problem

end Langlands.Global.Harris
