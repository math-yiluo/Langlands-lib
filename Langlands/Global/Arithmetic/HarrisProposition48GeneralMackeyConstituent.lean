import Langlands.Global.Arithmetic.HarrisProposition48GeneralMackeyChild
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerMultiplicityPrimeBranchProof
import Langlands.Global.Arithmetic.HarrisProposition48ReductionProof

/-!
# Mackey constituents at a proper intermediate field, from the solutions of smaller problems

Let `Q` be a spaced Proposition 4.8 problem with the one-place hypotheses and condition
(4.12), and suppose that every such problem of smaller induction degree has a solution
with induced complex-place parameters. Then for every intermediate field `K` of `L/E`
with `[K : E] > 1` and every `b ∈ Gal(L/E)` there is a cuspidal realization over `K` with
unitary central character that is a Mackey constituent of `b` and is supercuspidal at the
places of `K` above the auxiliary place and above its complex conjugate: the transport to
`K` of the untwisted solution of the Mackey child of `Q` at `K` and `b`.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open NumberField IsDedekindDomain Langlands.Automorphic Langlands.Automorphic.Unramified
open AdelicFunctoriality LocalFactor.CommonClosure
open CuspidalOperatorRealization (IsoClass)

namespace Proposition48Problem

/-- The Mackey constituent of `b` over a proper intermediate field `K`, from the induction
hypothesis: the Mackey child of `Q` at `K` and `b` is normalized to its own parity, the
corrected child is solved, the solution is untwisted and transported to `K`. -/
theorem exists_supercuspidalMackeyConstituent (Q : Proposition48Problem.{uF})
    (hQ : Q.IsAuxiliaryExactStabilizerValid) (hQs : Q.IsSpaced)
    (ih : ∀ R : Proposition48Problem.{uF}, R.inductionDegree < Q.inductionDegree →
      R.IsAuxiliaryExactStabilizerValid → R.IsSpaced → R.HasParameterSolution.{uF, uV})
    (K : IntermediateField Q.E Q.L) (hK : 1 < Module.finrank Q.E K)
    (b : Q.L ≃ₐ[Q.E] Q.L) :
    letI : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
    ∃ (r : ℕ) (S : CuspidalOperatorRealization K r),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter S ∧
      Q.IsMackeyConstituent.{uF, uV} K b S.isoClass ∧
      (∀ w : FinitePlacesAbove K Q.Ps.v,
        S.isoClass.HasSupercuspidalComponent.{0, uV} w.1) ∧
      ∀ w : FinitePlacesAbove K (conjPlace Q.E Q.Ps.v),
        S.isoClass.HasSupercuspidalComponent.{0, uV} w.1 := by
  let : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  obtain ⟨R, hChild, hR, -, hdeg⟩ :=
    Q.exists_auxiliaryExactStabilizerMackeyChild_of_one_lt K b hK hQ
  have hRs : R.IsSpaced := IsSpaced.of_auxiliaryMackeyChild Q K b hQs hChild
  obtain ⟨ν, χs, hν⟩ :=
    proposition48AuxiliaryParityNormalization R _ hR.isAuxiliaryValidAtParity
  have hcorr := proposition48ExactStabilizerParityInheritance R _ ν χs hR hν
  have hcorrs : (R.withCharacters (R.correctedCharacter ν) χs χs).IsSpaced :=
    hRs.withCorrectedCharacter ν χs χs
  have hdeg' : (R.withCharacters (R.correctedCharacter ν) χs χs).inductionDegree <
      Q.inductionDegree := by
    rwa [inductionDegree_withCharacters]
  obtain ⟨r, c, hc, -⟩ := ih _ hdeg' hcorr hcorrs
  obtain ⟨S, T, -, hsol⟩ := proposition48AuxiliaryParityUntwist.{uF, uV} R _ ν χs
    hR.isAuxiliaryValidAtParity hν r c hc
  obtain ⟨hSind, hScsd, hSsc, -⟩ := hsol
  obtain ⟨-, -, -, -, -, -, hunique, hconjunique, -⟩ := hQ
  obtain ⟨e, e', j, -, he, -, -, hξ, -, hPs⟩ :
      ∃ (e : R.E ≃+* K) (e' : R.E' ≃+* Q.mackeyField K b) (j : R.L →+* Q.L),
        R.p = Q.p ∧
        (∀ x : R.E, (e' (algebraMap R.E R.E' x) : Q.L) = (e x : Q.L)) ∧
        (∀ x : R.E', j (algebraMap R.E' R.L x) = (e' x : Q.L)) ∧
        Set.range (fun x : R.K₀ ↦ ((e (x : R.E) : K) : Q.L)) =
          Set.range (fun x : Q.K₀ ↦ algebraMap Q.E Q.L (x : Q.E)) ∧
        R.ξ = (Q.mackeyCharacter K b).comp
          (ContinuousMonoidHom.toContinuousMonoidHom (ideleClassEquiv e')) ∧
        (finitePlaceEquiv e.symm R.Ps.v).asIdeal.LiesOver Q.Ps.v.asIdeal ∧
        (finitePlaceEquiv e.symm R.Ps.v).asIdeal.LiesOver Q.Ps.v.asIdeal := hChild
  let T₀ : CuspidalOperatorRealization K r := S.arithmeticComap e.symm
  obtain ⟨h3a, -⟩ := proposition48MackeyChildTransport.{uF, uV} Q K b R e e' he hξ r S
  have hT₀sc : T₀.isoClass.HasSupercuspidalComponent.{0, uV}
      (finitePlaceEquiv e.symm R.Ps.v) :=
    arithmeticComapSupercuspidalComponent K R.E e.symm r S.isoClass R.Ps.v hSsc
  have : Subsingleton (FinitePlacesAbove K Q.Ps.v) :=
    finitePlacesAbove_subsingleton (L := Q.L) Q.Ps.v hunique
  have : Subsingleton (FinitePlacesAbove K (conjPlace Q.E Q.Ps.v)) :=
    finitePlacesAbove_subsingleton (L := Q.L) _ hconjunique
  let : Algebra Q.E R.E := (e.symm.toRingHom.comp (algebraMap Q.E K)).toAlgebra
  have hRv : R.Ps.v.asIdeal.LiesOver Q.Ps.v.asIdeal := by
    have h := finitePlaceEquiv_liesOver (K := Q.E) (L := R.E) (K' := Q.E) (L' := K)
      (RingEquiv.refl Q.E) e (fun x => e.apply_symm_apply (algebraMap Q.E K x))
      Q.Ps.v (finitePlaceEquiv e.symm R.Ps.v) (hw := hPs)
    have hee : finitePlaceEquiv e (finitePlaceEquiv e.symm R.Ps.v) = R.Ps.v := by
      change ((finitePlaceEquiv e.symm).trans (finitePlaceEquiv e)) R.Ps.v = R.Ps.v
      rw [← finitePlaceEquiv_trans, e.self_trans_symm, finitePlaceEquiv_refl,
        Equiv.refl_apply]
    rwa [hee, finitePlaceEquiv_refl, Equiv.refl_apply] at h
  have hRc : (conjPlace R.E R.Ps.v).asIdeal.LiesOver (conjPlace Q.E Q.Ps.v).asIdeal :=
    HarrisDatum.conjPlace_liesOver (E := Q.E) (E' := R.E) Q.Ps.v R.Ps.v
  have hwc : (finitePlaceEquiv e.symm (conjPlace R.E R.Ps.v)).asIdeal.LiesOver
      (conjPlace Q.E Q.Ps.v).asIdeal := by
    have h := finitePlaceEquiv_liesOver (K := Q.E) (L := K) (K' := Q.E) (L' := R.E)
      (RingEquiv.refl Q.E) e.symm (fun x => rfl) (conjPlace Q.E Q.Ps.v)
      (conjPlace R.E R.Ps.v) (hw := hRc)
    rwa [finitePlaceEquiv_refl, Equiv.refl_apply] at h
  have hT₀scc : T₀.isoClass.HasSupercuspidalComponent.{0, uV}
      (finitePlaceEquiv e.symm (conjPlace R.E R.Ps.v)) :=
    arithmeticComapSupercuspidalComponent K R.E e.symm r S.isoClass _
      (conjugateSelfDualSupercuspidalConjPlace R.E r S.isoClass R.Ps.v hScsd hSsc)
  refine ⟨r, T₀,
    arithmeticComapUnitaryCentralCharacter K R.E e.symm r S
      (conjugateSelfDualUnitaryCentralCharacter R.E r S hScsd),
    h3a hSind, fun w => ?_, fun w => ?_⟩
  · rw [Subsingleton.elim w ⟨finitePlaceEquiv e.symm R.Ps.v, hPs⟩]
    exact hT₀sc
  · rw [Subsingleton.elim w ⟨finitePlaceEquiv e.symm (conjPlace R.E R.Ps.v), hwc⟩]
    exact hT₀scc

end Proposition48Problem

end Langlands.Global.Harris
