import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerMackeyChild
import Langlands.Global.Arithmetic.HarrisProposition48IdentityMackey
import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferExactStabilizerStatement
import Langlands.Automorphic.WeakAutomorphicInductionArithmeticTransport
import Langlands.Automorphic.InducedReciprocityMackeyConjugate
import Langlands.Automorphic.Unramified.RelativeWeilDirectSumAssociation
import Langlands.Automorphic.Unramified.RelativeWeilBaseChangeAssociation
import Langlands.Automorphic.Unramified.WeakAutomorphicInductionUnitaryCentralCharacter
import Langlands.Automorphic.WeakInductionAssociationProof
import Langlands.Automorphic.CuspidalUnitaryForm
import Langlands.ClassFieldTheory.Global.RelativeWeilLocalTower
import Langlands.Global.HeckeConjugateInverseUnitary

/-!
# Monomial cyclic transfer when the cyclic field is inside the inducing field
-/

noncomputable section

set_option autoImplicit false

universe uK uW uP

namespace Langlands.Global

open Langlands.Automorphic LocalFactor.CommonClosure

section WeakInduction

/-- Proposition 4.8 for one-place exact-stabilizer spaced problems gives a cuspidal class over
an intermediate field `E` of prime degree of `D / F` that is a weak automorphic induction of
`ξ` from `D` to `E`: the identity Mackey child of the problem `(F, D, Lg, ξ)` at the image
of `E` in `Lg` is solved, and the solution is transported back along the identification of
that child with `(E, D, ξ)`. -/
theorem exists_weakInduction_of_algHom
    (hProp : Harris.Proposition48AuxiliaryExactStabilizerSpacedStatement.{uK, uP})
    (F E D Lg : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Field D] [NumberField D] [Field Lg] [NumberField Lg]
    [NumberField.IsCMField F] [NumberField.IsCMField D]
    [Algebra F E] [Algebra F D] [Algebra F Lg] [Algebra D Lg] [IsScalarTower F D Lg]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (hprime : (Module.finrank F E).Prime) (ψ : E →ₐ[F] D) (ξ : HeckeCharacter D)
    {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p) (K' : Extension K)
    (e : ReciprocityFamily K) (χ χs : FieldCharacter K K')
    (K₀ : IntermediateField ℚ F) (P Ps : Harris.PlaceDatum K K' F D Lg)
    (he : NormalizedReciprocity K e)
    (hD : Harris.IsProposition48ExactStabilizerSpacedDatum e χ χs K₀ P Ps ξ) :
    ∃ (r : ℕ) (c₀ : CuspidalOperatorRealization.IsoClass E r),
      letI : Algebra E D := ψ.toAlgebra
      c₀.IsWeakAutomorphicInductionOf.{0, 0, uP} ξ := by
  obtain ⟨⟨h₁, h₂, h₃, -, -, -, -, h₈, h₉, h₁₀, h₁₁, -, -, h₁₄, h₁₅, h₁₆, h₁₇, -, h₁₉⟩,
    hEven, hSpaced⟩ := hD
  let Q : Harris.Proposition48Problem.{uK} :=
    { p := p
      F := K
      F' := K'
      E := F
      E' := D
      L := Lg
      e := e
      χ := χ
      χs := χs
      K₀ := K₀
      P := P
      Ps := Ps
      ξ := ξ }
  have hQ : Q.IsAuxiliaryExactStabilizerValidAtParity (Module.finrank F D - 1) :=
    ⟨he, h₁, h₂, h₃, h₈, h₉, h₁₀, h₁₁, h₁₄, h₁₅, h₁₆, h₁₇, h₁₉⟩
  have hS : Q.IsSpaced := ⟨hEven, hSpaced⟩
  let φ : E →ₐ[F] Lg := (IsScalarTower.toAlgHom F D Lg).comp ψ
  let Dst : IntermediateField Q.E Q.L := φ.fieldRange
  let φe : E ≃ₐ[F] Dst := AlgEquiv.ofInjectiveField φ
  have hPrime : (Module.finrank Q.E Dst).Prime := by
    change (Module.finrank F Dst).Prime
    rw [← φe.toLinearEquiv.finrank_eq]
    exact hprime
  have hDle : Dst ≤ Q.conjugateField 1 := by
    rintro _ ⟨x, rfl⟩
    exact ⟨ψ x, rfl⟩
  obtain ⟨R, hChild, r, S, hSol⟩ :=
    Q.exists_auxiliaryMackeyChild_weakInduction hProp Dst 1 hPrime hQ hS
  obtain ⟨eR, e', -, -, hcompat, -, -, hξ, -, -⟩ :
      ∃ (eR : R.E ≃+* Dst) (e' : R.E' ≃+* Q.mackeyField Dst 1) (j : R.L →+* Q.L),
        R.p = Q.p ∧
        (∀ x : R.E, (e' (algebraMap R.E R.E' x) : Q.L) = (eR x : Q.L)) ∧
        (∀ x : R.E', j (algebraMap R.E' R.L x) = (e' x : Q.L)) ∧
        Set.range (fun x : R.K₀ ↦ ((eR (x : R.E) : Dst) : Q.L)) =
          Set.range (fun x : Q.K₀ ↦ algebraMap Q.E Q.L (x : Q.E)) ∧
        R.ξ = (Q.mackeyCharacter Dst 1).comp
          (ContinuousMonoidHom.toContinuousMonoidHom (AdelicFunctoriality.ideleClassEquiv e')) ∧
        (AdelicFunctoriality.finitePlaceEquiv eR.symm R.Ps.v).asIdeal.LiesOver Q.Ps.v.asIdeal ∧
        (AdelicFunctoriality.finitePlaceEquiv eR.symm R.Ps.v).asIdeal.LiesOver
          Q.Ps.v.asIdeal := hChild
  let ι₀ := Q.identityMackeyEquiv Dst hDle
  let δ : D ≃+* R.E' := ι₀.toRingEquiv.trans e'.symm
  let ε : E ≃+* R.E := φe.toRingEquiv.trans eR.symm
  let : Algebra E D := ψ.toAlgebra
  have hcomm : ∀ x : E, δ (algebraMap E D x) = algebraMap R.E R.E' (ε x) := by
    intro x
    apply e'.injective
    apply Subtype.ext
    rw [show e' (δ (algebraMap E D x)) = ι₀ (ψ x) from e'.apply_symm_apply _]
    rw [hcompat (ε x)]
    change (φ x : Lg) = ((eR (eR.symm (φe x)) : Dst) : Lg)
    rw [eR.apply_symm_apply]
    rfl
  have hT := hSol.arithmeticComap ε δ hcomm
  refine ⟨r, CuspidalOperatorRealization.IsoClass.arithmeticComap ε S.isoClass, ?_⟩
  convert hT using 1
  have hR : R.ξ = HeckeCharacter.comap e' (Q.mackeyCharacter Dst 1) := hξ
  rw [hR, HeckeCharacter.comap_trans, HeckeCharacter.comap_symm_comap]
  exact (Q.identityMackeyEquiv_comap Dst hDle).symm

end WeakInduction

end Langlands.Global

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

open Langlands.Global

attribute [local instance] relativeGaloisTopology

section Contained

open Langlands.Automorphic CuspidalOperatorRealization LocalFactor.CommonClosure

variable (c : FundamentalClass.ClassFamily.{0}) (F E D L : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Field D] [NumberField D]
  [Field L] [NumberField L] [Algebra F E] [Algebra F D] [Algebra F L]
  [Algebra E L] [Algebra D L] [IsScalarTower F E L] [IsScalarTower F D L]

omit [NumberField F] [NumberField E] [NumberField D] [NumberField L] in
/-- If the image of `E` in `L` lies in that of `D`, it is the image of an `F`-algebra
homomorphism `E → D`. -/
theorem exists_algHom_of_forall_mem_range
    (hED : ∀ e : E, ∃ d : D, algebraMap D L d = algebraMap E L e) :
    ∃ ψ : E →ₐ[F] D, ∀ x, algebraMap D L (ψ x) = algebraMap E L x := by
  let jD := IsScalarTower.toAlgHom F D L
  let jE := IsScalarTower.toAlgHom F E L
  have hle : jE.fieldRange ≤ jD.fieldRange := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨d, hd⟩ := hED x
    exact ⟨d, hd⟩
  let ψ : E →ₐ[F] D := (AlgEquiv.ofInjectiveField jD).symm.toAlgHom.comp
    ((IntermediateField.inclusion hle).comp (AlgEquiv.ofInjectiveField jE).toAlgHom)
  refine ⟨ψ, fun x => ?_⟩
  exact congrArg Subtype.val (AlgEquiv.apply_symm_apply (AlgEquiv.ofInjectiveField jD)
    (IntermediateField.inclusion hle (AlgEquiv.ofInjectiveField jE x)))

variable [IsGalois F E] [IsGalois F L] (h : FundamentalClass.Restriction c)

/-- The monomial cyclic transfer when the image of `E` in `L` is contained in that of `D`.
The restriction to `W_{L/E}` of the induced reciprocity representation `I` of `W_{L/F}` is
the direct sum of its Mackey constituents. The constituent at `g` is induced from the field
`σ⁻¹(D)` of `L / E`, where `σ` is the image of `g`. It is weakly associated with the
arithmetic pullback, along the restriction of `σ` to `E`, of the cuspidal class over `E` that
Proposition 4.8 gives as a weak automorphic induction of `ξ` from `D` to `E`. The cuspidal
class `π` over `F` is weakly associated with `I`, and the isobaric sum of the arithmetic
pullbacks is weakly associated with the restriction of `I` to `W_{L/E}`. The residue-degree
comparison of Euler polynomials then makes the sum a weak base change of `π`. -/
theorem monomialCyclicTransfer_of_forall_mem_range
    (hProp : Harris.Proposition48AuxiliaryExactStabilizerSpacedStatement.{uK, uP})
    (hc : IsArithmeticClassFamily c)
    (Lg : Type) [Field Lg] [NumberField Lg]
    [NumberField.IsCMField F] [NumberField.IsCMField D]
    [Algebra F Lg] [Algebra D Lg] [IsScalarTower F D Lg]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (hprime : (Module.finrank F E).Prime)
    (ξ : HeckeCharacter D) {r : ℕ} (π : CuspidalOperatorRealization.IsoClass F r)
    (hreg : Harris.IsRelativelyRegular F ξ) (hconj : Harris.IsConjugateInverse ξ)
    (hπ : π.IsWeakAutomorphicInductionOf.{0, 0, uP} ξ)
    {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p) (K' : Extension K)
    (e : ReciprocityFamily K) (χ χs : FieldCharacter K K')
    (K₀ : IntermediateField ℚ F) (P Ps : Harris.PlaceDatum K K' F D Lg)
    (he : NormalizedReciprocity K e)
    (hD : Harris.IsProposition48ExactStabilizerSpacedDatum e χ χs K₀ P Ps ξ)
    (hED : ∀ e : E, ∃ d : D, algebraMap D L d = algebraMap E L e) :
    letI : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
    ∃ (k : ℕ) (πE : Fin k → PositiveRankCuspidalClass E)
      (A : Fin k → FiniteRepresentation.{0, 0, uW} ℂ (RelativeWeilGroup c E L)),
      (∀ i, (A i).IsIrreducible ∧ (A i).IsUnitary ∧
        IsWeaklyAssociatedClass.{0, uW, uP} (A i) (πE i).2) ∧
      Nonempty (FiniteRepresentation.Equiv
        (FiniteRepresentation.restrict (restrictionInclusion c F L E h).toMonoidHom
          (inducedReciprocityRepresentation.{0, uW} c F D L h ξ))
        (FiniteRepresentation.directSum A)) ∧
      IsobaricData.IsUnitary (Finset.univ.val.map πE : IsobaricData E) ∧
      IsobaricData.IsWeakBaseChangeOf.{0, 0, uP, uP} (Finset.univ.val.map πE)
        (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank π)) := by
  classical
  let _ : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  let _ : IsGalois D L := IsGalois.tower_top_of_isGalois F D L
  have hξ : ξ.IsUnitary := HeckeConjugateInverse.isUnitary_of_isConjugateInverse ξ hconj
  let ι := (restrictionInclusion c F L E h).toMonoidHom
  let H := (restrictionInclusion c F L D h).toMonoidHom.range
  let I := inducedReciprocityRepresentation.{0, uW} c F D L h ξ
  obtain ⟨k, x, hx, hA, ⟨eA⟩⟩ :=
    exists_mackey_reciprocity_decomposition.{uW} c F E D L h ξ hreg hξ
  set A := fun i => mackeyReciprocityConstituent.{uW} c F E D L h ξ (x i) with hAdef
  -- the cuspidal class over `E` weakly induced from `ξ` on `D`
  obtain ⟨ψ, hψ⟩ := exists_algHom_of_forall_mem_range F E D L hED
  obtain ⟨r₀, c₀, hc₀⟩ := Langlands.Global.exists_weakInduction_of_algHom.{uK, uP} hProp
    F E D Lg hprime ψ ξ K K' e χ χs K₀ P Ps he hD
  -- the Mackey constituents as induced reciprocity representations
  have hcoset : ∀ i, ∃ (M : IntermediateField E L) (f : M ≃+* D),
      (∀ a : M, projection c F L (x i) (a : L) = algebraMap D L (f a)) ∧
      Nonempty (FiniteRepresentation.Equiv (A i)
        (inducedReciprocityRepresentation.{0, uW} c E M L h (HeckeCharacter.comap f ξ))) :=
    fun i => exists_mackeyReciprocityConstituent_equiv.{uW} c F E D L h hED ξ (x i)
  choose M f hf eM using hcoset
  let τ : Fin k → E ≃+* E := fun i => ((projection c F L (x i)).restrictNormal E).toRingEquiv
  let _ : Algebra E D := ψ.toAlgebra
  have hτ : ∀ i (y : E), f i (algebraMap E (M i) y) = algebraMap E D (τ i y) := by
    intro i y
    apply (algebraMap D L).injective
    rw [← hf i]
    change projection c F L (x i) (algebraMap E L y) = algebraMap D L (ψ (τ i y))
    rw [hψ]
    exact (AlgEquiv.restrictNormal_commutes (projection c F L (x i)) E y).symm
  let πE : Fin k → PositiveRankCuspidalClass E := fun i =>
    PositiveRankCuspidalClass.ofFixedRank (IsoClass.arithmeticComap (τ i) c₀)
  have hind : ∀ i, (IsoClass.arithmeticComap (τ i) c₀).IsWeakAutomorphicInductionOf.{0, 0, uP}
      (HeckeCharacter.comap (f i) ξ) :=
    fun i => hc₀.arithmeticComap (τ i) (f i) (hτ i)
  have hassoc : ∀ i, IsWeaklyAssociatedClass.{0, uW, uP} (A i) (πE i).2 := fun i =>
    (weakInductionAssociation.{0, uW, uP} c hc h E (M i) L _ _ (hind i)).of_equiv
      (eM i).some.symm
  have hU : ∀ i, (πE i).2.toOperatorClass.IsUnitarizable := by
    intro i
    have hi := hind i
    change (IsoClass.arithmeticComap (τ i) c₀).toOperatorClass.IsUnitarizable
    generalize IsoClass.arithmeticComap (τ i) c₀ = d at hi ⊢
    obtain ⟨S, rfl⟩ := d.exists_representative
    exact S.isUnitarizable_of_hasUnitaryCentralCharacter
      (Unramified.hasUnitaryCentralCharacter_of_isWeakAutomorphicInductionOf S _
        ((HeckeCharacter.isUnitary_comap_iff _ _).mpr hξ) hi)
  -- at least one double coset
  have hk : NeZero k := by
    obtain ⟨i, -⟩ := hx.2 (DoubleCoset.mk H ι.range 1)
    exact NeZero.of_pos i.pos
  have hsum := isWeaklyAssociatedIsobaric_directSum πE A hassoc
  have hIπ : IsWeaklyAssociatedClass.{0, uW, uP} I π :=
    weakInductionAssociation.{0, uW, uP} c hc h F D L π ξ hπ
  have hIiso : IsWeaklyAssociatedIsobaric.{0, uW, uP} I
      (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank π)) :=
    (isWeaklyAssociatedIsobaric_ofCuspidal_iff I π).mpr hIπ
  refine ⟨k, πE, A, fun i => ⟨(hA i).1, (hA i).2, hassoc i⟩, ⟨eA⟩, ?_, ?_⟩
  · intro d hd
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hd
    exact hU i
  · exact IsWeaklyAssociatedIsobaric.isWeakBaseChangeOf_of_restrict localRelativeWeilMapTower h
      hIiso (hsum.of_equiv eA.symm)

end Contained

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
