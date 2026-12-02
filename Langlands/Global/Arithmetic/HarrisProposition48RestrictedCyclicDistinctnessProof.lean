import Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicDistinctnessStatement
import Langlands.Global.Arithmetic.HarrisProposition48MackeyCyclicStep
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerDistinctnessReduction
import Langlands.Automorphic.Unramified.ConstituentTowerChain
import Langlands.Automorphic.CuspidalArithmeticSpectralTransportProof

/-!
# Distinct supercuspidal Mackey components from restricted B6, by induction on the degree

Let `Q` be a valid spaced Proposition 4.8 problem such that every valid spaced problem of
smaller induction degree has a solution, and `D` an intermediate field of `L/E`. A Mackey
constituent `T` over `D` that is supercuspidal above the auxiliary place starts a unitary
chain of successive weak base changes along a prime cyclic tower from `D` to `L` whose
constituents, at every level, are Mackey constituents supercuspidal above the auxiliary
place (`exists_supercuspidalMackeyWeakBaseChange` at each step). The chain ends at the Hecke
family of the conjugates of the Mackey character, and restricted B6 separates the components
of two such constituents of different double cosets, as B6 does in
`hasDistinctMackeyComponents_of_tower`. The module proves
`Proposition48RestrictedCyclicDistinctnessStatement`.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open NumberField IsDedekindDomain Langlands.Automorphic Langlands.Automorphic.Unramified
open AdelicFunctoriality
open CuspidalOperatorRealization (IsoClass)

namespace Proposition48Problem

variable (Q : Proposition48Problem.{uF})

/-- Supercuspidal Mackey classes move along a ring isomorphism between equal intermediate
fields that is the identity on elements of `L`. -/
theorem isSupercuspidalMackeyClass_arithmeticComap_of_eq
    {K₁ K₂ : IntermediateField Q.E Q.L} (h : K₁ = K₂) (e : K₁ ≃+* K₂)
    (he : ∀ x : K₁, ((e x : K₂) : Q.L) = x)
    (c : letI := compactSpace_adeleQuotient K₂; PositiveRankCuspidalClass K₂)
    (hc : letI := compactSpace_adeleQuotient K₂;
      Q.IsSupercuspidalMackeyClass.{uF, uV} K₂ c) :
    letI := compactSpace_adeleQuotient K₁
    letI := compactSpace_adeleQuotient K₂
    Q.IsSupercuspidalMackeyClass.{uF, uV} K₁ (c.arithmeticComap e) := by
  subst h
  have : e = RingEquiv.refl K₁ := RingEquiv.ext fun x => Subtype.ext (he x)
  subst this
  let := compactSpace_adeleQuotient K₁
  rw [PositiveRankCuspidalClass.arithmeticComap_refl]
  exact hc

/-- **The chain.** A Mackey constituent `T` over `D` with unitary central character that is
supercuspidal at the places of `D` above `Ps.v` starts a unitary chain of successive weak base
changes along a prime cyclic tower from `D` to `L` all of whose constituents are Mackey
constituents supercuspidal at the places above `Ps.v`. -/
theorem exists_supercuspidalMackeyChain
    (hQ : Q.IsAuxiliaryExactStabilizerValid) (hQs : Q.IsSpaced)
    (ih : ∀ R : Proposition48Problem.{uF}, R.inductionDegree < Q.inductionDegree →
      R.IsAuxiliaryExactStabilizerValid → R.IsSpaced → R.HasParameterSolution.{uF, uV})
    (D : IntermediateField Q.E Q.L) [CompactSpace (AdeleQuotient D)]
    [CompactSpace (AdeleQuotient Q.L)]
    (Tw : PrimeCyclicBaseChangeTower D Q.L) [∀ i, CompactSpace (AdeleQuotient (Tw.level i))]
    (a : Q.L ≃ₐ[Q.E] Q.L) {r : ℕ} (T : CuspidalOperatorRealization D r)
    (hT : ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T)
    (hTa : Q.IsMackeyConstituent.{uF, uV} D a T.isoClass)
    (hTsc : ∀ w : FinitePlacesAbove D Q.Ps.v,
      T.isoClass.HasSupercuspidalComponent.{0, uV} w.1) :
    ∃ Dc : Tw.IsobaricChain, Dc.IsUnitary ∧ Dc.IsSuccessiveWeakBaseChange.{0, 0, uV, uV} ∧
      Dc.StartsAtCuspidal T.isoClass ∧
      ∀ i, ∀ c ∈ Dc i,
        letI := compactSpace_adeleQuotient ((Tw.level i).restrictScalars Q.E)
        Q.IsSupercuspidalMackeyClass.{uF, uV} ((Tw.level i).restrictScalars Q.E) c := by
  classical
  let G : ∀ i : Fin (Tw.length + 1), PositiveRankCuspidalClass (Tw.level i) → Prop :=
    fun i c =>
      letI := compactSpace_adeleQuotient ((Tw.level i).restrictScalars Q.E)
      Q.IsSupercuspidalMackeyClass.{uF, uV} ((Tw.level i).restrictScalars Q.E) c
  have hstep : ∀ (i : Fin Tw.length) (c : PositiveRankCuspidalClass (Tw.level i.castSucc)),
      G i.castSucc c → c.2.toOperatorClass.IsUnitarizable →
      ∃ A : IsobaricData (Tw.level i.succ), A.IsUnitary ∧ (∀ d ∈ A, G i.succ d) ∧
        letI := Tw.stepAlgebra i
        IsobaricData.IsWeakBaseChangeOf.{0, 0, uV, uV} A (IsobaricData.ofCuspidal c) := by
    intro i c hc _
    obtain ⟨⟨b, hb⟩, -⟩ := hc
    have hTw := Tw.primeCyclic_step i
    obtain ⟨DE, hDEu, hDEbc, -, -, hDEG⟩ := Q.exists_supercuspidalMackeyWeakBaseChange hQ hQs ih
      ((Tw.level i.castSucc).restrictScalars Q.E) ((Tw.level i.succ).restrictScalars Q.E)
      (Tw.monotone_level (Fin.castSucc_le_succ i)) hTw.1 hTw.2.2 b c.2 hb
    exact ⟨DE, hDEu, hDEG, hDEbc⟩
  have h0 : (Tw.level 0).restrictScalars Q.E = D := by
    rw [Tw.bottom_eq]
    exact IntermediateField.restrictScalars_bot_eq_self D
  have hbase : ∀ c ∈ (IsobaricData.ofCuspidal
      (PositiveRankCuspidalClass.ofFixedRank T.isoClass)).arithmeticComap
        Tw.bottomEquiv.toRingEquiv, G 0 c := by
    intro c hc
    rw [IsobaricData.arithmeticComap_ofCuspidal] at hc
    simp only [IsobaricData.ofCuspidal, Multiset.mem_singleton] at hc
    subst hc
    exact Q.isSupercuspidalMackeyClass_arithmeticComap_of_eq h0 Tw.bottomEquiv.toRingEquiv
      (fun x => Tw.algebraMap_bottomEquiv x) _ ⟨⟨a, hTa⟩, hTsc⟩
  obtain ⟨Dc, hD0, hU, hDs, hG⟩ := Tw.exists_isobaricChain_of_step_of_forall_mem G hstep _
    (isUnitary_arithmeticComap_ofCuspidal Tw.bottomEquiv.toRingEquiv T hT) hbase
  exact ⟨Dc, hU, hDs, hD0, hG⟩

/-- **The distinctness.** For a valid spaced problem `Q` such that every valid spaced problem
of smaller induction degree has a solution, restricted B6 separates the components above the
auxiliary place of Mackey constituents of different double cosets that are supercuspidal
there. -/
theorem hasDistinctSupercuspidalMackeyComponents_of_restrictedTower
    (hB6 : RestrictedTowerBaseChangeHeckeComponentStatement.{0, 0, uV, uV})
    (D : IntermediateField Q.E Q.L) (hQ : Q.IsAuxiliaryExactStabilizerValid)
    (hQs : Q.IsSpaced)
    (ih : ∀ R : Proposition48Problem.{uF}, R.inductionDegree < Q.inductionDegree →
      R.IsAuxiliaryExactStabilizerValid → R.IsSpaced → R.HasParameterSolution.{uF, uV}) :
    Q.HasDistinctSupercuspidalMackeyComponents.{uF, uV} D := by
  have hQ' := hQ
  obtain ⟨hrec, -, -, hnormal, -, hcompat, hunique, -, hexact, -, -, hinv, hcomp⟩ := hQ'
  let : IsNormalClosure Q.E Q.E' Q.L := hnormal
  let : Normal Q.E Q.L := IsNormalClosure.normal (K := Q.E')
  let : IsGalois Q.E Q.L := ⟨⟩
  have hParent := (Q.Ps.exactWeilStabilizer_iff_global hcompat hunique Q.e hrec
    Q.ξ Q.χs hcomp).mp hexact
  have hξ : Q.ξ.IsUnitary := HeckeConjugateInverse.isUnitary_of_isConjugateInverse Q.ξ hinv
  let : IsGalois D Q.L := IsGalois.tower_top_of_isGalois Q.E D Q.L
  have : Group.IsSolvable (Q.L ≃ₐ[Q.E] Q.L) := isSolvable_of_hasUniquePlaceAbove Q.Ps.v hunique
  have : Group.IsSolvable (Q.L ≃ₐ[D] Q.L) :=
    Group.isSolvable_of_isSolvable_injective (AlgEquiv.restrictScalarsHom_injective Q.E)
  obtain ⟨Tw⟩ := PrimeCyclicBaseChangeTower.nonempty_of_isSolvable D Q.L
  let : CompactSpace (AdeleQuotient D) := compactSpace_adeleQuotient D
  let : CompactSpace (AdeleQuotient Q.L) := compactSpace_adeleQuotient Q.L
  let : ∀ i, CompactSpace (AdeleQuotient (Tw.level i)) := fun i => compactSpace_adeleQuotient _
  have hsub : Subsingleton (FinitePlacesAbove D Q.Ps.v) :=
    finitePlacesAbove_subsingleton Q.Ps.v hunique
  intro a a' hne r T U hT hU hTa hUa' w _ _ _ P P' hP hP'
  have hTsc : ∀ w' : FinitePlacesAbove D Q.Ps.v,
      T.isoClass.HasSupercuspidalComponent.{0, uV} w'.1 := by
    intro w'
    rw [Subsingleton.elim w' w]
    exact (CuspidalOperatorRealization.IsoClass.hasSupercuspidalComponent_iff T w.1).mpr
      ⟨P, hP⟩
  have hUsc : ∀ w' : FinitePlacesAbove D Q.Ps.v,
      U.isoClass.HasSupercuspidalComponent.{0, uV} w'.1 := by
    intro w'
    rw [Subsingleton.elim w' w]
    exact (CuspidalOperatorRealization.IsoClass.hasSupercuspidalComponent_iff U w.1).mpr
      ⟨P', hP'⟩
  obtain ⟨Dc, hDU, hDs, hD0, hG⟩ :=
    Q.exists_supercuspidalMackeyChain hQ hQs ih D Tw a T hT hTa hTsc
  obtain ⟨Dc', hDU', hDs', hD0', hG'⟩ :=
    Q.exists_supercuspidalMackeyChain hQ hQs ih D Tw a' U hU hUa' hUsc
  let : Algebra D (Q.mackeyField D a) :=
    (IntermediateField.inclusion (show D ≤ Q.mackeyField D a from le_sup_left)).toAlgebra
  let : IsScalarTower D (Q.mackeyField D a) Q.L := .of_algebraMap_eq' rfl
  let : Algebra D (Q.mackeyField D a') :=
    (IntermediateField.inclusion (show D ≤ Q.mackeyField D a' from le_sup_left)).toAlgebra
  let : IsScalarTower D (Q.mackeyField D a') Q.L := .of_algebraMap_eq' rfl
  have hind : T.isoClass.IsWeakAutomorphicInductionOf.{0, 0, uV} (Q.mackeyCharacter D a) :=
    hTa
  have hind' : U.isoClass.IsWeakAutomorphicInductionOf.{0, 0, uV} (Q.mackeyCharacter D a') :=
    hUa'
  obtain ⟨ρ, hρ⟩ := exists_isRightCosetFamily (K := D) (L := Q.L) (M := Q.mackeyField D a)
    (r + 1) hind.rank_eq
  obtain ⟨ρ', hρ'⟩ := exists_isRightCosetFamily (K := D) (L := Q.L) (M := Q.mackeyField D a')
    (r + 1) hind'.rank_eq
  have hend := PrimeCyclicBaseChangeTower.IsobaricChain.endsAtHeckeFamily_of_isWeakAutomorphicInductionOf
    (T := Tw) cuspidalArithmeticSpectralTransport T.isoClass (Q.mackeyCharacter D a) hind ρ hρ
    hD0 hDs
  have hend' := PrimeCyclicBaseChangeTower.IsobaricChain.endsAtHeckeFamily_of_isWeakAutomorphicInductionOf
    (T := Tw) cuspidalArithmeticSpectralTransport U.isoClass (Q.mackeyCharacter D a') hind' ρ'
    hρ' hD0' hDs'
  obtain ⟨u, hu⟩ := exists_place_above (L := Q.L) w.1
  let : w.1.asIdeal.LiesOver Q.Ps.v.asIdeal := w.2
  let : u.asIdeal.LiesOver Q.Ps.v.asIdeal :=
    Ideal.LiesOver.trans u.asIdeal w.1.asIdeal Q.Ps.v.asIdeal
  have huniq : ∀ w' : FinitePlacesAbove Q.L w.1, w' = ⟨u, hu⟩ := by
    intro w'
    let := w'.2
    exact Subtype.ext (hunique _ _
      (Ideal.LiesOver.trans w'.1.asIdeal w.1.asIdeal Q.Ps.v.asIdeal) inferInstance)
  have hsc : ∀ Dc : Tw.IsobaricChain, (∀ i, ∀ c ∈ Dc i,
      letI := compactSpace_adeleQuotient ((Tw.level i).restrictScalars Q.E)
      Q.IsSupercuspidalMackeyClass.{uF, uV} ((Tw.level i).restrictScalars Q.E) c) →
      Dc.IsSupercuspidalAbove.{0, 0, uV} w.1 := by
    intro Dc hG i c hc u' hu'
    exact (hG i c hc).2 ⟨u', Ideal.LiesOver.trans u'.asIdeal w.1.asIdeal Q.Ps.v.asIdeal⟩
  exact hB6 D Q.L Tw Dc Dc' hDU hDU' hDs hDs' r T U hT hU hD0 hD0' _ _
    (fun i => Q.isUnitary_conjugateNormFamily hξ D a ρ i)
    (fun i => Q.isUnitary_conjugateNormFamily hξ D a' ρ' i) hend hend' w.1 ⟨u, hu⟩ huniq
    (hsc Dc hG) (hsc Dc' hG')
    (Q.not_sameFiniteComponentsAt hunique (fun τ => (hParent τ).mp) D a a' hne ρ ρ' u) P P'
    hP hP'

end Proposition48Problem

/-- Restricted B6 and solutions of the valid spaced problems of smaller induction degree give
distinct supercuspidal Mackey components above the auxiliary place. -/
theorem proposition48RestrictedCyclicDistinctness :
    Proposition48RestrictedCyclicDistinctnessStatement.{uF, uV} := by
  intro hB6 Q D hQ hQs ih
  exact Q.hasDistinctSupercuspidalMackeyComponents_of_restrictedTower hB6 D hQ hQs ih

end Langlands.Global.Harris
