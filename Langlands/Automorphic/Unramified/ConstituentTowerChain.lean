import Langlands.Automorphic.Unramified.WeakInductionTowerChain
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeSum

/-!
# Chains of weak base changes through a prescribed class of constituents

Let `T` be a prime cyclic tower from `F` to `K`, and fix at every level a class of cuspidal
constituents. Suppose that at every step every unitary constituent of the class at the lower
level has a unitary weak base change all of whose constituents belong to the class at the
upper level. Then every unitary datum at the bottom level whose constituents belong to the
class starts a unitary chain of successive weak base changes whose constituents belong to
the class at every level. The module also proves that a chain of successive weak base changes
that starts at a weak automorphic induction of a Hecke character `χ` of an intermediate field
ends at the Hecke family of the conjugates of `χ`, whatever the chain.
-/

noncomputable section

universe u uF uE uV uW

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped NumberField

namespace Langlands.Automorphic

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Unramified

namespace IsobaricData

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]

/-- If every unitarizable cuspidal class of `F` in the class `G` has a unitary weak base
change to `E` all of whose constituents are in the class `G'`, then every unitary datum over
`F` with all constituents in `G` has a unitary weak base change to `E` with all constituents
in `G'`: the sum of the weak base changes of its constituents. -/
theorem exists_unitary_weakBaseChange_of_forall_mem
    (G : PositiveRankCuspidalClass F → Prop) (G' : PositiveRankCuspidalClass E → Prop)
    (lift : ∀ c, G c → c.2.toOperatorClass.IsUnitarizable →
      ∃ A : IsobaricData E, A.IsUnitary ∧ (∀ d ∈ A, G' d) ∧
        IsWeakBaseChangeOf.{uF, uE, uV, uW} A (ofCuspidal c))
    (D : IsobaricData F) (hD : D.IsUnitary) (hG : ∀ c ∈ D, G c) :
    ∃ A : IsobaricData E, A.IsUnitary ∧ (∀ d ∈ A, G' d) ∧
      IsWeakBaseChangeOf.{uF, uE, uV, uW} A D := by
  induction D using Multiset.induction_on with
  | empty => exact ⟨0, isUnitary_zero, by simp, isWeakBaseChangeOf_zero⟩
  | cons c D ih =>
      change IsUnitary (c ::ₘ D) at hD
      rw [← Multiset.singleton_add c D] at hD hG ⊢
      have hu : (ofCuspidal c).IsUnitary ∧ IsUnitary D := isUnitary_add.mp hD
      obtain ⟨A, hA, hAG, hbcA⟩ := lift c
        (hG c (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self c))))
        (isUnitary_ofCuspidal.mp hu.1)
      obtain ⟨B, hB, hBG, hbcB⟩ := ih hu.2 fun c' hc' => hG c' (Multiset.mem_add.mpr (Or.inr hc'))
      exact ⟨A + B, isUnitary_add.mpr ⟨hA, hB⟩,
        fun d hd => (Multiset.mem_add.mp hd).elim (hAG d) (hBG d), hbcA.add hbcB⟩

end IsobaricData

namespace Unramified.PrimeCyclicBaseChangeTower

variable {F K : Type u} [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]
  (T : PrimeCyclicBaseChangeTower F K) [∀ i, CompactSpace (AdeleQuotient (T.level i))]

/-- **Chains through a class of constituents.** Let `G i` be a class of cuspidal classes at
level `i`. If at every step every unitarizable class in `G` at the lower level has a unitary
weak base change to the upper level with all constituents in `G`, then every unitary datum
at the bottom level with all constituents in `G 0` starts a unitary chain of successive weak
base changes all of whose constituents are in `G`. -/
theorem exists_isobaricChain_of_step_of_forall_mem
    (G : ∀ i : Fin (T.length + 1), PositiveRankCuspidalClass (T.level i) → Prop)
    (hstep : ∀ (i : Fin T.length) (c : PositiveRankCuspidalClass (T.level i.castSucc)),
      G i.castSucc c → c.2.toOperatorClass.IsUnitarizable →
      ∃ A : IsobaricData (T.level i.succ), A.IsUnitary ∧ (∀ d ∈ A, G i.succ d) ∧
        letI := T.stepAlgebra i
        IsobaricData.IsWeakBaseChangeOf.{u, u, uV, uV} A (IsobaricData.ofCuspidal c))
    (D0 : IsobaricData (T.level 0)) (h0 : D0.IsUnitary) (hG0 : ∀ c ∈ D0, G 0 c) :
    ∃ D : T.IsobaricChain, D 0 = D0 ∧ D.IsUnitary ∧
      D.IsSuccessiveWeakBaseChange.{u, u, uV, uV} ∧ ∀ i, ∀ c ∈ D i, G i c := by
  classical
  have hBC : ∀ (i : Fin T.length) (DF : IsobaricData (T.level i.castSucc)),
      ∃ DE : IsobaricData (T.level i.succ), DF.IsUnitary → (∀ c ∈ DF, G i.castSucc c) →
        DE.IsUnitary ∧ (∀ d ∈ DE, G i.succ d) ∧
        letI := T.stepAlgebra i
        IsobaricData.IsWeakBaseChangeOf.{u, u, uV, uV} DE DF := by
    intro i DF
    let := T.stepAlgebra i
    by_cases h : DF.IsUnitary ∧ ∀ c ∈ DF, G i.castSucc c
    · obtain ⟨DE, h1, h2, h3⟩ := IsobaricData.exists_unitary_weakBaseChange_of_forall_mem
        (G i.castSucc) (G i.succ) (hstep i) DF h.1 h.2
      exact ⟨DE, fun _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose step hstep' using hBC
  let D : T.IsobaricChain :=
    Fin.induction (motive := fun i => IsobaricData (T.level i)) D0 step
  have hD0 : D 0 = D0 := Fin.induction_zero _ _
  have hDs : ∀ i : Fin T.length, D i.succ = step i (D i.castSucc) :=
    fun i => Fin.induction_succ _ _ i
  have hU : ∀ i, (D i).IsUnitary ∧ ∀ c ∈ D i, G i c := by
    intro i
    induction i using Fin.induction with
    | zero => rw [hD0]; exact ⟨h0, hG0⟩
    | succ i ih =>
      rw [hDs]
      exact ⟨(hstep' i _ ih.1 ih.2).1, (hstep' i _ ih.1 ih.2).2.1⟩
  refine ⟨D, hD0, fun i => (hU i).1, fun i => ?_, fun i => (hU i).2⟩
  have := (hstep' i _ (hU i.castSucc).1 (hU i.castSucc).2).2.2
  rw [← hDs] at this
  exact this

/-- **The end of a chain from a weak induction.** Under the cuspidal transport statement,
every chain of successive weak base changes along `T` that starts at a cuspidal class `S`
over `F` which is a weak automorphic induction of a Hecke character `χ` of `M` ends at the
Hecke family of the conjugates `χ ∘ N_{K/M} ∘ ρ i`, for representatives `ρ i` of the right
cosets of `Gal(K/M)` in `Gal(K/F)`. -/
theorem IsobaricChain.endsAtHeckeFamily_of_isWeakAutomorphicInductionOf
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient K)] [IsGalois F K]
    {M : Type u} [Field M] [NumberField M] [Algebra F M] [Algebra M K] [IsScalarTower F M K]
    (hP : CuspidalArithmeticSpectralTransportStatement.{u, u, uV})
    {r : ℕ} (S : CuspidalOperatorRealization.IsoClass F r) (χ : HeckeCharacter M)
    (hind : S.IsWeakAutomorphicInductionOf.{u, u, uV} χ)
    (ρ : Fin (r + 1) → K ≃ₐ[F] K) (hρ : IsRightCosetFamily M ρ)
    {D : T.IsobaricChain} (hD0 : D.StartsAtCuspidal S)
    (hD : D.IsSuccessiveWeakBaseChange.{u, u, uV, uV}) :
    D.EndsAtHeckeFamily.{u, u, uV} (WeakInduction.conjugateNormFamily χ ρ) := by
  obtain ⟨sc, hsc, hwi⟩ := hind
  have h0 : TowerSpectralInvariant.{u, uV} (L := K) (T.level 0) (r + 1) (D 0)
      (underPowerProfile (L := K) sc) := by
    rw [hD0]
    exact (towerSpectralInvariant_ofCuspidal (L := K) hsc).arithmeticComap hP
      T.bottomEquiv.toRingEquiv T.algebraMap_bottomEquiv
  obtain ⟨hN, s, hs, hev⟩ :=
    ((IsobaricChain.towerSpectralInvariant T hD h0 (Fin.last _)).arithmeticComap hP
      (A := K) T.topEquiv.symm.toRingEquiv T.algebraMap_topEquiv_symm).eventually_coe_eigenvalues
  refine IsobaricData.hasHeckeFamily_of_eventually _ hN s hs ?_
  filter_upwards [hev, WeakInduction.eventually_power_eq_conjugateNormFamily sc χ hwi ρ hρ]
    with w hw hbc
  obtain ⟨hu, hunr, heq⟩ := hbc
  refine ⟨hunr, fun hw' π hπ => (hw hw').trans ?_⟩
  rw [underPowerProfile_of_notMem sc w hu, heq π hπ]

end Unramified.PrimeCyclicBaseChangeTower

end Langlands.Automorphic
