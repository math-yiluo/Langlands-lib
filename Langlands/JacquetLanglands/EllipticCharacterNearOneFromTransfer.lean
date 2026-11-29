import Langlands.ClassFieldTheory.Local.BrauerInvariantRepresentative
import Langlands.JacquetLanglands.CharacterNearOneFromPair
import Langlands.JacquetLanglands.CorrespondenceInputs.SquareIntegrableTransfer
import Langlands.JacquetLanglands.EllipticCharacterNearOneStatement
import Langlands.Representation.Twist.SubquotientProof
import Langlands.Shimura.Unitary.DivisionFromBrauerOrder

/-! # Elliptic character constancy from square-integrable transfer -/

noncomputable section

namespace Langlands.JacquetLanglands

open _root_.Topology MeasureTheory HarmonicAnalysis
open Langlands.Brauer CentralSimple ClassFieldTheory.Local

universe u uV

private theorem exists_localDivisionDegree
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} (hn : 0 < n) :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra F D),
      FiniteDimensional F D ∧ Algebra.IsCentral F D ∧ Module.finrank F D = n ^ 2 := by
  let x := denominatorEquiv n hn 1
  let B := csaOfInvariant F hn x
  have hdim : Module.finrank F B = n * n := finrank_csaOfInvariant F hn x
  have hdegree : reducedDegree F B = n :=
    Nat.mul_self_inj.mp ((finrank_eq_reducedDegree_mul_self F B).symm.trans hdim)
  have horder : addOrderOf (classOf B) = reducedDegree F B := by
    rw [hdegree, ← (localBrauerInvariant F).addOrderOf_eq, localBrauerInvariant_csaOfInvariant]
    exact (addOrderOf_injective (denominatorSubgroup n).subtype Subtype.val_injective x).trans
      (((denominatorEquiv n hn).addOrderOf_eq 1).trans (ZMod.addOrderOf_one n))
  let := divisionRingOfOrderEqReducedDegree B horder
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance,
    by simpa only [sq] using hdim⟩

private theorem hasCharacterValue_of_eqOn
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {π ρ : Representation ℂ G V} (hπ : IsAdmissible π) (hρ : IsAdmissible ρ)
    {U : Set G} (hU : IsOpen U) {g : G} (hg : g ∈ U) (heq : Set.EqOn π ρ U)
    {c : ℂ} (hval : HasCharacterValue π hπ g c) :
    HasCharacterValue ρ hρ g c := by
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  intro μ _
  obtain ⟨S, hS, hgS, hvalS⟩ := hval μ
  refine ⟨S ∩ U, hS.inter hU, ⟨hgS, hg⟩, fun f hf => ?_⟩
  rw [← hvalS f (hf.trans Set.inter_subset_left)]
  rw [Character.distribution_apply, Character.distribution_apply]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  simp only [Character.finiteRankIntegratedAction_coe]
  ext v
  rw [Hecke.integratedAction_apply, Hecke.integratedAction_apply]
  congr 1
  ext x
  by_cases hx : f x = 0
  · simp [Hecke.actionIntegrand_apply, hx]
  · simp only [Hecke.actionIntegrand_apply, heq (hf hx).2]

/-- Existence of square-integrable Jacquet–Langlands transfer implies elliptic character
constancy near the identity for essentially square-integrable representations. -/
def EllipticCharacterNearOneFromTransferStatement : Prop :=
  SquareIntegrableTransferExistenceStatement.{u, uV, 0} → EllipticCharacterNearOneStatement.{u, uV}

/-- Use the local division algebra of invariant `1/n` and a square-integrable twist. -/
theorem ellipticCharacterNearOneFromTransfer :
    EllipticCharacterNearOneFromTransferStatement.{u, uV} := by
  intro hTransfer F _ _ _ _ _ n
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  intro V _ _ π hπ hirr hess
  by_cases hn : n = 0
  · subst n
    refine ⟨1, one_ne_zero, Set.univ, Filter.univ_mem, fun g _ hg => ?_⟩
    exact (hg.2.not_isUnit (by rw [Matrix.charpoly_isEmpty]; exact isUnit_one)).elim
  have hn' := Nat.pos_of_ne_zero hn
  obtain ⟨D, hD, hFD, hfin, hcent, hdim⟩ := exists_localDivisionDegree F hn'
  let : TopologicalSpace D := moduleTopology F D
  have : IsModuleTopology F D := ⟨rfl⟩
  obtain ⟨s, hs⟩ := hess
  let π₀ := realPowerTwist (determinantNorm F n) (-s) π
  have hπ₀ : IsAdmissible π₀ := hs.isAdmissible
  have hirr₀ : π₀.IsIrreducible := (isIrreducible_twist_iff _ _).mpr hirr
  let A := SmoothRep.of π₀ hπ₀.1
  obtain ⟨B, hAB⟩ := hTransfer F D n hdim A hirr₀ hs
  obtain ⟨c, hc, U, hU, hchar⟩ := characterNearOneFromPair F D π₀ hπ₀ B.representation hn' hAB
  let K := ((determinantNorm F n).ker : Set (GeneralLinear n F))
  have hK : IsOpen K := isOpen_determinantNorm_ker F n
  have hK₁ : (1 : GeneralLinear n F) ∈ K := (determinantNorm F n).ker.one_mem
  refine ⟨c, hc, U ∩ K, Filter.inter_mem hU (hK.mem_nhds hK₁), fun g hg hreg => ?_⟩
  refine hasCharacterValue_of_eqOn hπ₀ hπ hK hg.2 ?_ (hchar g hg.1 hreg)
  intro x hx
  ext v
  change realPowerTwist (determinantNorm F n) (-s) π x v = π x v
  rw [realPowerTwist_apply, MonoidHom.mem_ker.mp hx]
  simp

end Langlands.JacquetLanglands
