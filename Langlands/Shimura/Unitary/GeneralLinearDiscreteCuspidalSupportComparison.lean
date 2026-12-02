import Langlands.Shimura.Unitary.GeneralLinearDiscreteStrongMultiplicityOneStatement
import Langlands.Automorphic.GeneralLinearCanonicalSummandRealizationStatement
import Langlands.Automorphic.GeneralLinearLocalChart
import Langlands.TraceFormula.L2Factorization.FiniteClauses
import Langlands.Global.Factors.CuspidalSupportEveryPlaceStatement
import Langlands.Global.Factors.CuspidalInducingDataRigidityProof

/-! # Cuspidal supports of discrete `GL_n` summands with matching finite constituents -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj BigOperators MonoidAlgebra
open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Global.CompletionPadic (padicField)
open Langlands.TraceFormula.L2Factorization (finite_factor_isotypic)

namespace Langlands.Shimura.HarrisClozel

theorem IsClosedIrreducible.isIrreducibleSubrepresentation {G H : Type} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : Representation ℂ G H} {T : Subrepresentation π} (hT : IsClosedIrreducible T) :
    Analysis.IsIrreducibleSubrepresentation π T.toSubmodule :=
  ⟨hT.2.1, hT.1, fun g _ hx => T.apply_mem_toSubmodule g hx,
    fun U hle hclosed hinv => hT.2.2 ⟨U, fun g _ hx => hinv g _ hx⟩ hle hclosed⟩

private theorem carrier_nontrivial {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (hρ : ρ.IsIrreducible) : Nontrivial V := by
  have : IsSimpleModule ℂ[G] ρ.asModule := (ρ.irreducible_iff_isSimpleModule_asModule).mp hρ
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[G] _
  exact ρ.asModuleEquiv.injective.nontrivial

variable (F : Type) [Field F] [NumberField F] (r : ℕ)

attribute [local instance] discreteHeckeGeneralLinearIsAffine
  discreteHeckeGeneralLinearLocallyOfFiniteType discreteHeckeLocalTopology
  discreteHeckeRationalAddCommGroup discreteHeckeContinuousAddCommGroup
  discreteHeckeSmoothAddCommGroup discreteHeckeFormsAddCommGroup
  discreteHeckeStableAddCommGroup discreteHeckeRealizationAddCommGroup

local notation "n" => r + 1
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
local notation "π" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)

/-- An irreducible smooth matrix representation embedded in the forms of a summand
is equivalent, in local point coordinates, to any finite constituent of that summand. -/
theorem finiteConstituent_equiv_of_summandRealization
    (T : Subrepresentation π) (hT : IsClosedIrreducible T)
    {Q : IrreducibleOperatorSubquotient F r} {j : Q.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization T.toSubmodule Q j)
    (p : Langlands.Global.FinitePlace F) {X : ModuleCat.{0} ℂ}
    {τ : Representation ℂ (PlaceGroupPoints F G (.inr p)) X}
    (hτ : IsFiniteConstituent T.toRepresentation p X τ)
    (A : Correspondence.AutomorphicObject.{0, 0} (padicField p) r.succPNat)
    (f : A.obj.representation.IntertwiningMap (Q.subquotient.localRepresentation p))
    (hf : Function.Injective f.toLinearMap) :
    Nonempty (Representation.Equiv (A.obj.representation.comp
      (GeneralLinearLocalChart.localChart F r p).toMonoidHom) τ) := by
  let e := GeneralLinearLocalChart.localChart F r p
  let σ : Representation ℂ (PlaceGroupPoints F G (.inr p)) A.obj.obj :=
    A.obj.representation.comp e.toMonoidHom
  have hσ := (isIrreducible_comp_continuousMulEquiv_iff A.obj.representation e).mpr A.property.1
  have hσA := isAdmissible_comp_continuousMulEquiv A.obj.representation e A.property.2
  have : ∀ v : Langlands.Global.FinitePlace F,
      TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v)) :=
    GeneralLinearLocalChart.totallyDisconnectedSpace F r
  have : CompleteSpace T.toSubmodule := hT.2.1.completeSpace_coe
  obtain ⟨hτI, hτA, k, hk⟩ := hτ
  have := carrier_nontrivial hτI
  have hk0 : k.toLinearMap ≠ 0 := LinearMap.ne_zero_of_injective hk
  let J := j.comp f.toLinearMap
  have := carrier_nontrivial A.property.1
  have hJ0 : J ≠ 0 := LinearMap.ne_zero_of_injective (hj.2.1.comp hf)
  have hJrange : LinearMap.range J ≤ T.toSubmodule := by
    rw [← hj.2.2.2.1]
    exact le_trans (LinearMap.range_comp_le_range _ _) (Submodule.le_topologicalClosure _)
  have hJ (g : PlaceGroupPoints F G (.inr p)) (x : A.obj.obj) :
      J (σ g x) = π (AdelicGroupPoints.ofPlace F G (.inr p) g) (J x) := by
    have hfg := LinearMap.congr_fun (f.isIntertwining' (e g)) x
    change f.toLinearMap (A.obj.representation (e g) x) =
      Q.subquotient.localRepresentation p (e g) (f.toLinearMap x) at hfg
    change j (f.toLinearMap (A.obj.representation (e g) x)) = _
    rw [hfg, hj.2.2.2.2]
    change π (AdelicGroupPoints.ofPlace F G (.inr p) (e.symm (e g))) (J x) = _
    rw [e.symm_apply_apply g]
  obtain ⟨b, hb⟩ := finite_factor_isotypic F G hG T.toSubmodule
    hT.isIrreducibleSubrepresentation p τ hτA hτI k.toLinearMap hk0
    (fun g x => LinearMap.congr_fun (k.isIntertwining' g) x)
    _ σ hσA.1 hσ J hJ0 hJrange hJ
  exact ⟨Representation.Equiv.mk b fun g => LinearMap.ext (hb g)⟩

variable [CompactSpace (AdeleQuotient F)]

open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents localClass)

private theorem localClass_isSpherical {r : ℕ} {S : CuspidalOperatorRealization F r}
    (P : CuspidalSpectralPresentation.{0, 0} S) (h : HasIrreducibleAdmissibleComponents P)
    (p : Langlands.Global.FinitePlace F) (hp : p ∉ P.tensorExceptional) :
    Correspondence.IsSphericalClass (padicField p) (localClass P h p) := by
  refine (LocalRealization.padicClass_isSpherical_iff (P.localComponent p) (h p).1 (h p).2).mpr ?_
  obtain ⟨f, hf, hfix⟩ :=
    P.presentation.localComponent_exists_integral_fixed P.finiteSlice.nonzero p hp
  exact (Submodule.ne_bot_iff _).mpr ⟨f, fun g => hfix g.1 g.2, hf⟩

/-- Matching finite constituents outside a finite set imply equality of the cuspidal support
multisets of the forms realizing the two summands. -/
def GeneralLinearDiscreteCuspidalSupportComparisonStatement : Prop :=
  ∀
    (T T' : Subrepresentation π) (_ : IsClosedIrreducible T) (_ : IsClosedIrreducible T')
    {Q Q' : IrreducibleOperatorSubquotient F r} {j : Q.Space →ₗ[ℂ] H}
    {j' : Q'.Space →ₗ[ℂ] H}
    (_ : IsCanonicalL2SummandRealization T.toSubmodule Q j)
    (_ : IsCanonicalL2SummandRealization T'.toSubmodule Q' j')
    (bad : Finset (Langlands.Global.FinitePlace F))
    (_ : ∀ p : Langlands.Global.FinitePlace F, p ∉ bad →
      ∃ (X X' : ModuleCat.{0} ℂ)
        (τ : Representation ℂ (PlaceGroupPoints F G (.inr p)) X)
        (τ' : Representation ℂ (PlaceGroupPoints F G (.inr p)) X'),
        IsFiniteConstituent T.toRepresentation p X τ ∧
        IsFiniteConstituent T'.toRepresentation p X' τ' ∧ Nonempty (τ.Equiv τ'))
    {D D' : IsobaricData F}, Q.HasCuspidalSupport.{0, 0} D →
      Q'.HasCuspidalSupport.{0, 0} D' → D = D'

set_option maxHeartbeats 800000 in
/-- Compare the two systems of normalized block inductions via a common spherical
subquotient at each finite place outside a finite set. -/
theorem cuspidalSupport_eq_of_matching_finiteConstituents :
    GeneralLinearDiscreteCuspidalSupportComparisonStatement F r := by
  classical
  intro T T' hT hT' Q Q' j j' hj hj' bad hmatch D D' hD hD'
  obtain ⟨k, m, hm, S, P, h, hQ, rfl⟩ := hD
  obtain ⟨k', m', hm', S', P', h', hQ', rfl⟩ := hD'
  obtain ⟨A, E, hAsub, hAfix, hAemb⟩ := hQ.1
  obtain ⟨A', _, hA'sub, _, hA'emb⟩ := hQ'.1
  let B := Finset.univ.biUnion (fun i => (P i).tensorExceptional)
  let B' := Finset.univ.biUnion (fun i => (P' i).tensorExceptional)
  have hr := cuspidalInducingDataRigidity.{0, 0} F r k k' m m' hm hm' S S' P P' h h'
    (bad ∪ (E ∪ (B ∪ B')))
  obtain ⟨e, he⟩ := hr fun p hp => by
    simp only [Finset.mem_union, not_or] at hp
    have hpP (i : Fin k) : p ∉ (P i).tensorExceptional := fun hi =>
      hp.2.2.1 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
    have hpP' (i : Fin k') : p ∉ (P' i).tensorExceptional := fun hi =>
      hp.2.2.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
    obtain ⟨X, X', τ, τ', hτ, hτ', ⟨b⟩⟩ := hmatch p hp.1
    obtain ⟨f, hf⟩ := hAemb p
    obtain ⟨f', hf'⟩ := hA'emb p
    obtain ⟨a⟩ := finiteConstituent_equiv_of_summandRealization F r T hT hj p hτ (A p) f hf
    obtain ⟨a'⟩ := finiteConstituent_equiv_of_summandRealization F r T' hT' hj' p hτ' (A' p) f' hf'
    let c := (a'.trans b.symm).trans a.symm
    let d := GeneralLinearLocalChart.localChart F r p
    let q : (A' p).obj.representation.Equiv (A p).obj.representation :=
      Representation.Equiv.mk c.toLinearEquiv fun g => LinearMap.ext fun x => by
        have hc := Representation.IntertwiningMap.isIntertwining _ _ c.toIntertwiningMap (d.symm g) x
        change c ((A' p).obj.representation (d (d.symm g)) x) =
          (A p).obj.representation (d (d.symm g)) (c x) at hc
        rw [d.apply_symm_apply g] at hc
        exact hc
    exact ⟨fun i => localClass_isSpherical F (P i) (h i) p (hpP i),
      fun i => localClass_isSpherical F (P' i) (h' i) p (hpP' i),
      A p, hAfix p hp.2.1, hAsub p, (Unramified.isSubquotientOf_iff_of_equiv q).mp (hA'sub p)⟩
  let a := fun i => (⟨m i, (S i).isoClass⟩ : PositiveRankCuspidalClass F)
  let a' := fun i => (⟨m' i, (S' i).isoClass⟩ : PositiveRankCuspidalClass F)
  change Finset.univ.val.map a = Finset.univ.val.map a'
  calc
    Finset.univ.val.map a = Finset.univ.val.map (a' ∘ e) := by
      congr 1
      exact funext he
    _ = (Finset.univ.val.map e).map a' := (Multiset.map_map _ _ _).symm
    _ = _ := by rw [Multiset.map_univ_val_equiv]

end Langlands.Shimura.HarrisClozel
