import Langlands.Covering.KazhdanPatterson.KPPrincipalBorelJacquetStatement
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesHomProof
import Langlands.Representation.Filtration.ObjectTransport
import Mathlib.Algebra.DirectSum.Internal

/-! # The Weyl filtration of the Borel Jacquet module of a genuine principal series -/

noncomputable section

open CategoryTheory
open scoped DirectSum

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection)
open CentralCharacterSplitting

attribute [local instance] trivialCoefficientAction

universe u

private theorem isIrreducible_of_equiv {M V W : Type u} [Group M]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ M V} {π : Representation ℂ M W}
    (e : ρ.Equiv π) (hπ : π.IsIrreducible) : ρ.IsIrreducible := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule] at hπ ⊢
  exact (LinearMap.isSimpleModule_iff_of_bijective
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap) e.bijective).mpr hπ

private def directSumEquivOfInternal {M : Type u} [Group M] [TopologicalSpace M]
    {ι : Type} [DecidableEq ι] (A : SmoothRep.{0, u, u} ℂ M) (V : ι → SmoothRep.{0, u, u} ℂ M)
    (S : ι → Subrepresentation A.representation) (hS : DirectSum.IsInternal (fun i => (S i).toSubmodule))
    (e : ∀ i, (V i).representation.Equiv (S i).toRepresentation) :
    (SmoothRep.directSum V).representation.Equiv A.representation := by
  let E := DFinsupp.mapRange.linearEquiv (fun i => (e i).toLinearEquiv)
  let B := LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun i => (S i).toSubmodule)) hS
  refine Representation.Equiv.mk (E.trans B) fun g => ?_
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro v
  have hE (w : V i) : E (DirectSum.lof ℂ ι (fun j => V j) i w) =
      DirectSum.lof ℂ ι (fun j => (S j).toSubmodule) i (e i w) := by
    simp only [E, DFinsupp.mapRange.linearEquiv_apply, DirectSum.lof_eq_of]
    exact DFinsupp.mapRange_single
  change B (E (DirectSum.lmap (fun j => (V j).representation g)
      (DirectSum.lof ℂ ι (fun j => V j) i v))) =
    A.representation g (B (E (DirectSum.lof ℂ ι (fun j => V j) i v)))
  rw [DirectSum.lmap_lof, hE, hE]
  change DirectSum.coeLinearMap (fun j => (S j).toSubmodule)
      (DirectSum.lof ℂ ι (fun j => (S j).toSubmodule) i (e i ((V i).representation g v))) =
    A.representation g (DirectSum.coeLinearMap (fun j => (S j).toSubmodule)
      (DirectSum.lof ℂ ι (fun j => (S j).toSubmodule) i (e i v)))
  rw [DirectSum.coeLinearMap_lof, DirectSum.coeLinearMap_lof]
  exact congrArg Subtype.val
    (Representation.IntertwiningMap.isIntertwining _ _ (e i).toIntertwiningMap g v)

set_option maxHeartbeats 800000 in
/-- The actual normalized Borel Jacquet module has the Weyl composition
    factors, and distinct Weyl central characters give its direct sum. -/
theorem kpPrincipalBorelJacquet : KPPrincipalBorelJacquetStatement.{u} := by
  classical
  intro F _ _ _ _ r n σ D hn ε P
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : T2Space σ.Extension := D.t2Space
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : SigmaCompactSpace σ.Extension := kpExtension_sigmaCompactSpace σ D hn
  intro _ g hg τw
  let M := leviPreimage (BlockShape.singletons r) σ
  let : T2Space M := inferInstanceAs (T2Space (leviPreimage (BlockShape.singletons r) σ))
  let : NonarchimedeanGroup M := subgroupNonarchimedean (leviPreimage (BlockShape.singletons r) σ)
  let T := kpParabolicTriple σ D hn (BlockShape.singletons r)
  let X := kpBorelCoverDatum σ D hn
  let : CompactSpace (Induction.LeftQuotient X.P) := kpParabolic_compactSpace σ D hn (BlockShape.singletons r)
  let I := Aubert.General.normalizedInductionFunctor.{u, u} X.decomposition X.isClosed_U
  let J := Aubert.General.jacquetFunctor.{u, u} X.decomposition X.isClosed_U
  let τ : SmoothRep.{0, u, u} ℂ X.M := P.torusRepresentation.obj
  let A := J.obj (I.obj τ)
  let B := ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).obj (P.principalSeries hn)).obj
  let eI : (P.principalSeries hn).obj ≅ I.obj τ :=
    (ClosedSemidirect.trivialRadicalCharacter T).normalizedInductionIso X.decomposition rfl
      (kpBorelRadical_isUnimodularModulus σ D hn) τ
  let eJ : B ≅ A := J.mapIso eI
  obtain ⟨m, s, e, hs⟩ := exists_kpBorelOrderedDoubleCosets σ D hn
  let C := X.jacquetObjectFiltration s τ
  let hN := isHeisenbergType_leviPreimage_singletons σ hn
  have hLag (Q : KPPrincipalSeriesCharacter σ D ε) := isLagrangian_of_isMaximalCommutative σ Q.maximal
  have hInj (Q : KPPrincipalSeriesCharacter σ D ε) :=
    injective_comp_inclusion_range_leviCoefficientInclusion σ ε
      (fun a => Q.maximal.center_le (leviPreimageCoefficientInclusion_mem_center _ σ a)) Q.character Q.coefficient
      (hN.le_of_isLagrangian (hLag Q))
  have hIrred (Q : KPPrincipalSeriesCharacter σ D ε) : Q.torusRepresentation.obj.representation.IsIrreducible :=
    isIrreducible_smoothInduced_lagrangian hN (hLag Q) Q.character (hInj Q) Q.continuous_character
  have hAct (Q : KPPrincipalSeriesCharacter σ D ε) (z : Subgroup.center M) (v : Q.torusRepresentation.obj) :
      Q.torusRepresentation.obj.representation z v = (Q.centralCharacter z : ℂ) • v :=
    smoothInduced_lagrangian_apply_of_mem_center (hLag Q) Q.character z.property v
  have heGr (i : Fin m) : Nonempty ((C.gradedRepresentation i).ρ.Equiv (τw (e i)).representation) := by
    let f := X.leviConj (s.representative i) (e i) (hs i)
    let Q := P.weylTwist (hg (e i))
    have hf := X.leviConj_surjective (s.representative i) (e i) (hs i)
    have hi : Representation.IsIrreducible (τ.representation.comp f) :=
      CuspidalSupport.isIrreducible_comp_of_surjective τ.representation (hρ := hIrred P) f hf
    have hπ (z : M) (hz : z ∈ Subgroup.center M) (v : τ) :
        (τ.representation.comp f) z v = (Q.centralCharacter ⟨z, hz⟩ : ℂ) • v := by
      let z' := Subgroup.centerCongr (torusPermutationConj σ (hs i)) ⟨z, hz⟩
      have ha := hAct P z' v
      change τ.representation (f z) v = _ at ha
      change τ.representation (f z) v = _
      rw [ha, P.centralCharacter_weylTwist, kpWeylTwist_eq σ (hg (e i)) (hs i)]
      rfl
    obtain ⟨e₁⟩ := nonempty_equiv_stoneVonNeumannRepresentation hN (hLag Q) Q.character (hInj Q)
      (τ.representation.comp f) hi hπ
    let e₂ := smoothInducedLagrangianEquiv hN (hLag Q) Q.character (hInj Q) Q.continuous_character
    exact ⟨(Representation.equivOfIso (X.jacquetGradedIso s i (e i) (hs i) τ)).trans (e₁.trans e₂.symm)⟩
  have htarget (i : Fin m) : (τw (e i)).representation.IsIrreducible := hIrred (P.weylTwist (hg (e i)))
  refine ⟨?_, ?_⟩
  · let eBA := SmoothRep.equivOfIso eJ
    let CB := LengthTwo.transport eBA.symm C
    have heCB (i : Fin m) : Nonempty ((CB.gradedRepresentation i).ρ.Equiv (τw (e i)).representation) := by
      obtain ⟨h⟩ := heGr i
      exact ⟨(C.equivTransportGradedEquiv eBA.symm i).symm.trans h⟩
    refine ⟨m, e, CB, fun i => ?_, fun i => ?_⟩
    · obtain ⟨f⟩ := heCB i
      exact isIrreducible_of_equiv f (htarget i)
    · obtain ⟨f⟩ := heCB i
      exact ⟨Rep.mkIso f⟩
  · intro hreg
    let τx (w : Equiv.Perm (Fin r)) : SmoothRep.{0, u, u} ℂ X.M := τw w
    let χ (w : Equiv.Perm (Fin r)) := kpWeylTwist σ (hg w) P.centralCharacter
    have hχ : Function.Injective χ := fun w w' h =>
      eq_of_kpWeylTwist_eq_kpWeylTwist σ hreg (hg w) (hg w') h
    have hχi : Function.Injective (fun i => χ (e i)) := hχ.comp e.injective
    have hgr (i : Fin m) (z : Subgroup.center X.M) (v : C.gradedRepresentation i) :
        (C.gradedRepresentation i).ρ (z : X.M) v = (χ (e i) z : ℂ) • v := by
      obtain ⟨f⟩ := heGr i
      have h := hAct (P.weylTwist (hg (e i))) z
      rw [P.centralCharacter_weylTwist] at h
      exact apply_eq_smul_of_equiv f h v
    obtain ⟨h₁, h₂, _⟩ := splitting_of_distinct_centralCharacters C (fun i => χ (e i)) hχi hgr
    let S (w : Equiv.Perm (Fin r)) : Subrepresentation A.representation :=
      centralCharacterSpace A.representation (χ w) 1
    have h₁' (i : Fin m) : Nonempty ((τx (e i)).representation.Equiv (S (e i)).toRepresentation) := by
      obtain ⟨f⟩ := h₁ i
      obtain ⟨g⟩ := heGr i
      exact ⟨g.symm.trans f.symm⟩
    change iSupIndep (fun i => (S (e i)).toSubmodule) at h₂
    have hIndep : iSupIndep (fun w => (S w).toSubmodule) := by
      have h := h₂.comp e.symm.injective
      have hfun : ((fun i => (S (e i)).toSubmodule) ∘ e.symm) = fun w => (S w).toSubmodule := by
        funext w
        simp only [Function.comp_apply, e.apply_symm_apply]
      rwa [hfun] at h
    have hTop : (⨆ w, (S w).toSubmodule) = ⊤ := by
      rw [← Langlands.Subrepresentation.toSubmodule_iSup]
      change (⨆ w, S w).toSubmodule = ⊤
      rw [← e.iSup_comp (g := S)]
      rw [show (⨆ i, S (e i)) = ⊤ from iSup_centralCharacterSpace_eq_top C _ hχi hgr]
      rfl
    have hS (w : Equiv.Perm (Fin r)) : Nonempty ((τx w).representation.Equiv (S w).toRepresentation) := by
      have hw : e (e.symm w) = w := e.apply_symm_apply w
      obtain ⟨f⟩ := h₁' (e.symm w)
      rw [hw] at f
      exact ⟨f⟩
    let E := directSumEquivOfInternal A τx S
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hIndep hTop) (fun w => (hS w).some)
    exact ⟨eJ ≪≫ SmoothRep.mkIso E.symm⟩

end Langlands.KazhdanPatterson
