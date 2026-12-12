import Langlands.Covering.KazhdanPatterson.KPCutRefinementDisc

/-! # Closed unit disc bounds via the geometric filtration -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

section LeviCentral

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {M Q L N : Subgroup G}

theorem unitDisc_leviNormalizedInduction_of_commute (hM : IsClosed (M : Set G))
    (hLM : L ≤ M)
    (h : Aubert.General.IsSemidirectDecomposition (Q.subgroupOf M) (L.subgroupOf M)
      (N.subgroupOf M))
    (hN : IsClosed (N : Set G)) (A : SmoothRep.{0, uG, uV} ℂ L) (z : G) (hzL : z ∈ L)
    (hz : ∀ m ∈ M, Commute z m)
    (hP : HasUnitDiscSpectrum (A.representation ⟨z, hzL⟩)) :
    HasUnitDiscSpectrum (((Aubert.General.leviNormalizedInductionFunctor hM hLM h hN).obj A).representation
      ⟨z, hLM hzL⟩) := by
  let := hM.locallyCompactSpace
  have hNM : IsClosed ((N.subgroupOf M : Subgroup M) : Set M) :=
    hN.preimage continuous_subtype_val
  let A' := (SmoothRep.pullbackFunctor (Aubert.General.subgroupOfContinuousEquiv hLM)).obj A
  let zM : M := ⟨z, hLM hzL⟩
  have hzc : zM ∈ Subgroup.center M :=
    Subgroup.mem_center_iff.mpr fun m => Subtype.ext (hz m m.2).eq.symm
  let X := (Aubert.General.leviNormalizedInductionFunctor hM hLM h hN).obj A
  let ev : M → (X →ₗ[ℂ] A) := fun x =>
    { toFun := fun f => Induction.eval (Q.subgroupOf M)
        (Aubert.General.inducingRepresentation h hNM A') f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev : ∀ (x : M) (f : X), ev x (X.representation zM f) =
      A.representation ⟨z, hzL⟩ (ev x f) := by
    intro x f
    change Induction.eval (Q.subgroupOf M) (Aubert.General.inducingRepresentation h hNM A') f
        (x * zM) = _
    rw [show x * zM = zM * x from Subgroup.mem_center_iff.mp hzc x]
    let mL : L.subgroupOf M := ⟨zM, hzL⟩
    let p : Q.subgroupOf M := ⟨zM, h.levi_le mL.2⟩
    change Induction.eval (Q.subgroupOf M) (Aubert.General.inducingRepresentation h hNM A') f
        ((p : M) * x) = _
    rw [Aubert.General.normalizedInductionFunctor_covariant h hNM A' f p x,
      Aubert.General.closedHalfCharacter_eq_one_of_mem_center (N.subgroupOf M) (Q.subgroupOf M)
        hNM h.le_normalizer p hzc, Units.val_one, one_smul]
    rw [show h.projection p = mL from h.projection_levi mL]
    rfl
  intro a f hf he
  obtain ⟨x, hx⟩ : ∃ x, ev x f ≠ 0 := by
    by_contra! h0
    apply hf
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact h0 x
  refine hP a (ev x f) hx ?_
  rw [← hev, he, map_smul]

omit [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- An eigenvector survives in the first step of a finite filtration containing it. -/
theorem unitDisc_of_graded {A : Rep.{uV} ℂ G} {n : ℕ} (s : ObjectRepFiltration A n) (z : G)
    (hgr : ∀ i, HasUnitDiscSpectrum ((s.gradedRepresentation i).ρ z)) :
    HasUnitDiscSpectrum (A.ρ z) := by
  intro a v hv he
  suffices ∀ b : Fin (n+1), v ∈ s.subrepresentation b → ‖a‖ ≤ 1 from
    this (Fin.last n) (by rw [s.subrepresentation_last]; exact CentralEigenspaceSplitting.mem_top v)
  intro b
  induction b using Fin.induction with
  | zero =>
    rw [s.subrepresentation_zero]
    exact fun h => (hv (CentralEigenspaceSplitting.mem_bot_iff.mp h)).elim
  | succ i ih =>
    intro h
    let w : (s.subrepresentation i.succ).toSubmodule := ⟨v,h⟩
    by_cases h0 : (s.gradedProjection i).hom w = 0
    · exact ih ((CentralEigenspaceSplitting.gradedProjection_eq_zero_iff s i w).mp h0)
    refine hgr i a _ h0 ?_
    have hw : (s.subrepresentation i.succ).toRepresentation z w = a • w := Subtype.ext he
    rw [← Rep.hom_comm_apply, hw, map_smul]

end LeviCentral

section KPCentral

open NormalizedTwoCocycle.Extension (inl projection)

universe u uV

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

theorem unitDisc_kpLeviInduction {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, uV} ℂ (kpStandardLevi σ I))
    (z : σ.Extension) (hzI : z ∈ kpStandardLevi σ I)
    (hz : ∀ m ∈ kpStandardLevi σ K, Commute z m)
    (hP : letI : TopologicalSpace σ.Extension := D.topology
      HasUnitDiscSpectrum (ρ.representation ⟨z, hzI⟩)) :
    letI : TopologicalSpace σ.Extension := D.topology
    HasUnitDiscSpectrum (((kpLeviInduction.{u, uV} σ D hn hIK).obj ρ).representation
      ⟨z, kpStandardLevi_mono σ hIK hzI⟩) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  exact unitDisc_leviNormalizedInduction_of_commute (kpStandardLevi_isClosed σ D hn K)
    (kpStandardLevi_mono σ hIK) (kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK)
    (kpStandardUnipotent_isClosed σ D hn I) ρ z hzI hz hP

open Aubert.General Geometric
open GeneralLinear (BlockShape permutation)

set_option maxHeartbeats 1300000 in
private theorem cut_disc_geometric (B : BlockShape r)
    (τ : letI := D.topology; SmoothRep.{0,u,u} ℂ (leviPreimage B σ))
    (hs : HasDiscOnSourceCuts σ D hn B τ) (i : Fin (r-1)) :
    letI := D.topology
    let I := BlockShape.leviRootSubsetEquiv r B
    let J := BlockShape.leviRootSubsetEquiv r (kpMaximalJacquetShape r i)
    let ρ := SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv r B)) τ
    HasUnitDiscSpectrum (((kpLeviJacquet σ D hn (Finset.subset_univ J)).obj
      ((kpLeviInduction σ D hn (Finset.subset_univ I)).obj ρ)).representation
        (kpMaximalCutTestElement σ i J)) := by
  let := D.topology
  let := D.isTopologicalGroup
  let I := BlockShape.leviRootSubsetEquiv r B
  let C := kpMaximalJacquetShape r i
  let J := BlockShape.leviRootSubsetEquiv r C
  let ρ := SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv r B)) τ
  let z := kpMaximalCutTestElement σ i J
  have hz (x : σ.Extension) (hx : x ∈ kpStandardLevi σ J) : Commute z.val x := by
    have hx' : x ∈ leviPreimage C σ := by
      change x ∈ leviPreimage (kpRootShape r J) σ at hx
      rwa [show kpRootShape r J = C from kpRootShape_leviRootSubsetEquiv r C] at hx
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp
      (kpLeviPrefixUniformizerPower_mem_center σ C 1) ⟨x, hx'⟩).symm
  obtain ⟨m, s, e, hgr⟩ := kpLeviGeometricLemma F r n σ D hn I J Finset.univ
    (Finset.subset_univ I) (Finset.subset_univ J) ρ
  refine unitDisc_of_graded s z ?_
  intro j
  obtain ⟨A, L, hAI, hLJ, g, _, hgP, hA, hg, ⟨eg⟩⟩ := hgr j
  have hAIw : A = vanishingRoots I J (e j).val :=
    eq_of_forall_mem_kpStandardLevi_iff σ fun x =>
      (hA x).trans (by
        symm
        simpa only [mem_kpStandardLevi, map_mul, map_inv, hgP] using
          mem_vanishingRoots_levi_iff (e j).property.1 (projection σ x))
  subst A
  have hw : IsMinimalRepresentative B (kpMaximalJacquetShape r i) (e j).val := by
    simpa only [I, J, C, kpRootShape_leviRootSubsetEquiv] using (e j).property.1
  let zL := kpMaximalCutTestElement σ i L
  let c := conjugationEquiv g hg
  have hy : c zL ∈ Subgroup.center _ := by
    apply Subgroup.mem_center_iff.mpr
    intro a
    obtain ⟨b, rfl⟩ := c.surjective a
    rw [← map_mul, ← map_mul]
    exact congrArg c (Subtype.ext (hz b.val (kpStandardLevi_mono σ hLJ b.property)).eq.symm)
  have hd := hs i (e j).val hw (c zL) hy (by
    rw [show (c zL).val = g⁻¹ * zL.val * g from rfl, map_mul, map_mul, map_inv, hgP,
      coe_kpMaximalCutTestElement, projection_maximal_diagonal,
      permutation_inv_mul_diagonalUnits_mul]
    rfl)
  refine HasUnitDiscSpectrum.of_equiv (SmoothRep.equivOfIso eg) z ?_
  exact unitDisc_kpLeviInduction σ D hn hLJ ((conjugationFunctor g hg).obj
    ((kpLeviJacquet σ D hn hAI).obj ρ)) z.val zL.property hz hd

set_option maxHeartbeats 1100000 in
/-- The source bounds on permuted cuts imply all maximal Jacquet bounds on the product. -/
theorem maximal_unitDisc_of_sourceCuts (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (B : BlockShape r) (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (P : KPGenuineSmoothRep.{u,u} σ D.topology ε)
    (e : (kpNormalizedInduction σ D hn ε B).obj τ ≅ P)
    (hs : HasDiscOnSourceCuts σ D hn B τ.obj) : HasBoundedKPMaximalJacquetSpectra σ D hn ε P := by
  let := D.topology
  intro i
  let C := kpMaximalJacquetShape r i
  let I := BlockShape.leviRootSubsetEquiv r B
  let J := BlockShape.leviRootSubsetEquiv r C
  let hJ : kpRootShape r J = C := kpRootShape_leviRootSubsetEquiv r C
  let eP : SmoothRep.pullback (kpWholeLeviEquiv σ D) P.obj ≅
      SmoothRep.pullback (kpWholeLeviEquiv σ D) ((kpNormalizedInduction σ D hn ε B).obj τ).obj :=
    (SmoothRep.pullbackFunctor (kpWholeLeviEquiv σ D)).mapIso ((ObjectProperty.ι _).mapIso e.symm)
  let ei := kpNormalizedInductionShapeIso σ D hn ε I (kpRootShape_leviRootSubsetEquiv r B) τ
  let ej := kpNormalizedJacquetShapeIso σ D hn ε J hJ P ≪≫
    (kpLeviJacquet σ D hn (Finset.subset_univ J)).mapIso (eP ≪≫ ei)
  let z := kpMaximalCutTestElement σ i J
  have key := HasUnitDiscSpectrum.of_equiv (SmoothRep.equivOfIso ej) z
    (cut_disc_geometric σ D hn B τ.obj hs i)
  have hx : kpShapeLeviEquiv σ D J hJ z = kpLeviPrefixUniformizerPower σ C 1 := by
    apply Subtype.ext
    rw [kpShapeLeviEquiv_coe]
    rfl
  change HasUnitDiscSpectrum (((kpNormalizedJacquet σ D hn ε C).obj P).obj.representation
    (kpShapeLeviEquiv σ D J hJ z)) at key
  rwa [hx] at key

end KPCentral
end Langlands.KazhdanPatterson
