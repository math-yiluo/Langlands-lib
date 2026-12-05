import Langlands.Covering.KazhdanPatterson.KPBlockCaseEndomorphism
import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryProof
import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalMinimalFiltration
import Langlands.Covering.KazhdanPatterson.KPUniformJacquetDetection
import Langlands.Representation.Smooth.RenardCentralCharacterProof
import Langlands.Representation.Filtration.CentralPolynomialGradedMap

/-! # Annihilating polynomials of central elements on covered Levi functors -/

noncomputable section

open CategoryTheory Polynomial

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

section LeviCentral

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {M Q L N : Subgroup G}

/-- A polynomial annihilating the action on the inducing representation of an element of the
inducing Levi that commutes with the ambient Levi annihilates its action on the normalized
induction. -/
theorem leviNormalizedInduction_aeval_eq_zero_of_commute (hM : IsClosed (M : Set G))
    (hLM : L ≤ M)
    (h : Aubert.General.IsSemidirectDecomposition (Q.subgroupOf M) (L.subgroupOf M)
      (N.subgroupOf M))
    (hN : IsClosed (N : Set G)) (A : SmoothRep.{0, uG, uV} ℂ L) (z : G) (hzL : z ∈ L)
    (hz : ∀ m ∈ M, Commute z m) (P : ℂ[X])
    (hP : aeval (A.representation ⟨z, hzL⟩) P = 0) :
    aeval (((Aubert.General.leviNormalizedInductionFunctor hM hLM h hN).obj A).representation
      ⟨z, hLM hzL⟩) P = 0 := by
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
  refine LinearMap.ext fun f => ?_
  apply Subtype.ext
  apply Subtype.ext
  funext x
  exact (CentralEigenspaceSplitting.aeval_map_apply (ev x) _ _ (hev x) P f).trans
    (by rw [hP]; rfl)

end LeviCentral

section KPCentral

open NormalizedTwoCocycle.Extension (inl projection)

universe u uV

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- A polynomial annihilating the action of an element of `M̃_I` commuting with `M̃_K` on `ρ`
annihilates its action on `i^K_I ρ`. -/
theorem kpLeviInduction_aeval_eq_zero {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, uV} ℂ (kpStandardLevi σ I))
    (z : σ.Extension) (hzI : z ∈ kpStandardLevi σ I)
    (hz : ∀ m ∈ kpStandardLevi σ K, Commute z m) (P : ℂ[X])
    (hP : letI : TopologicalSpace σ.Extension := D.topology
      aeval (ρ.representation ⟨z, hzI⟩) P = 0) :
    letI : TopologicalSpace σ.Extension := D.topology
    aeval (((kpLeviInduction.{u, uV} σ D hn hIK).obj ρ).representation
      ⟨z, kpStandardLevi_mono σ hIK hzI⟩) P = 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  exact leviNormalizedInduction_aeval_eq_zero_of_commute (kpStandardLevi_isClosed σ D hn K)
    (kpStandardLevi_mono σ hIK) (kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK)
    (kpStandardUnipotent_isClosed σ D hn I) ρ z hzI hz P hP

/-- Let `χ` be an open-kernel character of `M̃_K` that is trivial on the lifted unipotent radical
of `M̃_J`, `J ⊆ K`. If a polynomial `P` annihilates the action of `y ∈ M̃_J` on `r^K_J ρ`, then
`P(χ(y)⁻¹ X)` annihilates the action of `y` on `r^K_J (ρ ⊗ χ)`. -/
theorem kpLeviJacquet_twist_aeval_eq_zero {J K : Finset (Fin (r - 1))} (hJK : J ⊆ K)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, uV} ℂ (kpStandardLevi σ K))
    (χ : kpStandardLevi σ K →* ℂˣ)
    (hχ : letI : TopologicalSpace σ.Extension := D.topology
      IsOpen (χ.ker : Set (kpStandardLevi σ K)))
    (hU : ∀ x : kpStandardLevi σ K, (x : σ.Extension) ∈ kpStandardUnipotent σ D hn J →
      χ x = 1)
    (y : kpStandardLevi σ J) (P : ℂ[X])
    (hP : letI : TopologicalSpace σ.Extension := D.topology
      aeval (((kpLeviJacquet.{u, uV} σ D hn hJK).obj ρ).representation y) P = 0) :
    letI : TopologicalSpace σ.Extension := D.topology
    aeval (((kpLeviJacquet.{u, uV} σ D hn hJK).obj (ρ.twist χ hχ)).representation y)
      (P.comp (C ((χ ⟨y, kpStandardLevi_mono σ hJK y.2⟩ : ℂˣ) : ℂ)⁻¹ * X)) = 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  let h := kpStandard_isSemidirectDecomposition_of_subset σ D hn hJK
  let U' : Subgroup (kpStandardLevi σ K) :=
    (kpStandardUnipotent σ D hn J).subgroupOf (kpStandardLevi σ K)
  let M' : Subgroup (kpStandardLevi σ K) :=
    (kpStandardLevi σ J).subgroupOf (kpStandardLevi σ K)
  have hU' : IsClosed (U' : Set (kpStandardLevi σ K)) :=
    (kpStandardUnipotent_isClosed σ D hn J).preimage continuous_subtype_val
  have hMU : M' ≤ Subgroup.normalizer U' := h.levi_le_normalizer
  have hN : U' ≤ χ.ker := fun x hx => hU x hx
  let δ := HaarModulus.closedInverseHalfCharacter U' hU' M' hMU
  let E := (twistEquiv δ (Jacquet.Localization.trivialEquiv
      (Langlands.twist χ ρ.representation) U' M' hMU)).trans
    ((Jacquet.twistActionTwistEquiv ρ.representation U' M' hMU χ hN δ).trans
      (twistEquiv (χ.comp M'.subtype)
        (twistEquiv δ (Jacquet.Localization.trivialEquiv ρ.representation U' M' hMU).symm)))
  let y' : M' := ⟨⟨y, kpStandardLevi_mono σ hJK y.2⟩, y.2⟩
  let c : ℂ := ((χ ⟨y, kpStandardLevi_mono σ hJK y.2⟩ : ℂˣ) : ℂ)
  have hc : c ≠ 0 := Units.ne_zero _
  change aeval ((Langlands.twist δ (Jacquet.Localization.action
      (Langlands.twist χ ρ.representation) U' 1 M' hMU
      (Jacquet.Localization.isInvariant_one U' M' hMU))) y') _ = 0
  refine CentralEigenspaceSplitting.aeval_eq_zero_of_injective_linearMap E.toLinearEquiv.toLinearMap
    E.toLinearEquiv.injective _
    (c • (Langlands.twist δ (Jacquet.Localization.action ρ.representation U' 1 M' hMU
      (Jacquet.Localization.isInvariant_one U' M' hMU))) y')
    (fun v => Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap y' v) _ ?_
  exact CentralEigenspaceSplitting.aeval_comp_smul_eq_zero _ c hc P hP

/-- A smooth isomorphism transports a scalar action of a group element. -/
theorem _root_.Langlands.SmoothRep.apply_eq_smul_of_iso {H : Type u} [Group H]
    [TopologicalSpace H] {A B : SmoothRep.{0, u, uV} ℂ H} (φ : A ≅ B) (g : H) (d : ℂ)
    (h : ∀ v, B.representation g v = d • v) (v : A) : A.representation g v = d • v := by
  have hinj : Function.Injective (SmoothRep.hom φ.hom) := fun a b hab => by
    have key : ∀ x : A, SmoothRep.hom φ.inv (SmoothRep.hom φ.hom x) = x := fun x => by
      change SmoothRep.hom (φ.hom ≫ φ.inv) x = x
      rw [φ.hom_inv_id]
      rfl
    rw [← key a, ← key b, hab]
  apply hinj
  rw [Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom φ.hom) g v, h, map_smul]

set_option maxHeartbeats 1600000 in
/-- Let `π` be an irreducible smooth representation of `M̃_I`, `I_w ⊆ I`, and let `y` be an
element of the lifted diagonal torus `M̃_∅` commuting with `M̃_{I_w}`. Then a monic polynomial
annihilates the action of `y` on the normalized Jacquet module `r^I_{I_w} π`. -/
theorem kpLeviJacquet_exists_monic_aeval_eq_zero {I Iw : Finset (Fin (r - 1))} (hIwI : Iw ⊆ I)
    (π : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hπ : letI : TopologicalSpace σ.Extension := D.topology
      π.IsIrreducible)
    (y : σ.Extension) (hy : y ∈ kpStandardLevi σ ∅)
    (hyc : ∀ m ∈ kpStandardLevi σ Iw, Commute y m) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ P : ℂ[X], P.Monic ∧
      aeval (((kpLeviJacquet.{u, u} σ D hn hIwI).obj π).representation
        ⟨y, kpStandardLevi_mono σ (Finset.empty_subset _) hy⟩) P = 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  classical
  have : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  have : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  have : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  have : T2Space σ.Extension := D.t2Space
  have : TotallyDisconnectedSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have : TotallyDisconnectedSpace σ.Extension := D.totallyDisconnectedSpace
  have : SigmaCompactSpace σ.Extension := sigmaCompactSpace_extension σ D hn
  obtain ⟨I', hI'I, ρ, hρi, hρc, j, hj⟩ := (kpLeviCuspidalTheory.{u} F r n σ D hn I).1 π hπ
  obtain ⟨m, s, e, hiso, hsub⟩ := kpLeviCuspidalMinimalFiltration σ D hn hI'I hIwI ρ hρc
  let yw : kpStandardLevi σ Iw := ⟨y, kpStandardLevi_mono σ (Finset.empty_subset _) hy⟩
  have hd : ∀ i : Fin m, ∃ d : ℂ, ∀ v, (s.gradedRepresentation i).ρ yw v = d • v := by
    intro i
    by_cases hs : BlocksInto I' Iw (e i).val
    · obtain ⟨φ⟩ := hiso i hs
      let K := conjugateRoots I' (e i).val
      let A := (Aubert.General.conjugationFunctor (kpPermutationLift σ (e i).val)
        (kpLeviRepresentative_conjugation σ (e i) hs)).obj ρ
      have hA : A.IsIrreducible :=
        (isIrreducible_conjugationFunctor_obj_iff _ _ ρ).mpr hρi
      have : LocallyCompactSpace (kpStandardLevi σ K) :=
        (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
      have : SigmaCompactSpace (kpStandardLevi σ K) :=
        (kpStandardLevi_isClosed σ D hn K).sigmaCompactSpace
      obtain ⟨χ, hχ⟩ := (Renard.Smooth.centralCharacter.{u, u, u} (kpStandardLevi σ K)
        (Subgroup.center _) le_rfl).1 A A.representation A.isSmooth hA
      have hyK : y ∈ kpStandardLevi σ K := kpStandardLevi_mono σ (Finset.empty_subset _) hy
      have hyZ : (⟨y, hyK⟩ : kpStandardLevi σ K) ∈ Subgroup.center (kpStandardLevi σ K) :=
        Subgroup.mem_center_iff.mpr fun x => Subtype.ext
          (hyc x (kpStandardLevi_mono σ (conjugateRoots_subset hs) x.2)).eq.symm
      refine ⟨(χ ⟨⟨y, hyK⟩, hyZ⟩ : ℂ), fun v => ?_⟩
      exact SmoothRep.apply_eq_smul_of_iso φ yw _
        (kpLeviInduction_apply_of_commute σ hn D (conjugateRoots_subset hs) A y hyK hyc _
          (fun w => hχ ⟨⟨y, hyK⟩, hyZ⟩ w)) v
    · exact ⟨0, fun v => @Subsingleton.elim _ (hsub i hs) _ _⟩
  choose d hd using hd
  refine ⟨∏ i, (X - C (d i)), monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _, ?_⟩
  have h1 := CentralEigenspaceSplitting.aeval_prod_eq_zero s yw d hd
  exact CentralEigenspaceSplitting.aeval_eq_zero_of_injective_linearMap
    (SmoothRep.hom ((kpLeviJacquet.{u, u} σ D hn hIwI).map j)).toLinearMap
    (ExactSmoothTransport.map_injective _ (kpLeviJacquet_isExact σ D hn hIwI) j hj) _ _
    (fun v => Representation.IntertwiningMap.isIntertwining _ _ _ yw v) _ h1

end KPCentral

end Langlands.KazhdanPatterson
