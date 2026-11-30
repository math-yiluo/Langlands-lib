import Langlands.BaseChange.TwistedCharacter.Devissage
import Langlands.BaseChange.TwistedLeviJacquetExactness
import Langlands.BaseChange.TwistedLeviJacquetIrreducible
import Langlands.BaseChange.TwistedLeviJacquetTraceRealizationStatement

/-! # Dévissage for relative twisted Jacquet traces -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric MeasureTheory HarmonicAnalysis Classification

universe u v z

section DirectSum

variable {G : Type v} [Group G] {V : Type z} [AddCommGroup V] [Module ℂ V]

private theorem exists_finite_atom_resolution (ρ : Representation ℂ G V)
    [IsNoetherian (MonoidAlgebra ℂ G) ρ.asModule]
    [IsSemisimpleModule (MonoidAlgebra ℂ G) ρ.asModule] :
    ∃ (k : ℕ) (S : Fin k → Subrepresentation ρ)
      (q : ∀ i, ρ.IntertwiningMap (S i).toRepresentation),
      (∀ i, IsAtom (S i)) ∧
        ∑ i, (S i).toSubmodule.subtype ∘ₗ (q i).toLinearMap = LinearMap.id := by
  classical
  obtain ⟨s, hind, htop, hs⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top
    (MonoidAlgebra ℂ G) ρ.asModule
  have := (WellFoundedGT.finite_of_sSupIndep hind).to_subtype
  let a := Finite.equivFin s
  let O := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  let S (i : Fin (Nat.card s)) := O.symm (a.symm i).val
  have hS : ∀ i, IsAtom (S i) := fun i =>
    (O.symm.isAtom_iff _).mpr (isSimpleModule_iff_isAtom.mp (hs _ (a.symm i).property))
  have hInd : iSupIndep S :=
    (((sSupIndep_iff s).mp hind).comp a.symm.injective).map_orderIso O.symm
  have hTop : ⨆ i, S i = ⊤ := by
    dsimp only [S]
    rw [← O.symm.map_iSup (fun i => (a.symm i).val), a.symm.iSup_comp (g := fun m : s => m.val),
      ← sSup_eq_iSup', htop, O.symm.map_top]
  let W (i : Fin (Nat.card s)) : Type z := (S i).toSubmodule
  let π (i : Fin (Nat.card s)) : Representation ℂ G (W i) := (S i).toRepresentation
  let M := Representation.directSum π
  have hSum : DirectSum.IsInternal (fun i => (S i).toSubmodule) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (FiniteCharacter.iSupIndep_toSubmodule hInd) (by
        rw [← Langlands.Subrepresentation.toSubmodule_iSup, hTop]
        rfl)
  let e : M.Equiv ρ := Representation.Equiv.mk
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i => (S i).toSubmodule) hSum) fun g => by
      refine DirectSum.linearMap_ext ℂ fun i => LinearMap.ext fun x => ?_
      change DirectSum.coeLinearMap (fun i => (S i).toSubmodule)
          (DirectSum.lmap (fun i => π i g) (DirectSum.lof ℂ _ W i x)) =
        ρ g (DirectSum.coeLinearMap (fun i => (S i).toSubmodule) (DirectSum.lof ℂ _ W i x))
      rw [DirectSum.lmap_lof, DirectSum.coeLinearMap_lof, DirectSum.coeLinearMap_lof]
      rfl
  let p (i : Fin (Nat.card s)) : M.IntertwiningMap (π i) :=
    ⟨DirectSum.component ℂ _ W i, fun _ => rfl⟩
  let q (i : Fin (Nat.card s)) : ρ.IntertwiningMap (π i) :=
    (p i).comp e.symm.toIntertwiningMap
  refine ⟨Nat.card s, S, q, hS, LinearMap.ext fun x => ?_⟩
  let y := e.symm x
  have hy : (∑ i, DirectSum.lof ℂ _ W i (y i)) = y := by
    apply DirectSum.ext
    intro i
    rw [DirectSum.sum_apply, Finset.sum_eq_single i]
    · exact DFinsupp.single_eq_same
    · intro j _ hj
      rw [DirectSum.lof_eq_of, DirectSum.of_apply, dite_eq_right hj]
    · exact fun h => (h (Finset.mem_univ i)).elim
  have he := congrArg e hy
  rw [map_sum] at he
  rw [LinearMap.sum_apply]
  change (∑ i, (q i x : V)) = x
  calc
    (∑ i, (q i x : V)) = ∑ i, e (DirectSum.lof ℂ _ W i (y i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (y i : V) = DirectSum.coeLinearMap (fun i => (S i).toSubmodule)
        (DirectSum.lof ℂ _ W i (y i))
      rw [DirectSum.coeLinearMap_lof]
    _ = x := he.trans (e.apply_symm_apply x)

end DirectSum

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CharZero E]
  (σ : E ≃ₐ[F] E) {n : ℕ}

private local instance (m : ℕ) : T2Space (GeneralLinear m E) :=
  LocalFieldTopology.generalLinear_t2Space E m
private local instance (m : ℕ) : LocallyCompactSpace (GeneralLinear m E) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace E m
private local instance (m : ℕ) : TotallyDisconnectedSpace (GeneralLinear m E) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
private local instance leviTopologicalGroup (m : ℕ) (D : BlockShape m) : IsTopologicalGroup (D.Levi E) :=
  inferInstanceAs (IsTopologicalGroup (∀ i : Fin D.length, GeneralLinear (D.size i) E))
private local instance (m : ℕ) (D : BlockShape m) : MeasurableSpace (D.Levi E) := borel _
private local instance (m : ℕ) (D : BlockShape m) : BorelSpace (D.Levi E) := ⟨rfl⟩

variable (B : BlockShape n) (S : BlockRefinement B)
  (hCB : (B.flatten S).parabolic E ≤ B.parabolic E)
  (μ : Measure (B.Levi E)) [μ.IsHaarMeasure]
  (ν : Measure ((B.flatten S).Levi E)) [ν.IsHaarMeasure]
  {f : SchwartzBruhat ((B.flatten S).Levi E)} {φ : SchwartzBruhat (B.Levi E)}

set_option maxHeartbeats 1200000 in
private theorem trace_lift_of_semisimple
    (hLift : RealizesIrreducibleLeviJacquetTrace.{u,v,z} σ B S hCB μ ν f φ)
    {V : Type z} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (B.Levi E) V)
    (hρ : IsAdmissible ρ) [IsNoetherian (MonoidAlgebra ℂ (B.Levi E)) ρ.asModule]
    [IsSemisimpleModule (MonoidAlgebra ℂ (B.Levi E)) ρ.asModule]
    (A : ρ.Equiv (ρ.comp (leviAut σ B).toMonoidHom)) (hJ : IsAdmissible (relJacquet hCB ρ)) :
    twistedDistribution μ ρ hρ A.toLinearMap φ =
      twistedDistribution ν _ hJ (relJacquetSigmaIntertwiner σ hCB A).toLinearMap f := by
  classical
  let C := B.flatten S
  let θ := leviAut σ B
  let T := CharZeroLocalField.topologicalData E
  obtain ⟨k, R, q, hAtom, hSum⟩ := exists_finite_atom_resolution ρ
  let π (i : Fin k) := (R i).toRepresentation
  let j (i : Fin k) : (π i).IntertwiningMap ρ := ⟨(R i).toSubmodule.subtype, fun _ => rfl⟩
  let jJ (i : Fin k) := relJacquetMap hCB (j i)
  let qJ (i : Fin k) := relJacquetMap hCB (q i)
  let AJ := relJacquetSigmaIntertwiner σ hCB A
  have hπ (i : Fin k) : IsAdmissible (π i) :=
    isAdmissible_of_injective (j i) Subtype.val_injective hρ
  have hπJ (i : Fin k) : IsAdmissible (relJacquet hCB (π i)) :=
    relJacquet_isAdmissible T B S hCB (hπ i)
  have hSumJ : ∑ i, (jJ i).toLinearMap ∘ₗ (qJ i).toLinearMap = LinearMap.id := by
    apply Representation.Coinvariants.hom_ext
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply]
    change (∑ i, relJacquetMk C ρ (j i (q i x))) = relJacquetMk C ρ x
    rw [← map_sum]
    exact congrArg (relJacquetMk C ρ) (by
      change (∑ i, (R i).toSubmodule.subtype ((q i).toLinearMap x)) = x
      simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] using
        LinearMap.congr_fun hSum x)
  rw [twistedDistribution_eq_sum_diagonal μ ρ hρ π hπ j q hSum,
    twistedDistribution_eq_sum_diagonal ν _ hJ (fun i => relJacquet hCB (π i)) hπJ jJ qJ hSumJ,
    LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  let D : (π i).IntertwiningMap ((π i).comp θ.toMonoidHom) :=
    ⟨(q i).toLinearMap ∘ₗ A.toLinearMap ∘ₗ (j i).toLinearMap, fun g => by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, MonoidHom.comp_apply]
      change q i (A (j i (π i g x))) = π i (θ g) (q i (A (j i x)))
      rw [(j i).isIntertwining]
      have h := LinearMap.congr_fun (A.isIntertwining' g) (j i x)
      change A (ρ g (j i x)) = ρ (θ g) (A (j i x)) at h
      rw [h, (q i).isIntertwining]⟩
  let DJ := (qJ i).toLinearMap ∘ₗ AJ.toLinearMap ∘ₗ (jJ i).toLinearMap
  have hDJ (x : (R i).toSubmodule) :
      DJ (relJacquetMk C (π i) x) = relJacquetMk C (π i) (D x) := rfl
  change twistedDistribution μ (π i) (hπ i) D.toLinearMap φ =
    twistedDistribution ν _ (hπJ i) DJ f
  have hirr : (π i).IsIrreducible :=
    FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom _ (hAtom i)
  let := hirr
  let := (CuspidalSupport.isIrreducible_comp_mulEquiv_iff (π i) θ).mpr hirr
  rcases Representation.IsIrreducible.bijective_or_eq_zero D with hD | hD
  · have heq : DJ = (relJacquetSigmaIntertwiner σ hCB (D.ofBijective hD)).toLinearMap := by
      apply Representation.Coinvariants.hom_ext
      exact LinearMap.ext hDJ
    rw [heq]
    exact hLift _ (π i) (hπ i) hirr (D.ofBijective hD) (hπJ i)
  · have heq : DJ = 0 := by
      apply Representation.Coinvariants.hom_ext
      refine LinearMap.ext fun x => ?_
      change DJ (relJacquetMk C (π i) x) = 0
      rw [hDJ, hD]
      exact map_zero (relJacquetMk C (π i))
    rw [show D.toLinearMap = 0 from congrArg Representation.IntertwiningMap.toLinearMap hD, heq]
    have h0 := twistedDistribution_smul μ (π i) (hπ i) 0 0
    have hJ0 := twistedDistribution_smul ν _ (hπJ i) 0 0
    simp only [zero_smul] at h0 hJ0
    rw [h0, hJ0, LinearMap.zero_apply, LinearMap.zero_apply]

set_option maxHeartbeats 3200000 in
/-- A relative Jacquet test equality on irreducible admissible pairs extends to all
admissible finite-length pairs. -/
theorem realizesLeviJacquetTrace_of_irreducible
    (hLift : RealizesIrreducibleLeviJacquetTrace.{u,v,z} σ B S hCB μ ν f φ) :
    RealizesLeviJacquetTrace.{u,v,z} σ hCB μ ν f φ := by
  classical
  intro W _ _ ρ hρ hfin A
  let G := B.Levi E
  let C := B.flatten S
  let θ := leviAut σ B
  let T := CharZeroLocalField.topologicalData E
  let D := SmoothRep.of ρ hρ.1
  have hJ : IsAdmissible (relJacquet hCB ρ) := relJacquet_isAdmissible T B S hCB hρ
  refine ⟨hJ, relJacquet_finiteLength T B S hCB hρ.1 hfin, ?_⟩
  have hcofinal (U : OpenSubgroup G) :
      ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ K ≤ U := by
    obtain ⟨K, hKU, hK, _⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G ∅ U
    exact ⟨K, hK, hKU⟩
  have hNoeth := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).1
  let O := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  have hWF : WellFounded (fun R P : Subrepresentation ρ => P < R) :=
    O.dual.toOrderEmbedding.wellFounded hNoeth.wf
  have hQ (R : Subrepresentation ρ) :
      ∀ (Q : SmoothRep.{0,v,z} ℂ G) (hQadm : Q.IsAdmissible)
        (p : ρ.IntertwiningMap Q.representation),
        Function.Surjective p → p.ker = R →
        ∀ (AQ : Q.representation.Equiv (Q.representation.comp θ.toMonoidHom))
          (hQJ : IsAdmissible (relJacquet hCB Q.representation)),
          twistedDistribution μ Q.representation hQadm AQ.toLinearMap φ =
            twistedDistribution ν _ hQJ (relJacquetSigmaIntertwiner σ hCB AQ).toLinearMap f := by
    induction R using hWF.induction with
    | h R ih =>
      intro Q hQadm p hp hker AQ hQJ
      cases subsingleton_or_nontrivial Q with
      | inl hSub =>
        have hAQ : AQ.toLinearMap = 0 := LinearMap.ext fun x => hSub.elim _ _
        have hAQJ : (relJacquetSigmaIntertwiner σ hCB AQ).toLinearMap = 0 := by
          apply Representation.Coinvariants.hom_ext
          refine LinearMap.ext fun x => ?_
          change relJacquetMk C Q.representation (AQ x) = 0
          rw [show AQ x = 0 from hSub.elim _ _, map_zero]
        rw [hAQ, hAQJ]
        have h0 := twistedDistribution_smul μ Q.representation hQadm 0 0
        have hJ0 := twistedDistribution_smul ν _ hQJ 0 0
        simp only [zero_smul] at h0 hJ0
        rw [h0, hJ0, LinearMap.zero_apply, LinearMap.zero_apply]
      | inr hNontrivial =>
        have hQfin : Q.HasFiniteLength := hfin.of_surjective
          (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ p) hp
        let := (isFiniteLength_iff_isNoetherian_isArtinian.mp hQfin).2
        let U := socle Q.representation
        let X := Q.subrepresentation U
        let Y := Q.quotient U
        let j : X.representation.IntertwiningMap Q.representation := SmoothRep.hom (Q.subtype U)
        let q : Q.representation.IntertwiningMap Y.representation := SmoothRep.hom (Q.mkQ U)
        have hj := Q.subtype_injective U
        have hq := Q.mkQ_surjective U
        have hseq : LinearMap.range j.toLinearMap = LinearMap.ker q.toLinearMap := by
          change LinearMap.range U.toSubmodule.subtype = LinearMap.ker U.toSubmodule.mkQ
          rw [Submodule.range_subtype, Submodule.ker_mkQ]
        obtain ⟨hX, hY⟩ :=
          (isAdmissible_iff_of_shortExact hcofinal j q hj hq hseq Q.isSmooth).mp hQadm
        have hU := map_socle_eq θ AQ
        let AX := subrepresentationTwistingEquiv θ U AQ hU
        let AY := quotientTwistingEquiv θ U AQ hU
        let jJ := relJacquetMap hCB j
        let qJ := relJacquetMap hCB q
        obtain ⟨hjJ, hseqJ, hqJ⟩ := relJacquet_map_exact T B S hCB j q Q.isSmooth hj hq hseq
        have hXJ : IsAdmissible (relJacquet hCB X.representation) :=
          relJacquet_isAdmissible T B S hCB hX
        have hYJ : IsAdmissible (relJacquet hCB Y.representation) :=
          relJacquet_isAdmissible T B S hCB hY
        rw [twistedDistribution_shortExact μ hX hQadm hY j q hj hq hseq
          AX.toLinearMap AQ.toLinearMap AY.toLinearMap rfl rfl]
        rw [@twistedDistribution_shortExact ((B.flatten S).Levi E) _
          (inferInstanceAs (TopologicalSpace ((B.flatten S).Levi E)))
          (leviTopologicalGroup n (B.flatten S)) _ _ _ _ _ ν _ _
          _ _ _ _ _ _ _ _ _ _ _ _ hXJ hQJ hYJ jJ qJ hjJ hqJ hseqJ
          (relJacquetSigmaIntertwiner σ hCB AX).toLinearMap
          (relJacquetSigmaIntertwiner σ hCB AQ).toLinearMap
          (relJacquetSigmaIntertwiner σ hCB AY).toLinearMap
          (Representation.Coinvariants.hom_ext rfl) (Representation.Coinvariants.hom_ext rfl),
          LinearMap.add_apply, LinearMap.add_apply]
        congr 1
        · have hXfin : X.HasFiniteLength := hQfin.of_injective
            (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ j) hj
          let := (isFiniteLength_iff_isNoetherian_isArtinian.mp hXfin).1
          let : IsSemisimpleModule (MonoidAlgebra ℂ G) X.representation.asModule :=
            isSemisimpleModule_socle Q.representation
          exact trace_lift_of_semisimple σ B S hCB μ ν hLift X.representation hX AX hXJ
        · let p' := q.comp p
          have hlt : R < p'.ker := by
            rw [← hker]
            refine lt_of_le_of_ne (fun x hx => ?_) (fun heq => ?_)
            · change p x = 0 at hx
              change q (p x) = 0
              rw [hx, map_zero]
            · have hUne : U.toSubmodule ≠ ⊥ := fun h =>
                socle_ne_bot_of_artinian (ρ := Q.representation)
                  (Subrepresentation.toSubmodule_injective h)
              obtain ⟨y, hy, hyne⟩ := U.toSubmodule.ne_bot_iff.mp hUne
              obtain ⟨x, hx⟩ := hp y
              have hxp : x ∈ p'.ker := by
                change U.toSubmodule.mkQ (p x) = 0
                rw [hx]
                exact (Submodule.Quotient.mk_eq_zero (p := U.toSubmodule)).mpr hy
              have hx0 : p x = 0 := show x ∈ p.ker from heq ▸ hxp
              exact hyne (hx.symm.trans hx0)
          exact ih p'.ker hlt Y hY p' (hq.comp hp) rfl AY hYJ
  exact hQ _ D hρ (Representation.IntertwiningMap.id ρ) Function.surjective_id rfl A hJ

end Langlands.BaseChange.TwistedLeviPaleyWiener
