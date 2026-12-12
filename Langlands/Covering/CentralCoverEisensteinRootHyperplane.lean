import Langlands.Covering.CentralCoverStandardEisensteinRootHyperplane
import Langlands.Covering.CentralCoverIntertwiningRootHyperplane
import Langlands.Covering.CentralCoverEisensteinCuspidalRows
import Langlands.Global.AdelicEisensteinStandardizationReduction

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Analysis.Meromorphic Langlands.Automorphic.GroupSchemeFunctions

universe u v

attribute [local instance] StandardParabolicFamily.affineM StandardParabolicFamily.finiteTypeM
  StandardParabolicFamily.affineP StandardParabolicFamily.affineU StandardParabolicFamily.closedU
  StandardParabolicFamily.isClosedImmersion_p

/-- A product of selected factors divides a power of the full product, with an entire
complement even when several selected factors are identified with the same factor. -/
private theorem exists_product_complement {Index CoIndex : Type*} {n : ℕ} (T : Finset CoIndex)
    (P : Index → (Fin n → ℂ) → ℂ) (Q : CoIndex → (Fin n → ℂ) → ℂ)
    (hQ : ∀ b : CoIndex, Differentiable ℂ (Q b)) (S : Finset Index)
    (hS : ∀ a ∈ S, ∃ b ∈ T, P a = Q b) :
    ∃ q : (Fin n → ℂ) → ℂ, Differentiable ℂ q ∧ ∀ s,
      q s * (∏ a ∈ S, P a s) = (∏ b ∈ T, Q b s) ^ S.card := by
  classical
  have hProd (U : Finset CoIndex) : Differentiable ℂ (fun s => ∏ b ∈ U, Q b s) := by
    induction U using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using differentiable_const (1 : ℂ)
    | insert b U hb hU =>
      simp only [Finset.prod_insert hb]
      exact (hQ b).mul hU
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, differentiable_const _, by simp⟩
  | insert a S ha ih =>
    obtain ⟨q, hq, hqe⟩ := ih (fun i hi => hS i (Finset.mem_insert_of_mem hi))
    obtain ⟨b, hb, hab⟩ := hS a (Finset.mem_insert_self a S)
    refine ⟨fun s => q s * ∏ x ∈ T.erase b, Q x s,
      hq.mul (hProd _), fun s => ?_⟩
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    calc
      _ = (q s * ∏ x ∈ S, P x s) * ((∏ x ∈ T.erase b, Q x s) * P a s) := by ring
      _ = _ := by rw [hqe, hab, Finset.prod_erase_mul _ _ hb]

set_option maxHeartbeats 15000000 in
/-- The uniform root products for standard Eisenstein series transport through a change
of parabolic presentation and a finite change of the Iwasawa compact subgroup. -/
theorem coverEisensteinRootHyperplaneContinuation : CoverEisensteinRootHyperplaneContinuationStatement.{u, v} := by
  intro F _ _ G P M U A _ _ _ p _ iU l a r _ instW _ hA hT hG hU E _ _ _ π σ jU hπ hσ hjU
    K hK N d rho hsmooth hcalc φ hKmax hrho hφ
  classical
  have := hG.smooth
  obtain ⟨N', rho', hN', hrho', hTransfer⟩ :=
    exists_positiveMatrixEmbedding_transfer_coverAutomorphy rho π hsmooth hcalc hrho
  have hφ' := hTransfer _ _ _ hφ
  let fam := r.standardFamily hG
  let I := r.standardIndex hG
  let rI := fam.rootPresentation I
  let hAI := (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
  let hTstd := fam.maximalSplit.isSplitSubtorus.1
  let Wstd : Fintype (relativeWeylGroup fam.i) := @Fintype.ofFinite _
    (hG.finite_relativeWeylGroup _ fam.maximalSplit)
  let : Fintype (relativeWeylGroup fam.i) := Wstd
  have hWstd : Wstd = instW := Subsingleton.elim _ _
  let : Mono fam.i.hom.hom.left := fam.maximalSplit.isSplitSubtorus.mono
  let : ∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left :=
    fun J => (fam.rootPresentation J).mono_groupHom_f
  obtain ⟨lifts⟩ := nonempty_coverStandardRadicalLifts fam hπ hσ
  let jI := lifts.representedRadicalLift I
  have hjI := lifts.isLift_representedRadicalLift I
  have hpI := (fam.isCompatible I).parabolic.isClosedSubgroup
  have hp := r.isCompatible.parabolic.isClosedSubgroup
  have hpRange : SubgroupFunctor.range (fam.p I) = SubgroupFunctor.range p :=
    (fam.isCompatible I).parabolic_eq.trans r.isCompatible.parabolic_eq.symm
  let eP := hpI.sourceIsoOfRangeEq hp hpRange
  have heP : eP.hom ≫ p = fam.p I := hpI.sourceIsoOfRangeEq_hom_comp hp hpRange
  let iota := parameterRestrictIsoEquiv eP
  have hUR : SubgroupFunctor.range (fam.iU I ≫ fam.p I) = SubgroupFunctor.range (iU ≫ p) :=
    (range_comp_unipotentRadical_eq_of_iso eP heP hU.1 (fam.isUnipotentRadical I).1).symm
  have hMR : SubgroupFunctor.range (fam.l I ≫ fam.p I) = SubgroupFunctor.range (l ≫ p) :=
    (fam.isCompatible I).levi_eq.trans r.isCompatible.levi_eq.symm
  let : LocallyOfFiniteType (fam.U I).X.hom :=
    (show IsClosedSubgroup (fam.iU I ≫ fam.p I) from fam.closedU I).locallyOfFiniteType
  have hSub : parabolicCoverSubgroup σ (fam.iU I) (fam.l I) jI ≤ parabolicCoverSubgroup σ iU l jU := by
    have hle : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU I ≫ fam.p I)) ≤
        parabolicUnipotentImage F p iU := by rw [hUR]; exact le_rfl
    have heq := unipotentLift_eq_of_le hπ (fam.iU I ≫ fam.p I) (fam.isUnipotentRadical I).1.isUnipotent
      hle hjI.lift hjU.lift
    apply sup_le
    · rintro _ ⟨x, rfl⟩
      change lifts.representedRadicalLift I x ∈ _
      rw [heq]
      exact Subgroup.mem_sup_left ⟨_, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      change x.val ∈ rationalImage F (fam.l I ≫ fam.p I) at hx
      rw [rationalImage_eq_of_range_eq _ _ hMR] at hx
      exact Subgroup.mem_sup_right ⟨x, hx, rfl⟩
  let B : StandardIndex F G fam.i fam.ν := ⟨∅, empty_subset _⟩
  obtain ⟨K₀, hK₀, hInf⟩ := iwasawaWithInfiniteCompact F G (fam.P B) (fam.p B) hG
    (fam.isCompatible B).parabolic (K.comap (ofInfinite F G).toMonoidHom) hKmax.isMaximalCompact_comap_ofInfinite
  let hKs := fam.isIwasawaCompact_of_minimal hK₀.isIwasawaCompact
  have hK₀max := hK₀.1
  have hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K₀ := hKs (fam.indexOfSimpleRoots ∅)
  have hInf' : K.map (infinite F G).toMonoidHom = K₀.map (infinite F G).toMonoidHom := by
    rw [← hKmax.comap_ofInfinite_eq_map_infinite, ← hK₀max.comap_ofInfinite_eq_map_infinite, hInf]
  let hK₀p := (hKs I).of_range_eq hpRange
  obtain ⟨S, cut, hcut, hTwist⟩ := coverEisensteinFiniteCompactCutoffs F G P M U p iU l K K₀ hK hK₀p
    hKmax hK₀max hInf' E π σ jU hπ hσ hjU rho' hsmooth hcalc φ hφ'
  have hcutStd (v : S) : IsCoverAutomorphicFunctionOn hsmooth hcalc π
      (parabolicCoverSubgroup σ (fam.iU I) (fam.l I) jI) (K₀.comap (ofInfinite F G).toMonoidHom) rho' (cut v) :=
    ⟨fun x hx => (hcut v v.2).1 x (hSub hx), (hcut v v.2).2⟩
  choose EPv DPv hMer hAgree hClear using fun v : S =>
    coverStandardEisensteinRootHyperplane fam hKs hKmin lifts hπ hσ rho' hN' hsmooth hcalc I
      hK₀max hrho' (cut v) (hcutStd v)
  choose Ra hRa using hAgree
  choose Rc hRc using fun v : S => exists_regular_summable_parameterTwist r hA hT hG hU hπ hσ hjU hK₀p rho'
    (hcut v v.2).1 (hcut v v.2).2.2.2.2
  have hReg (R : ℝ) (lam : ComplexCharacterParameter F P) (hlam : r.IsRegularParameter hA hT R lam) :
      rI.IsRegularParameter hAI hTstd R (iota lam) := by
    have h := (eisensteinRegularityParabolicTransport F G P M (fam.P I) (fam.M I) r.data.T A (fam.A I)
      r.data.i r.data.ν r.data.J r.data.f (fam.f I) p l a (fam.p I) (fam.l I) (fam.a I)
      r.isCompatible (fam.isCompatible I) hA hAI hT hG eP.hom heP R lam).mpr hlam
    change @ParabolicRootPresentation.IsRegularParameter F _ _ _ G _ _ _ _ _ rI _ Wstd _
      hAI hTstd R (parameterRestrict eP.hom lam)
    rw [hWstd]
    exact h
  have hRoot (β₀) (hβ₀ : β₀ ∈ rI.unipotentRoots) :
      ∃ β ∈ r.unipotentRoots, ∀ lam, rI.rootFunctional hAI hTstd β₀ (iota lam) = r.rootFunctional hA hT β lam := by
    obtain ⟨hβ, χ, hχ, rfl⟩ := hβ₀
    refine ⟨r.data.f ≫ χ, ⟨fun h0 => hβ ((rI.restrict_positiveRoot_eq_zero_iff hχ).mpr
      ((r.restrict_positiveRoot_eq_zero_iff hχ).mp h0)), χ, hχ, rfl⟩, fun lam => ?_⟩
    change (@ParabolicRootPresentation.rootFunctional F _ G _ _ _ _ _ _ _ rI _ Wstd _
      hAI hTstd (fam.f I ≫ χ)) (parameterRestrict eP.hom lam) = _
    rw [hWstd]
    exact rootFunctional_parameterRestrict_eq_of_comp_eq r.isCompatible (fam.isCompatible I) hA
      hAI hT hG eP.hom heP χ lam
  let X := ComplexCharacterParameter F P
  let weight (v : RealCharacterDual F P) (lam : X) := Complex.exp (complexParameterPairing F P lam v)
  have hWeight (v : RealCharacterDual F P) : IsEntireInCoordinates (weight v) := fun _ e =>
    (((complexParameterPairingAt P v).comp e.toLinearMap).toContinuousLinearMap.differentiable).cexp
  let EP (lam : X) (g : E) := ∑ v : S, weight v.val lam * EPv v (iota lam) g
  let DP : Set X := ⋂ v : S, iota ⁻¹' DPv v
  have hDP : IsOpenDenseInCoordinates DP := isOpenDenseInCoordinates_iInter_of_finite fun v =>
    (hMer v 1).isOpenDenseInCoordinates.preimage_linearEquiv iota
  let : FiniteDimensional ℂ X := by
    let := (r.rationalCharacters_free_finite hG).2
    exact Module.Finite.base_change ℤ ℂ _
  let R := ∑ v : S, (|Ra v| + |Rc v|)
  have hR (v : S) : |Ra v| + |Rc v| ≤ R :=
    Finset.single_le_sum (f := fun t : S => |Ra t| + |Rc t|)
      (fun t _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ v)
  have hRaR (v : S) : Ra v ≤ R := (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hR v))
  have hRcR (v : S) : Rc v ≤ R := (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (hR v))
  refine ⟨EP, DP, fun g => ?_, ⟨R, fun lam hlam => ?_⟩, fun n e s₀ => ?_⟩
  · apply isMeromorphicInCoordinatesOn_sum' Finset.univ hDP
    intro v _
    exact ((isMeromorphicInCoordinatesOn_univ (hWeight v.val)).mul ((hMer v g).comp_linearEquiv iota)).mono' hDP
      (fun x hx => ⟨mem_univ _, mem_iInter.mp hx v⟩)
  · funext g
    have heq := coverEisensteinSeries_eq_finset_sum_of_twist S (fun v => weight v lam) φ cut lam hK hK₀p
      (hTwist lam) g (fun v hv => hRc ⟨v, hv⟩ lam (hlam.mono r hA hT (hRcR ⟨v, hv⟩)) g)
    rw [← Finset.sum_coe_sort S] at heq
    rw [heq]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hRa v _ (hReg _ _ (hlam.mono r hA hT (hRaR v))),
      coverEisensteinSeries_restrict_range (π := π) (σ := σ) hK₀p (cut v) (hKs I) eP.hom heP hpRange lam]
    rfl
  · let es := e.trans iota
    choose Sv mv Wv hSv hWv hsWv hv using fun v : S => hClear v n es s₀
    let W := ⋂ v : S, Wv v
    let T := (r.finite_unipotentRoots hT).toFinset
    let Q (β : characterLattice A) (s : Fin n → ℂ) := r.rootFunctional hA hT β (e s - e s₀)
    let P₀ (β : characterLattice (fam.A I)) (s : Fin n → ℂ) := rI.rootFunctional hAI hTstd β (es s - es s₀)
    have hQ (β : characterLattice A) : Differentiable ℂ (Q β) :=
      differentiable_linearForm_sub (r.rootFunctional hA hT β) e s₀
    have hFactors (v : S) (α : characterLattice (fam.A I)) (hα : α ∈ Sv v) : ∃ β ∈ T, P₀ α = Q β := by
      obtain ⟨β, hβ, heq⟩ := hRoot α (hSv v hα)
      refine ⟨β, (r.finite_unipotentRoots hT).mem_toFinset.mpr hβ, funext fun s => ?_⟩
      change rI.rootFunctional hAI hTstd α (iota (e s) - iota (e s₀)) = Q β s
      have hs : iota (e s - e s₀) = iota (e s) - iota (e s₀) := iota.toLinearMap.map_sub (e s) (e s₀)
      rw [← hs, heq]
    choose q hq hqe using fun v : S => exists_product_complement T P₀ Q hQ (Sv v) (hFactors v)
    let k (v : S) := (Sv v).card * mv v
    let ksum := ∑ v : S, k v
    have hkle (v : S) : k v ≤ ksum :=
      Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    let mainProduct (s : Fin n → ℂ) := ∏ β ∈ T, Q β s
    let complement (v : S) (s : Fin n → ℂ) := q v s ^ mv v * mainProduct s ^ (ksum - k v)
    have hcd (v : S) : Differentiable ℂ (complement v) :=
      ((hq v).pow _).mul ((differentiable_prod_linearForm_sub T (r.rootFunctional hA hT) e s₀).pow _)
    have hmul (v : S) (s : Fin n → ℂ) :
        complement v s * (∏ α ∈ Sv v, P₀ α s) ^ mv v = mainProduct s ^ ksum := by
      calc
        _ = (q v s * ∏ α ∈ Sv v, P₀ α s) ^ mv v * mainProduct s ^ (ksum - k v) := by
          rw [mul_pow]; unfold complement; ring
        _ = _ := by
          rw [hqe v s, ← pow_mul]
          change mainProduct s ^ k v * mainProduct s ^ (ksum - k v) = _
          rw [← pow_add, Nat.add_sub_of_le (hkle v)]
    refine ⟨T, ksum, W, fun β hβ => (r.finite_unipotentRoots hT).mem_toFinset.mp hβ, isOpen_iInter_of_finite hWv,
      mem_iInter.mpr hsWv, fun g => ?_⟩
    choose b hb hbeq using fun v : S => hv v g
    refine ⟨fun s => ∑ v : S, weight v.val (e s) * (complement v s * b v s), ?_, fun s hs hD => ?_⟩
    · exact DifferentiableOn.fun_sum fun v _ => (hWeight v.val n e).differentiableOn.mul
        ((hcd v).differentiableOn.mul ((hb v).mono (iInter_subset _ v)))
    · change ∑ v : S, weight v.val (e s) * (complement v s * b v s) =
        mainProduct s ^ ksum * ∑ v : S, weight v.val (e s) * EPv v (iota (e s)) g
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hbv : b v s = (∏ α ∈ Sv v, P₀ α s) ^ mv v * EPv v (iota (e s)) g :=
        hbeq v s (mem_iInter.mp hs v) (mem_iInter.mp hD v)
      rw [hbv, ← mul_assoc (complement v s), hmul]
      ring

/-- The Eisenstein-series assertion of Bernstein–Lapid, Theorem 2.3 (6), on finite central coverings. -/
theorem coverEisensteinRootHyperplane : CoverEisensteinRootHyperplaneStatement.{u, v} :=
  coverEisensteinRootHyperplane_of_continuation coverEisensteinRootHyperplaneContinuation

end Langlands.Covering.CentralCover
