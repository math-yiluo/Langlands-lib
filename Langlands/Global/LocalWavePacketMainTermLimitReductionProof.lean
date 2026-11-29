import Langlands.Global.LocalWavePacketMainTermLimitReduction
import Langlands.Global.LocalWavePacketMainTermPointwise
import Langlands.Global.LocalWavePacketMainTermSmooth
import Langlands.Global.LocalWavePacketMainTermIntegral
import Langlands.Global.AdelicStandardWeylSteps
import Langlands.GroupScheme.Rational.RelativeCentralDirectionsProof

/-! # Reduction of Lapid's integrated main-term limit

Chamber parametrization and wall compatibility turn the main terms into the
integrated chamber kernels of Lapid's Lemma 8. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter TensorProduct
open scoped CategoryTheory.MonObj TensorProduct RealInnerProductSpace Topology ContDiff Classical

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces Langlands.GMFamily MainTermEuclidean

private theorem exists_chamberIndexEquiv {I E : Type*} {W : I → Type*}
    (Q : (s : I) → W s → E) (C : Set E) (hmem : ∀ s t, Q s t ∈ C)
    (hbase : ∀ s s' t t', Q s t = Q s' t' → s = s')
    (hfiber : ∀ s, Function.Injective (Q s))
    (hcover : ∀ q ∈ C, ∃ s t, Q s t = q) :
    ∃ e : (Σ s, W s) ≃ C, ∀ s t, (e ⟨s, t⟩ : E) = Q s t := by
  let f (p : Σ s, W s) : C := ⟨Q p.1 p.2, hmem p.1 p.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ he
    have he' := congrArg Subtype.val he
    have hs : s = s' := hbase s s' t t' he'
    subst s'
    rw [show t = t' from hfiber s he']
  have hsurj : Function.Surjective f := by
    rintro ⟨q, hq⟩
    obtain ⟨s, t, ht⟩ := hcover q hq
    exact ⟨⟨s, t⟩, Subtype.ext ht⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun _ _ => rfl⟩

private theorem sum_reindex_chambers {I W Q M : Type*} {U V : I → Type*}
    [Fintype I] [Fintype W] [Fintype Q] [∀ i, Fintype (U i)] [∀ i, Fintype (V i)]
    [AddCommMonoid M]
    (eC : (Σ i, U i) ≃ Q) (eW : (i : I) → U i → W ≃ V i)
    (f : (i : I) → U i → V i → M) :
    (∑ i, ∑ u, ∑ v, f i u v) =
      ∑ w, ∑ q, f (eC.symm q).1 (eC.symm q).2 (eW _ (eC.symm q).2 w) := by
  calc
    _ = ∑ i, ∑ u, ∑ w, f i u (eW i u w) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
      exact (Fintype.sum_equiv (eW i u) _ _ fun _ => rfl).symm
    _ = ∑ w, ∑ i, ∑ u, f i u (eW i u w) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Fintype.sum_sigma']
      exact (Fintype.sum_equiv eC.symm _ _ fun _ => rfl).symm

private theorem exists_pos_le_on_finset {I : Type*} (I₀ : Finset I) (f : I → ℝ)
    (hf : ∀ i ∈ I₀, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ I₀, ε ≤ f i := by
  by_cases hI : I₀.Nonempty
  · obtain ⟨i, hi, hle⟩ := Finset.exists_min_image I₀ f hI
    exact ⟨f i, hf i hi, hle⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
    exact ⟨1, zero_lt_one, by simp⟩

set_option maxHeartbeats 5000000 in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.unusedVariables false in
/-- The chamber and pairing relations imply the limit of the integrated main terms. -/
theorem wavePacketMainTermLimitReduction : WavePacketMainTermLimitReductionStatement := by
  classical
  intro hCh hFamily
  intro F _ _ G _ _ _ T i _ ν hG hi hν K hKmax hK D N d rho hsmooth hcalc hrho
  intro π hπ μM hμM nS eS βS hβS m cd hcd hcdSpan J J' π' hπ' μM' _ hμM'
  intro n n' e e' β' hβ'c hβ'cs hβ' k q v b c Sx E DE hv hb hSx hc hDE hE hEeq
  intro k' q' v' b' c' Sx' E' DE' hv' hb' hSx' hc' hDE' hE' hEeq'
  intro Ω _ w cw hcw hwinj hwsurj mψ ψ coeff DM hψ hDM hcoeff hcoeffEq
  intro ΩS _ wS cwS hcwS hwSinj hwSsurj mS ψS coeffS DMS hψS hDMS hcoeffS hcoeffSEq
  intro ΩS' _ wS' cwS' hcwS' hwSinj' hwSsurj' mS' ψS' coeffS' DMS' hψS' hDMS' hcoeffS' hcoeffSEq'
  intro n₁ n₁' ν₁ ν₁' A A' hA hA' hAcd hAcd' v₀ hv₀ Λ denom mainTerm I
  clear hDE hE hEeq hDE' hE' hEeq' E DE E' DE'
  let Index := ArthurTruncation.StandardIndex hG hi ν
  let l (S : Index) := Standard.leviToParabolic i ν S.roots
  let p (S : Index) := Standard.parabolicHom i ν S.roots
  let RP (S : Index) := RealCharacterParameter F (Standard.parabolicScheme i ν S.roots)
  let σc (S : Index) (t : ΩS S) := weylParameter (l J) (cwS S t) (π S)
  let σc' (S : Index) (t' : ΩS' S) := weylParameter (l J') (cwS' S t') (π S)
  let σwc (tw : Ω) := weylParameter (l J) (cw tw) π'
  have hsub (S : Index) : S.roots ⊆ simpleRelativeRoots i ν :=
    fun _ h => (mem_simpleFinset hG hi).mp ((Finset.mem_powerset.mp S.2) h)
  have hLevi (S : Index) : IsRationalLeviSubgroup (l S) :=
    (Standard.parabolicStructure i ν hG hi hν S.roots (hsub S)).2.1
  obtain ⟨eW, heW⟩ : ∃ eW : (S : Index) → ΩS S → Ω ≃ ΩS' S,
      ∀ S t tw, (σc' S (eW S t tw)).comp (σwc tw) = σc S t := by
    have h (S : Index) (t : ΩS S) := exists_equiv_weylParameter_comp_eq
      (hLevi J) (hLevi J') (hLevi S) (hπ J) hπ' (hπ S)
      w cw hcw hwinj hwsurj (wS' S) (cwS' S) (hcwS' S) (hwSinj' S) (hwSsurj' S)
      (show σc S t ∈ weylParameterSet (p J) (l J) (p S) (l S) (π S) from
        ⟨wS S t, cwS S t, hcwS S t, rfl⟩)
    choose eW heW using h
    exact ⟨eW, heW⟩
  by_cases hΩ : Nonempty Ω
  swap
  · let : IsEmpty Ω := not_nonempty_iff.mp hΩ
    have hmain (j : Fin k) (j' : Fin k') (H : V T) (lam : ComplexCharacterParameter F _)
        (lam' : ComplexCharacterParameter F _) : mainTerm j j' H lam lam' = 0 := by
      unfold mainTerm
      apply Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun t _ => ?_
      let : IsEmpty (ΩS' S) := ⟨fun t' => isEmptyElim ((eW S t).symm t')⟩
      exact Fintype.sum_empty _
    simpa only [I, hmain, mul_zero, Finset.sum_const_zero, integral_zero, Fintype.sum_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  choose σw hσw using fun tw => (hcw tw).exists_realWeylParameter_linearEquiv
    (hLevi J) (hLevi J') (hπ J) hπ'
  have hn : n' = n := by
    let tw := Classical.choice hΩ
    simpa only [Module.finrank_fin_fun] using ((e'.trans (σw tw).symm).trans e.symm).finrank_eq
  subst n'
  choose σ hσ using fun S t => (hcwS S t).exists_realWeylParameter_linearEquiv
    (hLevi J) (hLevi S) (hπ J) (hπ S)
  let σr (S : Index) (t : ΩS S) := realWeylParameter (l J) (cwS S t) (π S)
  have hσr (S : Index) (t : ΩS S) : ∃
      (u : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
      (cu : Standard.leviScheme i ν S.roots ⟶ Standard.leviScheme i ν J.roots),
      IsWeylConjugation (p J) (l J) (p S) (l S) u cu ∧
        realWeylParameter (l J) cu (π S) = σr S t := ⟨wS S t, cwS S t, hcwS S t, rfl⟩
  let : Finite (relativeWeylGroup i) := ArthurRelative.finite_relativeWeylGroup hG hi
  obtain ⟨eV, heV⟩ := exists_weylInvariant_euclidean i hi.isSplitSubtorus.1
  let V₀ := EuclideanSpace ℝ (Fin (Module.finrank ℝ (V T)))
  let R : Finset V₀ := ((ArthurRelative.finite_relativeRoots hG hi).image (rootVectorIn eV)).toFinset
  have hRoots : (R : Set V₀) = rootVectorIn eV '' relativeRoots i := Set.Finite.coe_toFinset _
  have hChAll := hCh F G T i ν hG hi hν D π hπ V₀ eV heV R hRoots
  obtain ⟨hR, hCoroot, hChAll⟩ := hChAll
  obtain ⟨ha, hrealize, hregular, hsame, hpoint, hcover, hbase, hfiber, hsimple, hsimpleInj,
    hwall, horthogonal⟩ := hChAll J
  let a := standardChamberSpace eV J.roots
  choose H hH using fun (S : Index) (t : ΩS S) => hpoint S (σr S t) (hσr S t)
  let ch (S : Index) (t : ΩS S) := posSet R (H S t)
  have hch (S : Index) (t : ΩS S) : ch S t ∈ parabolics R a :=
    mem_parabolics_iff.mpr ⟨H S t, hregular S (σr S t) (hσr S t) _ (hH S t), rfl⟩
  obtain ⟨eC, heC⟩ := exists_chamberIndexEquiv ch (↑(parabolics R a)) hch
    (fun S S' t t' heq => hbase S S' (σr S t) (hσr S t) (σr S' t') (hσr S' t')
      _ _ (hH S t) (hH S' t') heq)
    (fun S t t' heq => hwSinj S (weylParameter_eq_of_realWeylParameter_eq
      (hfiber S (σr S t) (hσr S t) (σr S t') (hσr S t') _ _ (hH S t) (hH S t') heq)))
    (by
      intro Q hQ
      obtain ⟨h, hh, rfl⟩ := mem_parabolics_iff.mp hQ
      obtain ⟨S, ρ, ⟨u, cu, hcu, hρ⟩, hρh⟩ := hcover h hh
      obtain ⟨t, ht⟩ := hwSsurj S _ ⟨u, cu, hcu, rfl⟩
      have hρt : σr S t = ρ := (realWeylParameter_eq_of_weylParameter_eq ht).trans hρ
      refine ⟨S, t, hsame S (σr S t) (hσr S t) _ _ (hH S t) ?_⟩
      rwa [hρt])
  have hchInv (Q : ↥(parabolics R a)) :
      ch (eC.symm Q).1 (eC.symm Q).2 = (Q : Finset V₀) := by
    rw [← heC, Sigma.eta, Equiv.apply_symm_apply]
  have hι := bijective_chamberParamLinear_standard i ν eV hG hi hν D (hsub J)
  let Ψ := e.trans (chamberParamEquiv i ν eV J.roots hι)
  let B (tw : Ω) := (e.trans (σw tw)).trans e'.symm
  let z (r : Fin m) := eV (cd r)
  have hcdMem (r : Fin m) : cd r ∈ relativeCentralDirections i :=
    hcdSpan ▸ Submodule.subset_span (Set.mem_range_self r)
  have hzMem (r : Fin m) : z r ∈ centralSpace R :=
    (mem_centralSpace_iff i eV hRoots _).mpr (by simpa [z] using hcdMem r)
  have hz : Submodule.span ℝ (Set.range z) = centralSpace R := by
    have hMap : (relativeCentralDirections i).map eV.toLinearMap = centralSpace R := by
      ext x
      rw [Submodule.mem_map_equiv, mem_centralSpace_iff i eV hRoots]
    rw [← hMap, ← hcdSpan, Submodule.map_span, ← Set.range_comp]
    rfl
  have hm := finrank_centralSpace i eV hRoots cd hcd hcdSpan
  have hfix (r : Fin m) (u : relativeWeylGroup i) : relativeWeylRealAction i u (cd r) = cd r :=
    (relativeCentralDirections.2 F G hG T i hi).2.2.2.2.2.1 u _ (hcdMem r)
  have hpair (S : Index) (t : ΩS S) (y : RP J) (r : Fin m) :
      pair T (restrictToTorus F i ν S.roots (σ S t y)) (cd r) =
        pair T (restrictToTorus F i ν J.roots y) (cd r) := by
    obtain ⟨u, hu⟩ := hrealize S (σr S t) (hσr S t)
    change pair T (restrictToTorus F i ν S.roots ((σ S t).toLinearMap y)) (cd r) = _
    rw [hσ S t]
    exact pair_restrictToTorus_of_weyl i ν (σr S t) u hu (hfix r u) y
  have hpairW (tw : Ω) (y : RP J) (r : Fin m) :
      pair T (restrictToTorus F i ν J'.roots (σw tw y)) (cd r) =
        pair T (restrictToTorus F i ν J.roots y) (cd r) := by
    let ρ := realWeylParameter (l J) (cw tw) (π J')
    have hρ : realWeylParameter (l J) (cw tw) π' = ρ :=
      realWeylParameter_eq_of_weylParameter_eq
        (weylParameter_retraction_eq (l J) (cw tw) (hLevi J') hπ' (hπ J'))
    obtain ⟨uw, huw⟩ := hrealize J' ρ ⟨w tw, cw tw, hcw tw, rfl⟩
    change pair T (restrictToTorus F i ν J'.roots ((σw tw).toLinearMap y)) (cd r) = _
    rw [hσw tw, hρ]
    exact pair_restrictToTorus_of_weyl i ν ρ uw huw (hfix r uw) y
  have hza (r : Fin m) : z r ∈ a := centralSpace_le_of_isLeviSpace ha (hzMem r)
  have hcoord (x : Fin n → ℝ) (r : Fin m) :
      ⟪(Ψ x : V₀), z r⟫ = pair T (restrictToTorus F i ν J.roots (e x)) (cd r) := by
    change ⟪chamberParamEquiv i ν eV J.roots hι (e x), (⟨z r, hza r⟩ : a)⟫ = _
    rw [inner_chamberParamEquiv, chamberParamLinear_apply]
    simp [z]
  have hx (u : Fin n₁ → ℝ) (v : Fin m → ℝ) (r : Fin m) :
      ⟪(Ψ (A (u, v)) : V₀), z r⟫ = v r :=
    (hcoord _ _).trans (hAcd u v r)
  have hB (tw : Ω) (x : Fin n → ℝ) : e' (B tw x) = σw tw (e x) :=
    e'.apply_symm_apply _
  have hx' (tw : Ω) (u : Fin n₁' → ℝ) (v : Fin m → ℝ) (r : Fin m) :
      ⟪(Ψ ((B tw).symm (A' (u, v))) : V₀), z r⟫ = v r := by
    rw [hcoord, ← hpairW tw, ← hB, LinearEquiv.apply_symm_apply, hAcd']
  choose rootEquiv hRootEquiv using fun (S : Index) (t : ΩS S) =>
    exists_simpleRootTranspose_equiv i ν eV hι (σr S t) (ch S t) _
      (hsimple S (σr S t) (hσr S t) _ (hH S t)) (hsimpleInj S (σr S t) (hσr S t))
  have hSimple (α : characterLattice T) (hα : α ∈ simpleFinset ν hG hi) :
      α ∈ simpleRelativeRoots i ν := (mem_simpleFinset hG hi).mp hα
  let ray (j : ℕ) := (j : ℝ) • v₀
  have hRay (j : ℕ) (α : characterLattice T) (hα : α ∈ simpleRelativeRoots i ν) :
      eval T α (ray j) = (j : ℝ) * eval T α v₀ := by
    change eval T α ((j : ℝ) • v₀) = _
    rw [map_smul, smul_eq_mul]
  choose Y hY hYn hYp using fun j => horthogonal (ray j) fun α hα => by
    rw [hRay j α hα]
    exact mul_nonneg (Nat.cast_nonneg _) (hv₀ α hα).le
  obtain ⟨ε, hε, hεα⟩ := exists_pos_le_on_finset (simpleFinset ν hG hi)
    (fun α => eval T α v₀) fun α hα => hv₀ α (hSimple α hα)
  let τ (j : ℕ) := ε * (j : ℝ)
  have hτ₀ (j : ℕ) : 0 ≤ τ j := mul_nonneg hε.le (Nat.cast_nonneg _)
  have hτ : Tendsto τ atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hε).2 tendsto_natCast_atTop_atTop
  have hYτ (j : ℕ) (Q : Finset V₀) (hQ : Q ∈ parabolics R a)
      (v : a) (hv : v ∈ simpleRoots a Q) : τ j ≤ ⟪v, Y j Q⟫ := by
    obtain ⟨⟨S, t⟩, ht⟩ := eC.surjective ⟨Q, hQ⟩
    have ht' : ch S t = Q := (heC S t).symm.trans (congrArg Subtype.val ht)
    subst Q
    obtain ⟨α, hα, htr⟩ := (hsimple S (σr S t) (hσr S t) _ (hH S t) v).mp hv
    have hα' := (Finset.mem_sdiff.mp hα).1
    calc
      τ j ≤ (j : ℝ) * eval T α v₀ := by
        change ε * (j : ℝ) ≤ _
        rw [mul_comm ε]
        exact mul_le_mul_of_nonneg_left (hεα α hα') (Nat.cast_nonneg _)
      _ = eval T α (ray j) := (hRay j α (hSimple α hα')).symm
      _ ≤ _ := (hYp j S (σr S t) (hσr S t) _ (hH S t)).2 α hα v htr
  let κ := ‖eV v₀‖ / ε
  have hYκ (j : ℕ) (Q : Finset V₀) (hQ : Q ∈ parabolics R a) :
      ‖Y j Q‖ ≤ κ * (1 + τ j) := by
    calc
      ‖Y j Q‖ ≤ ‖eV (ray j)‖ := hYn j Q hQ
      _ = κ * τ j := by
        dsimp only [ray, κ, τ]
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        field_simp [hε.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (div_nonneg (norm_nonneg _) hε.le)
  have hFamilyData := hFamily F G T i ν hG hi hν K hKmax hK D rho hsmooth hcalc hrho
    π hπ μM hμM J J' π' hπ' μM' hμM' k q v b hv hb k' q' v' b' hv' hb'
    Ω w cw hcw mψ ψ coeff DM hψ hcoeff hcoeffEq
    ΩS wS cwS hcwS mS ψS coeffS DMS hψS hcoeffS hcoeffSEq
    ΩS' wS' cwS' hcwS' mS' ψS' coeffS' DMS' hψS' hcoeffS' hcoeffSEq'
  let CP (S : Index) := ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots)
  let lp (x : Fin n → ℝ) : CP J := imaginaryParameter F _ (e x)
  let lp' (x' : Fin n → ℝ) : CP J' := imaginaryParameter F _ (e' x')
  let frame (S : Index) (t : ΩS S) := e.trans (σ S t)
  let innerS : (S : Index) → ΩS S → ΩS' S → Fin k → Fin k' → (n₀ : ℕ) →
      ((Fin n₀ → ℝ) ≃ₗ[ℝ] RP S) → ((Fin n₀ → ℝ) → ℝ) → CP J → CP J' → ℂ :=
    fun S t t' j j' _ f β lam lam' =>
      ∑ b, ∑ b', coeffS S t j b lam * (starRingEnd ℂ) (coeffS' S t' j' b' lam') *
        inducedInnerProduct K (hK S).isCompact (p S) (l S) (μM S) f β
          (ψS S t j b) (ψS' S t' j' b')
  let value (tw : Ω) (S : Index) (t : ΩS S) (x x' : Fin n → ℝ) : ℂ :=
    ∑ j, ∑ j', c j x * (starRingEnd ℂ) (c' j' x') *
      innerS S t (eW S t tw) j j' n (frame S t) β' (lp x) (lp' x')
  have hValueZero (tw : Ω) (S : Index) (t : ΩS S) (x x' : Fin n → ℝ)
      (h : x ∉ Sx ∨ x' ∉ Sx') : value tw S t x x' = 0 := by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    rcases h with hx | hx'
    · rw [(hc j).2 x hx, zero_mul, zero_mul]
    · rw [(hc' j').2 x' hx', map_zero, mul_zero, zero_mul]
  have hValueSmooth (tw : Ω) (S : Index) (t : ΩS S) :
      ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => value tw S t p.1 p.2) := by
    change ContDiff ℝ ∞ (fun arg : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∑ j, ∑ j', c j arg.1 * (starRingEnd ℂ) (c' j' arg.2) *
        innerS S t (eW S t tw) j j' n (frame S t) β' (lp arg.1) (lp' arg.2))
    refine ContDiff.sum fun j _ => ContDiff.sum fun j' _ => ?_
    simp only [innerS, Finset.mul_sum]
    refine ContDiff.sum fun b _ => ContDiff.sum fun b' _ => ?_
    let t' := eW S t tw
    let C := inducedInnerProduct K (hK S).isCompact (p S) (l S) (μM S) (frame S t) β'
      (ψS S t j b) (ψS' S t' j' b')
    have hleft := contDiff_mul_comp_imaginaryParameter e hSx.isClosed
      (hc j).1 (hc j).2 (hcoeffS S t j b) hDMS
    have hright := contDiff_mul_comp_imaginaryParameter e' hSx'.isClosed
      (hc' j').1 (hc' j').2 (hcoeffS' S t' j' b') hDMS'
    have hprod : ContDiff ℝ ∞ (fun arg : (Fin n → ℝ) × (Fin n → ℝ) =>
        (c j arg.1 * coeffS S t j b (lp arg.1)) *
          (starRingEnd ℂ) (c' j' arg.2 * coeffS' S t' j' b' (lp' arg.2)) * C) :=
      ((hleft.comp contDiff_fst).mul
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (hright.comp contDiff_snd))).mul contDiff_const
    convert hprod using 1
    ext1 arg
    rw [map_mul]
    change _ * _ * (_ * _ * C) = _
    ring
  let chart (tw : Ω) := spectralPairEquiv Ψ (B tw)
  let x₂ (tw : Ω) (x : Fin n → ℝ) (ξ : StrongDual ℝ a) := (chart tw (x, ξ)).2
  let chamberValue (tw : Ω) (Q : Finset V₀) (p : (Fin n → ℝ) × (Fin n → ℝ)) : ℂ :=
    if hQ : Q ∈ parabolics R a then
      value tw (eC.symm ⟨Q, hQ⟩).1 (eC.symm ⟨Q, hQ⟩).2 p.1 p.2
    else 0
  let dQ (tw : Ω) (x : Fin n → ℝ) (Q : Finset V₀) (ξ : StrongDual ℝ a) : ℂ :=
    chamberValue tw Q (chart tw (x, ξ))
  have hdQ (tw : Ω) (Q : Finset V₀) (hQ : Q ∈ parabolics R a)
      (x : Fin n → ℝ) (ξ : StrongDual ℝ a) :
      dQ tw x Q ξ =
        value tw (eC.symm ⟨Q, hQ⟩).1 (eC.symm ⟨Q, hQ⟩).2 x (x₂ tw x ξ) := dite_eq_left hQ
  have hdQCh (tw : Ω) (S : Index) (t : ΩS S) (x : Fin n → ℝ) (ξ : StrongDual ℝ a) :
      dQ tw x (ch S t) ξ = value tw S t x (x₂ tw x ξ) := by
    rw [hdQ tw (ch S t) (hch S t)]
    have he : (⟨ch S t, hch S t⟩ : ↥(parabolics R a)) = eC ⟨S, t⟩ :=
      Subtype.ext (heC S t).symm
    rw [he, Equiv.symm_apply_apply]
  have hdSmooth (tw : Ω) (Q : Finset V₀) :
      ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × StrongDual ℝ a => dQ tw p.1 Q p.2) := by
    have h : ContDiff ℝ ∞ (chamberValue tw Q) := by
      by_cases hQ : Q ∈ parabolics R a
      · simpa only [chamberValue, dite_eq_left hQ] using
          hValueSmooth tw (eC.symm ⟨Q, hQ⟩).1 (eC.symm ⟨Q, hQ⟩).2
      · simpa only [chamberValue, dite_eq_right hQ] using (contDiff_const (c := (0 : ℂ)) :
          ContDiff ℝ ∞ (fun _ : (Fin n → ℝ) × (Fin n → ℝ) => (0 : ℂ)))
    change ContDiff ℝ ∞ (chamberValue tw Q ∘ chart tw)
    have hchart := ContinuousLinearEquiv.contDiff (𝕜 := ℝ)
      (E := (Fin n → ℝ) × StrongDual ℝ a) (F := (Fin n → ℝ) × (Fin n → ℝ))
      (n := ∞) (chart tw).toContinuousLinearEquiv
    exact h.comp hchart
  have hdCompact (tw : Ω) (Q : Finset V₀) :
      HasCompactSupport (fun p : (Fin n → ℝ) × StrongDual ℝ a => dQ tw p.1 Q p.2) := by
    let C := (chart tw).symm '' (Sx ×ˢ Sx')
    refine exists_compact_iff_hasCompactSupport.mp ⟨C,
      (hSx.prod hSx').image (chart tw).symm.toContinuousLinearEquiv.continuous, ?_⟩
    intro arg harg
    by_cases hQ : Q ∈ parabolics R a
    · rw [hdQ tw Q hQ]
      refine hValueZero tw _ _ _ _ ?_
      by_contra! h
      exact harg ⟨chart tw arg, h, (chart tw).symm_apply_apply arg⟩
    · exact dite_eq_right hQ
  have hBback (tw : Ω) (x' : Fin n → ℝ) : e ((B tw).symm x') = (σw tw).symm (e' x') := by
    simp [B]
  have hDiff (tw : Ω) (x : Fin n → ℝ) (ξ : StrongDual ℝ a) :
      chamberParamLinear i ν eV J.roots (e x - (σw tw).symm (e' (x₂ tw x ξ))) = ξ := by
    have hEq := congrArg Prod.snd ((chart tw).symm_apply_apply (x, ξ))
    change InnerProductSpace.toDual ℝ a (Ψ (x - (B tw).symm (x₂ tw x ξ))) = ξ at hEq
    refine ContinuousLinearMap.ext fun v => ?_
    rw [← hBback, ← map_sub, ← inner_chamberParamEquiv i ν eV hι]
    exact congrArg (fun f : StrongDual ℝ a => f v) hEq
  have hΛIm (tw : Ω) (S : Index) (t : ΩS S) (x x' : Fin n → ℝ) :
      Λ S t (eW S t tw) (lp x) (lp' x') =
        imaginaryParameter F _ (σr S t (e x - (σw tw).symm (e' x'))) := by
    let y := (σw tw).symm (e' x')
    have hy : realWeylParameter (l J) (cw tw) π' y = e' x' := by
      rw [← hσw tw]
      exact (σw tw).apply_symm_apply _
    have hcomp := LinearMap.congr_fun (realWeylParameter_comp_eq (heW S t tw)) y
    change realWeylParameter (l J') (cwS' S (eW S t tw)) (π S)
      (realWeylParameter (l J) (cw tw) π' y) = σr S t y at hcomp
    rw [hy] at hcomp
    exact weylParameter_add_conj_imaginary (l J) (l J') (cwS S t) (cwS' S (eW S t tw)) (π S)
      (e x) y (e' x') hcomp
  have hSubRoot (S : Index) : S.roots ⊆ relativeRoots i :=
    (hsub S).trans (simpleRelativeRoots_subset_relativeRoots i ν)
  have hRootNe (α : characterLattice T) (hα : α ∈ relativeRoots i) :
      rootVectorIn eV α ≠ 0 := by
    have hmem : rootVectorIn eV α ∈ (R : Set V₀) := hRoots ▸ Set.mem_image_of_mem _ hα
    intro he
    rw [he] at hmem
    exact hR.1 hmem
  have hRange (S : Index) :
      LinearMap.range (restrictToTorus F i ν S.roots) = corootAnnihilator i D S.roots :=
    (parabolicSpacesComparison F G hG T i hi ν hν D S.roots (hsub S)).2.1
  have hSurjTw (tw : Ω) : Function.Surjective (σwc tw) := by
    let : IsIso (cw tw) := (hcw tw).isIso
    obtain ⟨W, hW⟩ := exists_weylParameter_linearEquiv (l J) (l J') (hLevi J) (hLevi J')
      (cw tw) π' hπ'
    change Function.Surjective (weylParameter (l J) (cw tw) π')
    rw [← hW, LinearEquiv.coe_coe]
    exact W.surjective
  have hdFamily (tw : Ω) (x : Fin n → ℝ) : IsFamily R a (dQ tw x) := by
    constructor
    · intro Q _
      exact Langlands.Analysis.contDiff_section (hdSmooth tw Q) x
    intro Q hQ Q₂ hQ₂ v hv ξ hξ
    obtain ⟨⟨S, t⟩, ht⟩ := eC.surjective ⟨Q, hQ⟩
    obtain ⟨⟨S₂, t₂⟩, ht₂⟩ := eC.surjective ⟨Q₂, hQ₂⟩
    have hch₁ : ch S t = Q := (heC S t).symm.trans (congrArg Subtype.val ht)
    have hch₂ : ch S₂ t₂ = Q₂ := (heC S₂ t₂).symm.trans (congrArg Subtype.val ht₂)
    subst Q Q₂
    rw [hdQCh, hdQCh]
    let x' := x₂ tw x ξ
    by_cases hsupp : x ∈ Sx ∧ x' ∈ Sx'
    swap
    · have hoff : x ∉ Sx ∨ x' ∉ Sx' := not_and_or.mp hsupp
      rw [hValueZero tw S t x x' hoff, hValueZero tw S₂ t₂ x x' hoff]
    obtain ⟨α, hα, htr⟩ := (hsimple S (σr S t) (hσr S t) _ (hH S t) v).mp hv.1
    obtain ⟨cs, hcs, hcomp⟩ := (hcwS S t).exists_parameter_transition (hcwS S₂ t₂)
      (hLevi J) (hLevi S) (hπ J) (hπ S)
    let sC := weylParameter (l S) cs (π S₂)
    let sR := realWeylParameter (l S) cs (π S₂)
    have hcomp' : σc' S₂ (eW S₂ t₂ tw) = sC.comp (σc' S (eW S t tw)) := by
      apply (LinearMap.cancel_right (hSurjTw tw)).mp
      rw [LinearMap.comp_assoc, heW, heW]
      exact hcomp.symm
    have hcompR : sR.comp (σr S t) = σr S₂ t₂ := realWeylParameter_comp_eq hcomp
    have hframe (y : Fin n → ℝ) : frame S₂ t₂ y = sR (frame S t y) := by
      change (σ S₂ t₂).toLinearMap (e y) = sR ((σ S t).toLinearMap (e y))
      rw [hσ, hσ]
      exact (LinearMap.congr_fun hcompR (e y)).symm
    have hWall (y : RP S) (hy : pair T (restrictToTorus F i ν S.roots y) (corootVector D α) = 0) :
        restrictToTorus F i ν S₂.roots (sR y) = restrictToTorus F i ν S.roots y := by
      obtain ⟨y₀, rfl⟩ := (σ S t).surjective y
      change pair T (restrictToTorus F i ν S.roots ((σ S t).toLinearMap y₀)) (corootVector D α) = 0 at hy
      rw [hσ] at hy
      change restrictToTorus F i ν S₂.roots (sR ((σ S t).toLinearMap y₀)) =
        restrictToTorus F i ν S.roots ((σ S t).toLinearMap y₀)
      rw [hσ]
      change restrictToTorus F i ν S₂.roots ((sR.comp (σr S t)) y₀) =
        restrictToTorus F i ν S.roots (σr S t y₀)
      rw [hcompR]
      exact hwall S S₂ (σr S t) (hσr S t) (σr S₂ t₂) (hσr S₂ t₂) _ _ v
        (hH S t) (hH S₂ t₂) hv α hα htr y₀ hy
    have hZero :
        complexParameterPairing F _ (Λ S t (eW S t tw) (lp x) (lp' x'))
          (toCharacterDual F i ν S.roots (corootVector D α)) = 0 := by
      rw [hΛIm, ChamberDecay.complexParameterPairing_imaginaryParameter, realParameterPairing_toCharacterDual,
        pair_corootVector_of_simpleRootTranspose i ν eV D (hSubRoot S) hCoroot hRootNe (hRange S)
          (σr S t) (simpleRelativeRoots_subset_relativeRoots i ν (hSimple α (Finset.mem_sdiff.mp hα).1)) htr,
        ← chamberParamLinear_apply i ν eV J.roots _ v, hDiff, hξ, mul_zero, Complex.ofReal_zero, zero_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    exact congrArg (fun ip : ℂ => c j x * (starRingEnd ℂ) (c' j' x') * ip)
      (hFamilyData.1 S S₂ t t₂ (eW S t tw) (eW S₂ t₂ tw) _ cs hcs α hα hWall
        hcomp.symm hcomp' (e x) (e' x') (hDMS ⟨x, hsupp.1, rfl⟩) (hDMS' ⟨x', hsupp.2, rfl⟩)
        hZero j j' (frame S t) (frame S₂ t₂) hframe β' hβ'c hβ'cs hβ')
  let cov (S : Index) {n₀ : ℕ} (f : (Fin n₀ → ℝ) ≃ₗ[ℝ] RP S) : ℂ :=
    corootCovolume hG hi ν D S f cd
  let C₀ : ℝ := gramVolume (fun i => Ψ (Pi.single i 1)) * gramVolume z
  let simpleVol (S : Index) (t : ΩS S) : ℝ :=
    gramVolume (fun v : simpleRoots a (ch S t) => ((v : a) : V₀))
  let scale (S : Index) (t : ΩS S) : ℝ :=
    (∏ α : ↥(simpleFinset ν hG hi \ S.1), corootScale eV α) * simpleVol S t
  have hVol (S : Index) (t : ΩS S) : simpleVol S t ≠ 0 :=
    (gramVolume_ne_zero_iff _).mpr (simpleRoots_basis hR ha (hch S t)).1
  have hScale (S : Index) (t : ΩS S) : (scale S t : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun α _ => ?_) (hVol S t)
    exact (corootScale_pos eV (hRootNe α
      (simpleRelativeRoots_subset_relativeRoots i ν (hSimple α (Finset.mem_sdiff.mp α.2).1)))).ne'
  have hCov (S : Index) (t : ΩS S) : cov S (frame S t) = (C₀ : ℂ) * (scale S t : ℂ) := by
    change (corootCovolume hG hi ν D S (e.trans (σ S t)) cd : ℂ) = _
    rw [corootCovolume_transported i ν eV hG hi D S e (σ S t) hι cd hcd hcdSpan
      (hpair S t) hRoots hR ha (hch S t) (hSubRoot S) hCoroot hRootNe (hRange S) (rootEquiv S t)]
    · exact Complex.ofReal_mul _ _
    · intro α
      rw [hσ]
      exact hRootEquiv S t α
  have hInv (S : Index) (t : ΩS S) (t' : ΩS' S) (j : Fin k) (j' : Fin k')
      (x x' : Fin n → ℝ) :
      cov S (eS S) * innerS S t t' j j' (nS S) (eS S) (βS S) (lp x) (lp' x') =
        cov S (frame S t) * innerS S t t' j j' n (frame S t) β' (lp x) (lp' x') := by
    let : (μM S).IsHaarMeasure := (hμM S).1
    simp only [innerS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    have h := corootCovolume_mul_inner_eq i ν hG hi hν D S K (hK S).isCompact rho hsmooth hcalc
      (μM S) cd (eS S) (frame S t) (hβS S).1 hβ'c (hβS S).2.2 hβ'
      (hψS S t j b) (hψS' S t' j' b')
    rw [← mul_assoc, mul_comm (cov S (eS S)), mul_assoc, h]
    exact (mul_left_comm (cov S (frame S t)) _ _).symm
  let ξof (tw : Ω) (x x' : Fin n → ℝ) : StrongDual ℝ a :=
    InnerProductSpace.toDual ℝ a (Ψ (x - (B tw).symm x'))
  have hChart (tw : Ω) (x x' : Fin n → ℝ) : chart tw (x, ξof tw x x') = (x, x') :=
    (chart tw).apply_symm_apply (x, x')
  have hξof (tw : Ω) (x x' : Fin n → ℝ) :
      chamberParamLinear i ν eV J.roots (e x - (σw tw).symm (e' x')) = ξof tw x x' := by
    have h := hDiff tw x (ξof tw x x')
    have hx₂ : x₂ tw x (ξof tw x x') = x' := congrArg Prod.snd (hChart tw x x')
    rwa [hx₂] at h
  let term (j : Fin k) (j' : Fin k') (ℓ : ℕ) (x x' : Fin n → ℝ)
      (S : Index) (t : ΩS S) (t' : ΩS' S) : ℂ :=
    cov S (eS S) *
        Complex.exp (complexParameterPairing F _ (Λ S t t' (lp x) (lp' x'))
          (toCharacterDual F i ν S.roots (ray ℓ))) *
        innerS S t t' j j' (nS S) (eS S) (βS S) (lp x) (lp' x') /
      denom S t t' (lp x) (lp' x')
  let exponential (ℓ : ℕ) (Q : Finset V₀) (ξ : StrongDual ℝ a) : ℂ :=
    Complex.exp (Complex.I * (ξ (Y ℓ Q) : ℂ))
  have hTerm (j : Fin k) (j' : Fin k') (ℓ : ℕ) (x x' : Fin n → ℝ)
      (tw : Ω) (S : Index) (t : ΩS S) :
      term j j' ℓ x x' S t (eW S t tw) = (C₀ : ℂ) *
        (exponential ℓ (ch S t) (ξof tw x x') *
          innerS S t (eW S t tw) j j' n (frame S t) β' (lp x) (lp' x') /
          theta a (ch S t) (ξof tw x x')) := by
    let y := e x - (σw tw).symm (e' x')
    have hTranspose : IsParameterTranspose i ν eV J.roots S.roots (σr S t)
        (Y ℓ (ch S t) : V₀) (eV (ray ℓ)) := by
      intro u
      rw [LinearEquiv.symm_apply_apply]
      exact ((hYp ℓ S (σr S t) (hσr S t) _ (hH S t)).1 u).symm
    have hExp : Complex.exp (complexParameterPairing F _ (Λ S t (eW S t tw) (lp x) (lp' x'))
        (toCharacterDual F i ν S.roots (ray ℓ))) = exponential ℓ (ch S t) (ξof tw x x') := by
      rw [hΛIm, complexParameterPairing_eq_chamberPoint i ν eV (σr S t)
        (H := ray ℓ) (Y := Y ℓ (ch S t)) hTranspose, hξof]
    have hDen : denom S t (eW S t tw) (lp x) (lp' x') =
        (scale S t : ℂ) * theta a (ch S t) (ξof tw x x') := by
      change (∏ α ∈ simpleFinset ν hG hi \ S.1,
        complexParameterPairing F _ (Λ S t (eW S t tw) (lp x) (lp' x'))
          (toCharacterDual F i ν S.roots (corootVector D α))) = _
      simp only [hΛIm]
      have h := corootPairing_prod_eq_theta i ν eV D (hSubRoot S) hCoroot hRootNe (hRange S)
        (σr S t) (fun α hα => simpleRelativeRoots_subset_relativeRoots i ν
          (hSimple α (Finset.mem_sdiff.mp hα).1)) (rootEquiv S t) (hRootEquiv S t) (hVol S t) y
      change _ = _ * theta a (ch S t) (chamberParamLinear i ν eV J.roots
        (e x - (σw tw).symm (e' x'))) at h
      rwa [hξof] at h
    exact mainTerm_summand_eq (hInv S t _ j j' x x') (hCov S t) hExp hDen (hScale S t)
  let weight (j : Fin k) (j' : Fin k') (x x' : Fin n → ℝ) : ℂ :=
    c j x * (starRingEnd ℂ) (c' j' x')
  let ker (ℓ : ℕ) (tw : Ω) (x : Fin n → ℝ) (ξ : StrongDual ℝ a) : ℂ :=
    cM R a (fun Q v => exponential ℓ Q v * dQ tw x Q v) ξ
  have hPiece (ℓ : ℕ) (x x' : Fin n → ℝ) (tw : Ω) (S : Index) (t : ΩS S) :
      (∑ j, ∑ j', weight j j' x x' * term j j' ℓ x x' S t (eW S t tw)) =
        (C₀ : ℂ) * (exponential ℓ (ch S t) (ξof tw x x') *
          dQ tw x (ch S t) (ξof tw x x') * (theta a (ch S t) (ξof tw x x'))⁻¹) := by
    let ξ := ξof tw x x'
    let E := exponential ℓ (ch S t) ξ
    let θ := theta a (ch S t) ξ
    have hx₂ : x₂ tw x ξ = x' := congrArg Prod.snd (hChart tw x x')
    rw [hdQCh, show x₂ tw x (ξof tw x x') = x' from hx₂]
    calc
      _ = ∑ j, ∑ j', ((C₀ : ℂ) * E * θ⁻¹) *
          (weight j j' x x' *
            innerS S t (eW S t tw) j j' n (frame S t) β' (lp x) (lp' x')) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
        rw [hTerm, div_eq_mul_inv]
        change _ * ((C₀ : ℂ) * (E * _ * θ⁻¹)) = _
        ring
      _ = _ := by
        simp only [← Finset.mul_sum]
        change (C₀ : ℂ) * E * θ⁻¹ * value tw S t x x' = (C₀ : ℂ) * (E * value tw S t x x' * θ⁻¹)
        ring
  have hIntegrand (ℓ : ℕ) (x x' : Fin n → ℝ) :
      (∑ j, ∑ j', weight j j' x x' * mainTerm j j' (ray ℓ) (lp x) (lp' x')) =
        (C₀ : ℂ) * ∑ tw, ker ℓ tw x (ξof tw x x') := by
    let f (p : Fin k × Fin k') (q : Ω × ↥(parabolics R a)) : ℂ :=
      weight p.1 p.2 x x' * term p.1 p.2 ℓ x x' (eC.symm q.2).1 (eC.symm q.2).2
        (eW _ (eC.symm q.2).2 q.1)
    calc
      _ = ∑ j, ∑ j', ∑ S, ∑ t, ∑ t', weight j j' x x' * term j j' ℓ x x' S t t' := by
        change (∑ j, ∑ j', weight j j' x x' * ∑ S, ∑ t, ∑ t', term j j' ℓ x x' S t t') = _
        simp only [Finset.mul_sum]
      _ = ∑ p : Fin k × Fin k', ∑ q : Ω × ↥(parabolics R a), f p q := by
        simp only [Fintype.sum_prod_type, f]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
        exact sum_reindex_chambers eC eW _
      _ = ∑ q : Ω × ↥(parabolics R a), ∑ p : Fin k × Fin k', f p q := Finset.sum_comm
      _ = _ := by
        simp only [Fintype.sum_prod_type, f]
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun tw _ => ?_
        change _ = (C₀ : ℂ) * ∑ Q ∈ parabolics R a,
          exponential ℓ Q (ξof tw x x') * dQ tw x Q (ξof tw x x') * (theta a Q (ξof tw x x'))⁻¹
        conv_rhs => rw [Finset.mul_sum, ← Finset.sum_coe_sort]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [hPiece, hchInv]
  obtain ⟨t₀, ht₀⟩ := hwSsurj J LinearMap.id
    ⟨1, 𝟙 _, isWeylConjugation_one (p := p J) (l := l J), weylParameter_id (hLevi J) (hπ J)⟩
  let δ (tw : Ω) : ℝ := |LinearMap.det ((B tw).toLinearMap)|
  have hLim := tendsto_integratedChamberKernels hR ha Ψ B A A' hA hA' z hz hm hx hx'
    dQ hdSmooth hdCompact hdFamily Y τ κ hτ₀ hτ hY hYτ hYκ (hch J t₀)
  have hIntegrated : Tendsto (fun j : ℕ => I (ray j)) atTop
      (𝓝 (∫ x, ∑ tw, (δ tw : ℂ) * dQ tw x (ch J t₀) 0 ∂spectralMeasure n)) := by
    change Tendsto (fun j : ℕ =>
      (((2 * Real.pi) ^ m / ((2 * Real.pi) ^ n * (2 * Real.pi) ^ n) : ℝ) : ℂ) *
      ∫ v, ∫ u, ∫ u', ∑ j₁, ∑ j₂,
        weight j₁ j₂ (A (u, v)) (A' (u', v)) *
          mainTerm j₁ j₂ (ray j) (lp (A (u, v))) (lp' (A' (u', v))) ∂ν₁' ∂ν₁ ∂volume)
      atTop _
    simp only [hIntegrand]
    exact hLim
  let ip' (f : (Fin n → ℝ) ≃ₗ[ℝ] RP J') (tw : Ω) (j : Fin k) (a₀ : Fin mψ)
      (j' : Fin k') (l' : Fin q') : ℂ :=
    inducedInnerProduct K (hK J').isCompact (p J') (l J') μM' f β' (ψ tw j a₀) (v' j' l')
  have hOrigin (tw : Ω) (x : Fin n → ℝ) :
      (δ tw : ℂ) * dQ tw x (ch J t₀) 0 =
        ∑ j, ∑ a₀, ∑ j', ∑ l',
          c j x * coeff tw j a₀ (lp x) *
            (starRingEnd ℂ) (c' j' (B tw x)) *
            (starRingEnd ℂ) (b' j' l' (σwc tw (lp x))) *
            ip' e' tw j a₀ j' l' := by
    have hx₂ : x₂ tw x 0 = B tw x := by
      simp only [x₂, chart, spectralPairEquiv_apply, map_zero, sub_zero]
    rw [hdQCh, hx₂]
    by_cases hsupp : x ∈ Sx ∧ B tw x ∈ Sx'
    swap
    · have hout := not_and_or.mp hsupp
      rw [hValueZero tw J t₀ x (B tw x) hout, mul_zero]
      symm
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a₀ _ =>
        Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun l' _ => ?_
      rcases hout with hx | hx'
      · simp only [(hc j).2 x hx, zero_mul]
      · simp only [(hc' j').2 (B tw x) hx', map_zero, mul_zero, zero_mul]
    have hparam : lp' (B tw x) = σwc tw (lp x) := by
      change imaginaryParameter F _ (e' (B tw x)) =
        weylParameter (l J) (cw tw) π' (imaginaryParameter F _ (e x))
      rw [weylParameter_imaginaryParameter]
      exact congrArg (imaginaryParameter F _)
        ((hB tw x).trans (LinearMap.congr_fun (hσw tw) (e x)))
    have hcomp : (σc' J (eW J t₀ tw)).comp (σwc tw) = LinearMap.id :=
      (heW J t₀ tw).trans ht₀
    have hFrame₀ (y : Fin n → ℝ) : frame J t₀ y = e y := by
      have hId := realWeylParameter_eq_of_weylParameter_eq
        (ht₀.trans (weylParameter_id (hLevi J) (hπ J)).symm)
      have hIdReal := realWeylParameter_id_of_rationalLevi (F := F) (hLevi J) (hπ J)
      exact LinearMap.congr_fun ((hσ J t₀).trans (hId.trans hIdReal)) (e y)
    have hFrame (y : Fin n → ℝ) :
        ((B tw).trans e') y = realWeylParameter (l J) (cw tw) π' (frame J t₀ y) := by
      rw [hFrame₀]
      exact (hB tw y).trans (LinearMap.congr_fun (hσw tw) (e y))
    have hAtOrigin (j : Fin k) (j' : Fin k') :
        innerS J t₀ (eW J t₀ tw) j j' n (frame J t₀) β' (lp x) (lp' (B tw x)) =
          ∑ a₀, ∑ l', coeff tw j a₀ (lp x) *
            (starRingEnd ℂ) (b' j' l' (σwc tw (lp x))) *
            ip' ((B tw).trans e') tw j a₀ j' l' := by
      rw [hparam]
      exact hFamilyData.2 t₀ tw (eW J t₀ tw) ht₀ hcomp (e x)
        (hDM ⟨x, hsupp.1, rfl⟩) (hDMS ⟨x, hsupp.1, rfl⟩)
        (hparam ▸ hDMS' ⟨B tw x, hsupp.2, rfl⟩)
        j j' (frame J t₀) ((B tw).trans e') hFrame β' hβ'c hβ'cs hβ'
    have hPairingScale (j : Fin k) (a₀ : Fin mψ) (j' : Fin k') (l' : Fin q') :
        (δ tw : ℂ) * ip' ((B tw).trans e') tw j a₀ j' l' = ip' e' tw j a₀ j' l' := by
      unfold ip'
      rw [InducedInnerProductCoordinates.inducedInnerProduct_trans_of_squareIntegrable
        K (hK J').isCompact rho hsmooth hcalc μM' (hLevi J') e' (B tw)
        hβ'c hβ'c hβ' hβ' (hψ tw j a₀) (hv' j' l')]
      have hδ : δ tw ≠ 0 := abs_ne_zero.mpr (LinearEquiv.isUnit_det' (B tw)).ne_zero
      rw [← mul_assoc]
      change ((δ tw : ℂ) * ((δ tw)⁻¹ : ℝ)) * _ = _
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hδ, Complex.ofReal_one, one_mul]
    simp only [value, hAtOrigin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun j' _ =>
      Finset.sum_congr rfl fun l' _ => ?_
    calc
      _ = c j x * coeff tw j a₀ (lp x) * (starRingEnd ℂ) (c' j' (B tw x)) *
          (starRingEnd ℂ) (b' j' l' (σwc tw (lp x))) *
          ((δ tw : ℂ) * ip' ((B tw).trans e') tw j a₀ j' l') := by ring
      _ = _ := by rw [hPairingScale]
  have hBcoords (tw : Ω) (x : Fin n → ℝ) :
      B tw x = e'.symm (realWeylParameter (l J) (cw tw) π' (e x)) :=
    e'.injective ((hB tw x).trans
      ((LinearMap.congr_fun (hσw tw) (e x)).trans (e'.apply_symm_apply _).symm))
  simpa only [hOrigin, hBcoords, ip', lp, σwc, ray, l, p] using hIntegrated

end Langlands.Global
