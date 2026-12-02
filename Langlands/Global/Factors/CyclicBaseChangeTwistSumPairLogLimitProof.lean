import Langlands.Global.Factors.CuspidalSelfPairLogLimitProof
import Langlands.Automorphic.CuspidalTwistIdentities
import Langlands.Global.Arithmetic.CyclicNormKernelUnramifiedOrderProof
import Langlands.Global.AdelicFunctoriality.FiniteComparisonReduction
import Langlands.Global.Factors.HeckeEulerProduct
import Langlands.Automorphic.ComplexPlaceParameterHeckeTwist
import Langlands.Automorphic.Unramified.WeakTransfer

/-!
# The sum over the norm-kernel twists of a self-pair under cyclic base change

Proof of `Langlands.Global.CyclicBaseChangeTwistSumPairLogLimitStatement` (Arthur–Clozel III,
Lemma 4.3, in logarithmic form).
-/

noncomputable section

set_option autoImplicit false

open Filter Topology

universe uE uD uV uW

namespace Langlands.Global

open Langlands.Unramified SpectralPairLog
open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation OperatorRealization)
open IsDedekindDomain
open scoped NumberField

namespace SpectralPairLog

/-- `q^(-s)` for `q^f` is the `f`-th power of `q^(-s)`. -/
theorem spectralPoint_pow (q f : ℕ) (hq : 0 < q) (s : ℂ) :
    RankinSelberg.spectralPoint (q ^ f) s = RankinSelberg.spectralPoint q s ^ f := by
  unfold RankinSelberg.spectralPoint
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  rw [Complex.cpow_def_of_ne_zero (pow_ne_zero _ hq0), Complex.cpow_def_of_ne_zero hq0,
    ← Complex.exp_nat_mul]
  congr 1
  have hlog : Complex.log ((q : ℂ) ^ f) = f * Complex.log q := by
    rw [show ((q : ℂ) ^ f) = ((q ^ f : ℕ) : ℝ) by push_cast; rfl,
      show (q : ℂ) = ((q : ℕ) : ℝ) by rfl, ← Complex.ofReal_log (by positivity),
      ← Complex.ofReal_log (by positivity)]
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  rw [hlog]
  ring

/-- A geometric sum of an element of order dividing `p` over `0 ≤ e < p`. -/
theorem sum_range_pow_of_pow_eq_one {z : ℂ} {p : ℕ} (hz : z ^ p = 1) :
    ∑ e ∈ Finset.range p, z ^ e = if z = 1 then (p : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr h
    have := geom_sum_mul z p
    rw [hz, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right h1

/-- The inverse power trace of a power of a spectrum. -/
theorem powerTrace_inv_power {n : ℕ} (x : Eigenvalues n) (f M : ℕ) :
    Eigenvalues.powerTrace ((x.power f).map fun z => z⁻¹) M =
      Eigenvalues.powerTrace (x.map fun z => z⁻¹) (f * M) := by
  unfold Eigenvalues.power Eigenvalues.powerTrace
  simp only [Sym.coe_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro z _
  simp only [Function.comp_apply, inv_pow, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
    ← pow_mul]

/-- A twisted term is the untwisted term times the twist. -/
theorem term_eq_mul {F : Type*} [Field F] [NumberField F] {n m : ℕ}
    (s : SpectralSystem (FinitePlace F) n) (t : SpectralSystem (FinitePlace F) m)
    (ζ : FinitePlace F → ℂ) {S : Finset (FinitePlace F)} (hs : s.exceptional ⊆ S)
    (ht : t.exceptional ⊆ S) (x : {v : FinitePlace F // v ∉ S} × ℕ) (σ : ℂ) :
    term s t ζ hs ht x σ = ζ x.1.1 ^ (x.2 + 1) * term s t (fun _ => 1) hs ht x σ := by
  unfold term
  rw [one_pow]
  ring

/-- A place lies over its contraction. -/
theorem liesOver_of_under_eq {E D : Type*} [Field E] [NumberField E] [Field D] [NumberField D]
    [Algebra E D] {u : FinitePlace D} {v : FinitePlace E} (h : u.under (𝓞 E) = v) :
    u.asIdeal.LiesOver v.asIdeal := by
  subst h
  exact ⟨rfl⟩

end SpectralPairLog

open SpectralPairLog in
/-- Arthur–Clozel III, Lemma 4.3, in logarithmic form: the sum over the norm-kernel twists of the
self-pair series of a twisted descent is the self-pair series of the base change, whose
normalized value tends to `1`. -/
theorem cyclicBaseChangeTwistSumPairLogLimit :
    CyclicBaseChangeTwistSumPairLogLimitStatement.{uE, uD, uV, uW} := by
  classical
  intro E D _ _ _ _ _ _ _ _ _ hp η hη r S₀ T₀ S ψ hbc hdet s hs
  set p := Module.finrank E D with hp_def
  have hp0 : 0 < p := hp.pos
  obtain ⟨s₀, t, hs₀, ht, hbct⟩ := hbc
  obtain ⟨UD, hUD⟩ := cuspidalSelfPair_summable_tendsto.{uD, uW} D r S t ht
  obtain ⟨UE, hUE⟩ := cuspidalSelfPair_summable_tendsto.{uE, uV} E r T₀ s hs
  -- The determinant twist relates the spectra of `T₀` and `S₀`.
  have hT : T₀ = S₀.heckeDeterminantTwist ψ :=
    Langlands.TraceFormula.cuspidalOperatorRealization_eq_of_realization_eq E
      (hdet.eq (OperatorRealization.isDeterminantMultiple_heckeDeterminantTwist S₀.realization ψ))
  subst hT
  obtain ⟨P₀, rfl⟩ :=
    (CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff _ s).mp hs
  obtain ⟨P, rfl⟩ := (CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff S₀ s₀).mp hs₀
  -- The order of `η_v(ϖ_v)`.
  have hηp : η ^ p = 1 :=
    HeckeCharacter.IsTrivialOnNorm.pow_finrank_eq_one (E := D) hη.isTrivialOnNorm
  have hζp : ∀ v, η.finiteUniformizerValue v ^ p = 1 := by
    intro v
    rw [← Harris.DescentPairPole.finiteUniformizerValue_pow, hηp]
    rfl
  set f : FinitePlace E → ℕ := fun v => orderOf (η.finiteUniformizerValue v) with hf_def
  have hf0 : ∀ v, 0 < f v := fun v =>
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp0, hζp v⟩)
  have hζnorm : ∀ v (e : ℕ), ‖heckeTwist η v ^ e‖ = 1 := by
    intro v e
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one (n := p) _ hp0.ne', one_pow]
    rw [heckeTwist, ← Units.val_pow_eq_pow_val, hζp v, Units.val_one]
  have htwist_one : ∀ v (k : ℕ), heckeTwist η v ^ k = 1 ↔ f v ∣ k := by
    intro v k
    rw [hf_def, orderOf_dvd_iff_pow_eq_one, heckeTwist, ← Units.val_pow_eq_pow_val,
      Units.val_eq_one]
  -- The places where every relation holds.
  have hgood : ∀ᶠ v in Filter.cofinite,
      v ∉ P.exceptional ∪ ψ.finiteHeckeDeterminantTail (r + 1) ∧ v ∉ P₀.exceptional ∧
      (∃ (hs : v ∉ P.spectralSystem.exceptional)
        (ht : ∀ w : AdelicFunctoriality.FinitePlacesAbove D v, w.1 ∉ t.exceptional),
        (∀ w : AdelicFunctoriality.FinitePlacesAbove D v,
          w.1.asIdeal.ramificationIdx (𝓞 E) = 1) ∧
        ∀ w : AdelicFunctoriality.FinitePlacesAbove D v,
          t.eigenvalues w.1 (ht w) =
            (P.spectralSystem.eigenvalues v hs).power (w.1.asIdeal.inertiaDeg (𝓞 E))) ∧
      (η.IsUnramifiedAt v ∧ ∀ w : AdelicFunctoriality.FinitePlacesAbove D v,
        w.1.asIdeal.ramificationIdx (𝓞 E) = 1 ∧
          orderOf (η.finiteUniformizerValue v) = w.1.asIdeal.inertiaDeg (𝓞 E)) := by
    filter_upwards [(P.exceptional ∪ ψ.finiteHeckeDeterminantTail (r + 1)).eventually_cofinite_notMem,
      P₀.exceptional.eventually_cofinite_notMem, hbct,
      HeckeCharacter.cyclicNormKernelUnramifiedOrder.{uE, uD} E D η hη] with v h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  set B := (Filter.eventually_cofinite.mp hgood).toFinset with hB
  set C := (UD ∪ t.exceptional).image (fun u : FinitePlace D => u.under (𝓞 E)) with hC
  refine ⟨UE ∪ C ∪ B, ?_⟩
  intro S' hs' hS'₀
  have hUES : UE ⊆ S' := fun x hx => hS'₀ (by simp only [Finset.mem_union]; tauto)
  have hCS : C ⊆ S' := fun x hx => hS'₀ (by simp only [Finset.mem_union]; tauto)
  have hBS : B ⊆ S' := fun x hx => hS'₀ (by simp only [Finset.mem_union]; tauto)
  have hgoodS : ∀ v, v ∉ S' → _ := fun v (hv : v ∉ S') => by
    have hb : v ∉ B := fun h => hv (hBS h)
    rw [hB, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hb
    exact hb
  -- The places of `D` above `S'`.
  have hfinD : {u : FinitePlace D | u.under (𝓞 E) ∈ S'}.Finite := by
    have hset : {u : FinitePlace D | u.under (𝓞 E) ∈ S'} =
        ⋃ v ∈ S', {u : FinitePlace D | u.asIdeal.LiesOver v.asIdeal} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        exact ⟨_, h, ⟨rfl⟩⟩
      · rintro ⟨v, hv, hlo⟩
        rwa [show u.under (𝓞 E) = v from AdelicFunctoriality.finitePlacesAbove_under v ⟨u, hlo⟩]
    rw [hset]
    exact S'.finite_toSet.biUnion fun v _ =>
      Set.finite_coe_iff.mp (AdelicFunctoriality.finitePlacesAbove_finite (L := D) v)
  set SD := hfinD.toFinset with hSD
  have hmemSD : ∀ u, u ∈ SD ↔ u.under (𝓞 E) ∈ S' := fun u => by
    rw [hSD, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have htD : t.exceptional ⊆ SD := fun u hu => (hmemSD u).mpr
    (hCS (Finset.mem_image.mpr ⟨u, Finset.mem_union_right _ hu, rfl⟩))
  have hUDS : UD ⊆ SD := fun u hu => (hmemSD u).mpr
    (hCS (Finset.mem_image.mpr ⟨u, Finset.mem_union_left _ hu, rfl⟩))
  obtain ⟨hDsum, hDlim⟩ := hUD SD htD hUDS
  obtain ⟨hEsum, -⟩ := hUE S' hs' hUES
  -- The term over `D` at a place above `v` is `f_v` times a term over `E`.
  have hDterm : ∀ (b : {u : FinitePlace D // u ∉ SD} × ℕ) (hv : b.1.1.under (𝓞 E) ∉ S')
      (σ : ℂ), term t t (fun _ => 1) htD htD b σ =
        (f (b.1.1.under (𝓞 E)) : ℂ) * term P₀.spectralSystem P₀.spectralSystem (fun _ => 1)
          hs' hs' (⟨b.1.1.under (𝓞 E), hv⟩, f (b.1.1.under (𝓞 E)) * (b.2 + 1) - 1) σ := by
    rintro ⟨⟨u, hu⟩, j⟩ hv σ
    set v := u.under (𝓞 E) with hv_def
    obtain ⟨h1, h2, ⟨hs₀v, htv, -, hpow⟩, -, hord⟩ := hgoodS v hv
    have hlo : u.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    let w : AdelicFunctoriality.FinitePlacesAbove D v := ⟨u, hlo⟩
    have hfw : w.1.asIdeal.inertiaDeg (𝓞 E) = f v := (hord w).2.symm
    have hK : 1 ≤ f v * (j + 1) := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (hf0 v).ne' (Nat.succ_ne_zero j))
    -- spectra
    have hA : P₀.spectralSystem.eigenvalues v h2 = Eigenvalues.scale (ψ.finiteUniformizerValue v)
        (P.spectralSystem.eigenvalues v (fun h => h1 (Finset.mem_union_left _ h))) :=
      (CuspidalSpectralPresentation.spectralSystem_eigenvalues_eq (P.heckeDeterminantTwist ψ) P₀ v
        h1 h2).symm
    have htu : t.eigenvalues u (fun h => hu (htD h)) =
        (P.spectralSystem.eigenvalues v hs₀v).power (f v) := by
      rw [← hfw]
      exact hpow w
    -- residue cardinalities
    have hq : residueCard u = residueCard v ^ f v := by
      rw [← hfw]
      change (CompletionPadic.topologicalData u).residueCardinality =
        (CompletionPadic.topologicalData v).residueCardinality ^ _
      rw [HeckeEulerProduct.residueCardinality_eq, HeckeEulerProduct.residueCardinality_eq]
      exact (Ideal.absNorm_pow_inertiaDeg v.asIdeal u.asIdeal).symm
    have hqpos : 0 < residueCard v := by
      change 0 < (CompletionPadic.topologicalData v).residueCardinality
      rw [HeckeEulerProduct.residueCardinality_eq]
      exact lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    unfold term
    simp only [one_pow, one_mul]
    have e1 : t.powerTrace u (fun h => hu (htD h)) (j + 1) =
        (P.spectralSystem.eigenvalues v hs₀v).powerTrace (f v * (j + 1)) := by
      unfold SpectralSystem.powerTrace
      rw [htu, Eigenvalues.powerTrace_power]
    have e2 : dualPowerTrace t u (fun h => hu (htD h)) (j + 1) =
        Eigenvalues.powerTrace ((P.spectralSystem.eigenvalues v hs₀v).map fun z => z⁻¹)
          (f v * (j + 1)) := by
      unfold dualPowerTrace
      rw [htu, powerTrace_inv_power]
    have e3 : RankinSelberg.spectralPoint (residueCard u) σ ^ (j + 1) =
        RankinSelberg.spectralPoint (residueCard v) σ ^ (f v * (j + 1)) := by
      rw [hq, spectralPoint_pow _ _ hqpos, ← pow_mul]
    have e4 : P₀.spectralSystem.powerTrace v (fun h => hv (hs' h)) (f v * (j + 1)) *
        dualPowerTrace P₀.spectralSystem v (fun h => hv (hs' h)) (f v * (j + 1)) =
        (P.spectralSystem.eigenvalues v hs₀v).powerTrace (f v * (j + 1)) *
          Eigenvalues.powerTrace ((P.spectralSystem.eigenvalues v hs₀v).map fun z => z⁻¹)
            (f v * (j + 1)) := by
      unfold SpectralSystem.powerTrace dualPowerTrace
      rw [hA, powerTrace_mul_inv_scale]
    have hcast : (((f v * (j + 1) - 1 : ℕ) : ℂ) + 1) = (f v : ℂ) * ((j : ℂ) + 1) := by
      rw [Nat.cast_sub hK]
      push_cast
      ring
    rw [Nat.sub_add_cancel hK, hcast, e4, e1, e2, e3]
    have hf : (f v : ℂ) ≠ 0 := by exact_mod_cast (hf0 v).ne'
    have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    field_simp
    rw [← hv_def]
    ring
  -- The number of places above a retained place times its residue degree is `p`.
  have hcard : ∀ v, v ∉ S' →
      Nat.card (AdelicFunctoriality.FinitePlacesAbove D v) * f v = p := by
    intro v hv
    obtain ⟨-, -, -, -, hord⟩ := hgoodS v hv
    have hsum := AdelicFunctoriality.finitePlacesAbove_sum_ramification_inertia (L := D) v
    have hw : ∀ w : AdelicFunctoriality.FinitePlacesAbove D v,
        w.1.asIdeal.ramificationIdx (𝓞 E) * w.1.asIdeal.inertiaDeg (𝓞 E) = f v := fun w => by
      rw [(hord w).1, one_mul, ← (hord w).2]
    rw [Finset.sum_congr rfl fun w _ => hw w, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at hsum
    rw [Nat.card_eq_fintype_card]
    convert hsum
  -- The identity of the series for `σ > 1`.
  have key : ∀ σ : ℝ, 1 < σ →
      ∑ e ∈ Finset.range p, series P₀.spectralSystem P₀.spectralSystem
          (fun v => heckeTwist η v ^ e) hs' hs' σ =
        series t t (fun _ => 1) htD htD σ := by
    intro σ hσ
    have hσ' : 1 < ((σ : ℂ)).re := by simpa using hσ
    have hT1 := hEsum σ hσ'
    have hnorm_e : ∀ (e : ℕ) (x : {v : FinitePlace E // v ∉ S'} × ℕ),
        ‖term P₀.spectralSystem P₀.spectralSystem (fun v => heckeTwist η v ^ e) hs' hs' x σ‖ =
          ‖term P₀.spectralSystem P₀.spectralSystem (fun _ => 1) hs' hs' x σ‖ := by
      intro e x
      rw [term_eq_mul P₀.spectralSystem P₀.spectralSystem (fun v => heckeTwist η v ^ e)]
      rw [norm_mul, norm_pow, hζnorm, one_pow, one_mul]
    have hsum_e : ∀ e : ℕ, Summable fun x =>
        term P₀.spectralSystem P₀.spectralSystem (fun v => heckeTwist η v ^ e) hs' hs' x σ :=
      fun e => Summable.of_norm (hT1.congr fun x => (hnorm_e e x).symm)
    set F' : {v : FinitePlace E // v ∉ S'} × ℕ → ℂ := fun x =>
      (if f x.1.1 ∣ x.2 + 1 then (p : ℂ) else 0) *
        term P₀.spectralSystem P₀.spectralSystem (fun _ => 1) hs' hs' x σ with hF'
    have hLHS : ∑ e ∈ Finset.range p, series P₀.spectralSystem P₀.spectralSystem
        (fun v => heckeTwist η v ^ e) hs' hs' σ = ∑' x, F' x := by
      unfold series
      rw [← Summable.tsum_finsetSum (fun e _ => hsum_e e)]
      refine tsum_congr fun x => ?_
      have hz : (heckeTwist η x.1.1 ^ (x.2 + 1)) ^ p = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, heckeTwist, ← Units.val_pow_eq_pow_val, hζp,
          Units.val_one, one_pow]
      have h1 : ∀ e ∈ Finset.range p,
          term P₀.spectralSystem P₀.spectralSystem (fun v => heckeTwist η v ^ e) hs' hs' x σ =
            (heckeTwist η x.1.1 ^ (x.2 + 1)) ^ e *
              term P₀.spectralSystem P₀.spectralSystem (fun _ => 1) hs' hs' x σ := by
        intro e _
        rw [term_eq_mul P₀.spectralSystem P₀.spectralSystem (fun v => heckeTwist η v ^ e)]
        rw [← pow_mul, ← pow_mul, mul_comm e]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, sum_range_pow_of_pow_eq_one hz, hF']
      congr 1
      exact if_congr (htwist_one _ _) rfl rfl
    -- The series over `D`, summed along the fibres of the contraction.
    have hDhas : HasSum (fun b => term t t (fun _ => 1) htD htD b σ)
        (series t t (fun _ => 1) htD htD σ) := (Summable.of_norm (hDsum σ hσ')).hasSum
    let g : {u : FinitePlace D // u ∉ SD} × ℕ → {v : FinitePlace E // v ∉ S'} × ℕ := fun b =>
      (⟨b.1.1.under (𝓞 E), fun h => b.1.2 ((hmemSD _).mpr h)⟩, b.2)
    let g' : {v : FinitePlace E // v ∉ S'} × ℕ → {v : FinitePlace E // v ∉ S'} × ℕ := fun y =>
      (y.1, f y.1.1 * (y.2 + 1) - 1)
    have hfib := hDhas.tsum_fiberwise g
    have hfiber : ∀ y, ∑' b : ↥(g ⁻¹' {y}), term t t (fun _ => 1) htD htD b σ =
        (p : ℂ) * term P₀.spectralSystem P₀.spectralSystem (fun _ => 1) hs' hs' (g' y) σ := by
      rintro ⟨⟨v, hv⟩, j⟩
      have hmem : ∀ b : ↥(g ⁻¹' {(⟨v, hv⟩, j)}), b.1.1.1.under (𝓞 E) = v ∧ b.1.2 = j := by
        rintro ⟨b, hb⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, g, Prod.mk.injEq,
          Subtype.mk.injEq] at hb
        exact hb
      have hterm_b : ∀ b : ↥(g ⁻¹' {(⟨v, hv⟩, j)}), term t t (fun _ => 1) htD htD b σ =
          (f v : ℂ) * term P₀.spectralSystem P₀.spectralSystem (fun _ => 1) hs' hs'
            (⟨v, hv⟩, f v * (j + 1) - 1) σ := by
        rintro ⟨⟨⟨u, hu⟩, j'⟩, hb⟩
        obtain ⟨huv, hj⟩ := hmem ⟨⟨⟨u, hu⟩, j'⟩, hb⟩
        simp only at huv hj
        subst huv
        subst hj
        exact hDterm (⟨u, hu⟩, j') hv σ
      have hcardF : Nat.card ↥(g ⁻¹' {(⟨v, hv⟩, j)}) =
          Nat.card (AdelicFunctoriality.FinitePlacesAbove D v) := by
        refine Nat.card_congr
          { toFun := fun b => ⟨b.1.1.1, liesOver_of_under_eq (hmem b).1⟩
            invFun := fun w => ⟨(⟨w.1, fun h => hv (by
                rw [← AdelicFunctoriality.finitePlacesAbove_under v w]
                exact (hmemSD _).mp h)⟩, j), by
              simp only [Set.mem_preimage, Set.mem_singleton_iff, g, Prod.mk.injEq,
                Subtype.mk.injEq, and_true]
              exact AdelicFunctoriality.finitePlacesAbove_under v w⟩
            left_inv := fun b => ?_
            right_inv := fun w => rfl }
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact (hmem b).2.symm
      rw [tsum_congr hterm_b, tsum_const, nsmul_eq_mul, hcardF, ← mul_assoc, ← Nat.cast_mul,
        hcard v hv]
    have hRHS : HasSum (fun y =>
        (p : ℂ) * term P₀.spectralSystem P₀.spectralSystem (fun _ => 1) hs' hs' (g' y) σ)
        (series t t (fun _ => 1) htD htD σ) := by
      convert hfib using 1
      funext y
      exact (hfiber y).symm
    -- Reindex the sum over `E` by `g'`.
    have hK : ∀ v (j : ℕ), 1 ≤ f v * (j + 1) := fun v j =>
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (hf0 v).ne' (Nat.succ_ne_zero j))
    have hg' : Function.Injective g' := by
      rintro ⟨⟨v, hv⟩, j⟩ ⟨⟨v', hv'⟩, j'⟩ h
      simp only [g', Prod.mk.injEq, Subtype.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      have h3 : f v * (j + 1) = f v * (j' + 1) := by
        have := hK v j
        have := hK v j'
        omega
      have h4 : j + 1 = j' + 1 := Nat.eq_of_mul_eq_mul_left (hf0 v) h3
      simp only [Prod.mk.injEq, true_and]
      omega
    have hsupp : Function.support F' ⊆ Set.range g' := by
      rintro ⟨⟨v, hv⟩, n⟩ hx
      simp only [Function.mem_support, F', ne_eq] at hx
      have hdvd : f v ∣ n + 1 := by
        by_contra h
        simp [h] at hx
      obtain ⟨c, hc⟩ := hdvd
      have hc0 : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · simp [h] at hc
        · exact h
      refine ⟨(⟨v, hv⟩, c - 1), ?_⟩
      simp only [g', Prod.mk.injEq, true_and]
      rw [Nat.sub_add_cancel hc0, ← hc]
      rfl
    have hFg : ∀ y, F' (g' y) =
        (p : ℂ) * term P₀.spectralSystem P₀.spectralSystem (fun _ => 1) hs' hs' (g' y) σ := by
      rintro ⟨⟨v, hv⟩, j⟩
      simp only [F', g']
      split_ifs with h
      · rfl
      · exact absurd (by rw [Nat.sub_add_cancel (hK v j)]; exact dvd_mul_right _ _) h
    rw [hLHS, ← hg'.tsum_eq hsupp]
    simp only [hFg]
    exact hRHS.tsum_eq
  -- The limit.
  refine hDlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  unfold normalized
  rw [← Finset.sum_div, key σ hσ]

end Langlands.Global
