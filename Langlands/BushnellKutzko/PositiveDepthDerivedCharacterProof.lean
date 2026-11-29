import Langlands.BushnellKutzko.PositiveDepthCharacterPropagationFiniteIndex
import Langlands.BushnellKutzko.PositiveDepthTwistConjugation
import Langlands.BushnellKutzko.ClassCoverDecomposition
import Langlands.BushnellKutzko.PureStratumApproximationMoyTransport
import Langlands.BushnellKutzko.PureStratumApproximationImprovementSteps
import Langlands.BushnellKutzko.SimpleCharacterTransferLowerIndex

/-! # Depth lowering for a derived stratum -/

open ValuativeRel

noncomputable section

namespace Langlands.BushnellKutzko

open PureApproximation

universe uF uV uπ

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem containsAutCharacter_of_conjugation {n : ℕ}
    (π : SmoothRep.{0, uF, uπ} ℂ (GeneralLinear n F))
    {H : Subgroup (Module.End F (Fin n → F))ˣ} {ζ η : H →* ℂˣ}
    {u : (Module.End F (Fin n → F))ˣ} (hu : u ∈ Subgroup.normalizer (H : Set _))
    (hval : ∀ (g : H) (hg : u * (g : (Module.End F (Fin n → F))ˣ) * u⁻¹ ∈ H),
      ζ ⟨_, hg⟩ = η g) (hπ : ContainsAutCharacter π ζ) : ContainsAutCharacter π η := by
  let G := (Module.End F (Fin n → F))ˣ
  let ρ : Representation ℂ G π := π.representation.comp Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom
  obtain ⟨v, hv, hvζ⟩ := hπ
  refine ⟨ρ u⁻¹ v, ?_, fun g => ?_⟩
  · intro hw
    have h := congrArg (ρ u) hw
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply, map_zero] at h
    exact hv h
  · have hg := (Subgroup.mem_normalizer_iff.mp hu (g : G)).mp g.2
    have hv' : ρ (u * (g : G) * u⁻¹) v = (ζ ⟨_, hg⟩ : ℂ) • v := hvζ ⟨_, hg⟩
    change ρ (g : G) (ρ u⁻¹ v) = (η g : ℂ) • ρ u⁻¹ v
    rw [← Module.End.mul_apply, ← map_mul, show (g : G) * u⁻¹ = u⁻¹ * (u * (g : G) * u⁻¹) by group,
      map_mul, Module.End.mul_apply, hv', hval g hg, map_smul]

set_option maxHeartbeats 900000 in
private theorem contains_same_corestriction_twist {n : ℕ}
    (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF)
    (S : Stratum 𝒪[F] F (Fin n → F)) (hS : S.IsSimple) (q : S.DefiningSequenceChoice)
    {j : ℕ} (hj : S.r = (j : ℤ) + 1)
    {θ : simpleHGroup S.chain S.n S.b q.tail (j + 1) →* ℂˣ}
    (hθ : θ ∈ simpleCharacters ψF S.chain S.n S.b q.tail j)
    (c p : S.chain.endFiltration (-((j + 1 : ℕ) : ℤ))) :
    let E := elementAlgebra S.b
    letI : Field E := hS.1.1.1.toField
    letI : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
    ∀ (s : TameCorestriction 𝒪[F] F E (Fin n → F)), s p = s c →
    ∀ π : SmoothRep.{0, uF, uπ} ℂ (GeneralLinear n F),
      ContainsAutCharacter π (traceTwistedCharacter ψF hψ S q j θ c) →
      ContainsAutCharacter π (traceTwistedCharacter ψF hψ S q j θ p) := by
  intro E s hsp π hπ
  let V := Fin n → F
  let A := Module.End F V
  let : Field E := hS.1.1.1.toField
  let : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
  let := S.chain.finiteDimensional
  let β := elementGenerator S.b
  have hEmb : subfieldEmbedding F E V β = S.b := subfieldEmbedding_elementGenerator S.b hS.1.1.1
  have hspc : s ((p : A) - (c : A)) = 0 := by
    change s.toLinearMap ((p : A) - (c : A)) = 0
    rw [map_sub, TameCorestriction.toLinearMap_apply, TameCorestriction.toLinearMap_apply, hsp, sub_self]
  have hpc : (p : A) - (c : A) ∈ S.chain.endFiltration (-S.r) := by
    rw [hj, ← Nat.cast_one (R := ℤ), ← Nat.cast_add]
    exact sub_mem p.2 c.2
  obtain ⟨y, _, hy⟩ := exists_adjoint_eq_of_corestriction_eq_zero S hS hEmb
    (adjoin_elementGenerator S.b) s hpc hspc
  have hrange : (p : A) - (c : A) ∈ (adjointMap F S.b).range := ⟨y, hy.symm⟩
  let r := finiteCriticalDepth S.chain S.n S.b
  have hpc' : (p : A) - (c : A) ∈ S.chain.endFiltration (r - ((j + 1 : ℕ) : ℤ) + -r) := by
    rw [show r - ((j + 1 : ℕ) : ℤ) + -r = -((j + 1 : ℕ) : ℤ) by abel]
    exact sub_mem p.2 c.2
  obtain ⟨x, hx, he⟩ := S.exists_adjoint_lift hS.1 criticalExponent_le_neg_finiteCriticalDepth
    (r - ((j + 1 : ℕ) : ℤ)) hpc' hrange
  obtain ⟨u, hp, _, hu, hval⟩ := positiveDepthTwistConjugation F V ψF hψ S hS q j hj θ hθ c x hx
  have hparam : (⟨_, hp⟩ : S.chain.endFiltration (-((j + 1 : ℕ) : ℤ))) = p := by
    apply Subtype.ext
    change (c : A) + adjointMap F S.b x = p
    rw [he]
    abel
  exact containsAutCharacter_of_conjugation π hu
    (fun g hg => (hval g hg).trans (congrArg (fun z => traceTwistedCharacter ψF hψ S q j θ z g) hparam)) hπ

variable {V : Type uV} [AddCommGroup V] [Module F V]

/-- The complementary trace dual reverses a filtration inclusion. -/
private theorem unitFiltration_le_of_endFiltration_le_dual (L M : LatticeChain 𝒪[F] F V)
    {m b : ℕ} (hm : 1 ≤ m)
    (h : L.endFiltration (1 - (m : ℤ)) ≤ M.endFiltration (1 - (b : ℤ))) :
    M.unitFiltration b ≤ L.unitFiltration m := by
  let := L.finiteDimensional
  intro g hg
  apply (L.mem_unitFiltration_of_sub_one_iff hm).mpr
  have hM : (g : Module.End F V) - 1 ∈ M.endFiltration (1 - (1 - (b : ℤ))) := by
    rw [show 1 - (1 - (b : ℤ)) = b by omega]
    exact hg.2.2
  have htr := (M.mem_endFiltration_iff_trace_mul _ _).mp hM
  have hl := (L.mem_endFiltration_iff_trace_mul (1 - (m : ℤ)) _).mpr
    (fun y hy => htr y (h hy))
  rwa [show 1 - (1 - (m : ℤ)) = m by omega] at hl

set_option maxHeartbeats 800000 in
private theorem exists_simple_on_normalized_chain (S : Stratum 𝒪[F] F V) (hS : S.IsSimple)
    (M : LatticeChain 𝒪[F] F V)
    (hM : letI := hS.1.1.1.toField
      ∀ a : (elementAlgebra S.b)ˣ, subfieldUnits F (elementAlgebra S.b) V a ∈ M.stabilizer)
    (r : ℤ) (hr : r * (S.chain.period : ℤ) ≤ S.r * (M.period : ℤ)) :
    ∃ T : Stratum 𝒪[F] F V, T.chain = M ∧ T.r = r ∧ T.b = S.b ∧ T.IsSimple := by
  let E := elementAlgebra S.b
  let : Field E := hS.1.1.1.toField
  let := S.chain.finiteDimensional
  let : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
  let β := elementGenerator S.b
  have hEmb : subfieldEmbedding F E V β = S.b := subfieldEmbedding_elementGenerator S.b hS.1.1.1
  obtain ⟨T, hTc, hTr, hTb, hT, _⟩ :=
    exists_simple_of_normalized S hS hEmb (adjoin_elementGenerator S.b) M hM hr
  exact ⟨T, hTc, hTr, hTb, hT⟩

omit [Module F V] in
/-- Apply nonsplit refinement using the given irreducible-power polynomial. -/
private theorem exists_refined_corestriction_stratum {E : Type*} [Field E] [Algebra F E]
    [FiniteDimensional F E] [Module E V]
    (D : Stratum (subfieldIntegers F E) E V) (hns : D.IsNonsplit) :
    ∃ C : Stratum (subfieldIntegers F E) E V, C.IsSimple ∧ C.r = C.n - 1 ∧
      D.coset ⊆ C.coset ∧ D.n * C.chain.period = C.n * D.chain.period := by
  let := LocalField.FiniteExtension.normedField F E
  let := LocalField.FiniteExtension.valuativeRel F E
  have := LocalField.FiniteExtension.isLocalField F E
  have := D.chain.finiteDimensional
  let φ := subfieldIntegerEquiv F E
  have hφ : ∀ a, algebraMap 𝒪[E] E (φ a) = algebraMap (subfieldIntegers F E) E a := fun _ => rfl
  have hφ' : ∀ a, algebraMap (subfieldIntegers F E) E (φ.symm a) = algebraMap 𝒪[E] E a := by
    intro a
    rw [← hφ, RingEquiv.apply_symm_apply]
  let D' := transferStratum D φ hφ
  let ψ := Ideal.quotientEquiv _ _ φ (map_jacobson_ringEquiv φ)
  obtain ⟨hfund, π, p, k, hmon, hirr, hk, he⟩ := hns
  have hD' : D'.IsNonsplit := by
    refine ⟨(isFundamental_transferStratum_iff D φ hφ).mpr hfund, transferPrime φ π,
      p.map (ψ : _ →+* _), k, hmon.map _, ?_, hk, ?_⟩
    · exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv ψ).toMulEquiv).mpr hirr
    · rw [fundamentalPolynomial_transferStratum D φ hφ Subtype.val_injective Subtype.val_injective,
        he, Polynomial.map_pow]
  obtain ⟨T, hT, hTr, hcos, hslope, _⟩ := nonsplitRefinement E V D' hD'
  let C := transferStratum T φ.symm hφ'
  refine ⟨C, isSimple_transferStratum T φ.symm hφ' hT, hTr, ?_, ?_⟩
  · rw [coset_transferStratum T φ.symm hφ', ← coset_transferStratum D φ hφ]
    exact hcos
  · rw [period_transferStratum T φ.symm hφ']
    rw [period_transferStratum D φ hφ] at hslope
    exact hslope

/-- Evaluate a twisted character on its own domain by the trace formula. -/
private theorem traceTwistedCharacter_val (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF)
    (S : Stratum 𝒪[F] F V) (q : S.DefiningSequenceChoice) (j : ℕ)
    (θ : simpleHGroup S.chain S.n S.b q.tail (j + 1) →* ℂˣ)
    (p : S.chain.endFiltration (-((j + 1 : ℕ) : ℤ)))
    (g : simpleHGroup S.chain S.n S.b q.tail (j + 1)) :
    (traceTwistedCharacter ψF hψ S q j θ p g : ℂ) =
      (θ g : ℂ) * elementCharacter (traceCharacter ψF) (p : Module.End F V)
        (g : (Module.End F V)ˣ) := by
  simp only [traceTwistedCharacter, MonoidHom.mul_apply, Units.val_mul, MonoidHom.comp_apply,
    filtrationTraceCharacter_apply]
  rfl

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem nonfundamentalDerivedCharacter : NonfundamentalDerivedCharacterStatement.{uF, uπ} := by
  intro F _ _ _ _ n ψF hψ S hS q j hj E θ hθ c s hnf π hπirr hπ
  classical
  let V := Fin n → F
  let A := Module.End F V
  let G := Aˣ
  let L := S.chain
  let m := j + 1
  let : Field E := hS.1.1.1.toField
  let : FiniteDimensional F E := L.finiteDimensional_subfield E
  let := L.finiteDimensional
  have hm : (m : ℤ) = S.r := by simpa [m] using hj.symm
  have hmpos : 0 < m := Nat.succ_pos j
  have hL := hS.1.1.2
  let D := L.corestrictedStratum hL s (m : ℤ) c
  obtain ⟨y, hy, hnil⟩ : ∃ y ∈ D.coset, IsNilpotent y := by
    by_contra! h
    exact hnf ⟨rfl, h⟩
  have hys : (y - s (c : A)).restrictScalars F ∈ L.endFiltration (-(m : ℤ) + 1) := by
    have h : (y - s (c : A)).restrictScalars F ∈ L.endFiltration (-((m : ℤ) - 1)) := hy
    rwa [show -((m : ℤ) - 1) = -(m : ℤ) + 1 by omega] at h
  have hsc : (s (c : A)).restrictScalars F ∈ L.endFiltration (-(m : ℤ)) := by
    have h : s (c : A) ∈ s '' (L.endFiltration (-(m : ℤ)) : Set A) := ⟨c, c.2, rfl⟩
    rw [(tameCorestriction F V E).2.2 s L hL (-(m : ℤ))] at h
    exact h
  obtain ⟨M, r, hM, hcoset, hrel, _⟩ :=
    exists_compatible_chain_of_isNilpotent L hL hsc hnil hys
  let b := (-r).toNat
  have hbr : -(b : ℤ) ≤ r := by dsimp [b]; omega
  have hdepth : (b : ℤ) * (L.period : ℤ) < S.r * (M.period : ℤ) := by
    rw [← hm]
    by_cases hr : r ≤ 0
    · have hbr' : (b : ℤ) = -r := Int.toNat_of_nonneg (neg_nonneg.mpr hr)
      rw [hbr']
      nlinarith only [hrel]
    · have hb : b = 0 := by dsimp [b]; omega
      rw [hb, Nat.cast_zero, zero_mul]
      exact mul_pos (by exact_mod_cast hmpos) (by exact_mod_cast M.period_pos)
  have hsrc' : (s (c : A)).restrictScalars F ∈ M.endFiltration r := by
    apply hcoset
    simp
  have hsc' := M.endFiltration_antitone hbr hsrc'
  have hP : L.endFiltration (1 - (m : ℤ)) ≤ M.endFiltration (-(b : ℤ)) := by
    apply endFiltration_le_of_restrict_le L M hL hM
    intro w hw
    have hw' : ((w + s (c : A)) - s (c : A)).restrictScalars F ∈ L.endFiltration (-(m : ℤ) + 1) := by
      rw [add_sub_cancel_right, add_comm]
      exact hw
    have h := sub_mem (hcoset (w + s (c : A)) hw') hsrc'
    rw [LinearMap.restrictScalars_add, add_sub_cancel_right] at h
    exact M.endFiltration_antitone hbr h
  have hU : M.unitFiltration (b + 1) ≤ L.unitFiltration m :=
    unitFiltration_le_of_endFiltration_le_dual L M hmpos (by
      rw [show 1 - ((b + 1 : ℕ) : ℤ) = -(b : ℤ) by omega]
      exact hP)
  obtain ⟨p₀, hpL, hpM, hp⟩ :=
    exists_corestriction_eq_of_mem (E := E) L M hL hM s (b := (c : A)) c.2 hsc'
  let p : L.endFiltration (-(m : ℤ)) := ⟨p₀, hpL⟩
  have hπp := contains_same_corestriction_twist ψF hψ S hS q hj hθ c p s hp π hπ
  obtain ⟨T, hTM, hTr, hTb, hT⟩ := exists_simple_on_normalized_chain S hS M hM b hdepth.le
  obtain ⟨q', -, -⟩ := Stratum.exists_exact_definingSequenceChoice pureStratumSimpleApproximation T hT
  have hcross : b * S.chain.period < (j + 1) * T.chain.period := by
    rw [hTM]
    rw [← hm] at hdepth
    exact_mod_cast hdepth
  obtain ⟨χ, hχ, hχθ⟩ := simpleCharacterTransferLowerIndex F V ψF hψ S T j b hTb.symm
    (by omega) hTr hS hT hcross q q' θ hθ
  let K := simpleHGroup T.chain T.n T.b q'.tail (b + 1)
  have hKU : K ≤ M.unitFiltration (b + 1) := by
    rw [← hTM]
    exact simpleHGroup_le_unitFiltration _ _ _ _ _
  have hπχ := positiveDepthCharacterPropagation_of_finiteIndex F n ψF hψ S hS q j hj θ hθ p π hπirr hπp
    K (hKU.trans hU) χ (by
      intro g hg
      have ht := elementCharacter_eq_one_of_depth M ψF hψ hpM (by omega) (hKU g.2)
      obtain ⟨_, _, hv⟩ := hχθ ⟨g, hg, g.2⟩
      apply Units.ext
      rw [traceTwistedCharacter_val]
      change (χ g : ℂ) =
        (θ ⟨(g : G), hg⟩ : ℂ) * elementCharacter (traceCharacter ψF) p₀ (g : G)
      rw [ht, mul_one]
      simpa only [mul_one] using hv.symm)
  refine ⟨T, ⟨hT, hTr.symm ▸ Int.natCast_nonneg b, q', ?_⟩, ?_⟩
  · rw [hTr, Int.toNat_natCast]
    exact ⟨χ, hχ, hπχ⟩
  · rw [hTr, hTM]
    exact hdepth

set_option maxHeartbeats 2800000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem nonsplitDerivedCharacter : NonsplitDerivedCharacterStatement.{uF, uπ} := by
  intro F _ _ _ _ n ψF hψ S hS q j hj E θ hθ c s hns π hπirr hπ
  classical
  let V := Fin n → F
  let A := Module.End F V
  let G := Aˣ
  let L := S.chain
  let m := j + 1
  let : Field E := hS.1.1.1.toField
  let : FiniteDimensional F E := L.finiteDimensional_subfield E
  let := L.finiteDimensional
  have hm : (m : ℤ) = S.r := by simpa [m] using hj.symm
  have hmpos : 0 < m := Nat.succ_pos j
  have hL := hS.1.1.2
  let D := L.corestrictedStratum hL s (m : ℤ) c
  obtain ⟨C, hC, hCr, hcos, hslope⟩ :=
    exists_refined_corestriction_stratum (E := E) D hns
  let M := liftChain C.chain
  have hM : ∀ a : Eˣ, subfieldUnits F E V a ∈ M.stabilizer := liftChain_normalized C.chain
  have hClat (i : ℤ) : (C.chain.lattice i : Set V) = M.lattice i := rfl
  have hCpos : 0 < C.n := by
    have hpos : 0 < (m : ℤ) * (C.chain.period : ℤ) :=
      mul_pos (by exact_mod_cast hmpos) (by exact_mod_cast C.chain.period_pos)
    change (m : ℤ) * (C.chain.period : ℤ) = C.n * (D.chain.period : ℤ) at hslope
    rw [hslope] at hpos
    exact pos_of_mul_pos_left hpos (Int.natCast_nonneg D.chain.period)
  let k := (C.n - 1).toNat
  let b := k + 1
  have hCk : C.r = (k : ℤ) := by
    rw [hCr]
    exact (Int.toNat_of_nonneg (by omega : 0 ≤ C.n - 1)).symm
  have hb : (b : ℤ) = C.n := by dsimp [b]; omega
  have hLp : L.period = subfieldRamificationIndex F E * D.chain.period := by
    rw [← liftChain_period D.chain]
    symm
    exact L.period_unique fun i => (liftChain D.chain).lattice_add_period i
  have hMp : M.period = subfieldRamificationIndex F E * C.chain.period := liftChain_period C.chain
  have hdepth : (b : ℤ) * (L.period : ℤ) = S.r * (M.period : ℤ) := by
    rw [hb, hLp, hMp, ← hm]
    push_cast
    change (m : ℤ) * (C.chain.period : ℤ) = C.n * (D.chain.period : ℤ) at hslope
    calc
      _ = (subfieldRamificationIndex F E : ℤ) * (C.n * (D.chain.period : ℤ)) := by ring
      _ = (subfieldRamificationIndex F E : ℤ) * ((m : ℤ) * (C.chain.period : ℤ)) := by rw [hslope]
      _ = _ := by ring
  have hDself : s (c : A) ∈ D.coset := by
    change s (c : A) - s (c : A) ∈ D.chain.endFiltration (-D.r)
    simp
  have hscDiff : s (c : A) - C.b ∈ C.chain.endFiltration (-C.r) := hcos hDself
  have hCneg : -C.r = 1 - (b : ℤ) := by rw [hCr, hb]; ring
  have hscM : (s (c : A)).restrictScalars F ∈ M.endFiltration (-(b : ℤ)) := by
    apply (mem_endFiltration_restrictScalars hClat).mp
    have hCb : C.b ∈ C.chain.endFiltration (-(b : ℤ)) :=
      mem_endFiltration_of_le_valuation_subfield C.chain (by
        rw [hb]
        exact_mod_cast C.valuation_ge)
    have hs := add_mem (C.chain.endFiltration_antitone (by omega : -(b : ℤ) ≤ -C.r) hscDiff) hCb
    rwa [sub_add_cancel] at hs
  have hP : L.endFiltration (1 - (m : ℤ)) ≤ M.endFiltration (1 - (b : ℤ)) := by
    apply endFiltration_le_of_restrict_le (E := E) L M hL hM
    intro w hw
    have hwD : w ∈ D.chain.endFiltration (-D.r) := by
      change w.restrictScalars F ∈ L.endFiltration (-((m : ℤ) - 1))
      rwa [show -((m : ℤ) - 1) = 1 - (m : ℤ) by ring]
    have hws : w + s (c : A) ∈ D.coset := by
      change w + s (c : A) - s (c : A) ∈ D.chain.endFiltration (-D.r)
      rwa [add_sub_cancel_right]
    have hsum : w + s (c : A) - C.b ∈ C.chain.endFiltration (-C.r) := hcos hws
    have h := sub_mem hsum hscDiff
    rw [sub_sub_sub_cancel_right, add_sub_cancel_right, hCneg] at h
    exact (mem_endFiltration_restrictScalars hClat).mp h
  have hUunits := unitFiltration_le_of_endFiltration_le_dual L M hmpos hP
  obtain ⟨p₀, hpL, hpM, hp⟩ :=
    exists_corestriction_eq_of_mem (E := E) L M hL hM s (b := (c : A)) c.2 hscM
  let p : L.endFiltration (-(m : ℤ)) := ⟨p₀, hpL⟩
  have hπp := contains_same_corestriction_twist ψF hψ S hS q hj hθ c p s hp π hπ
  obtain ⟨U, hUM, hUr, hUb, hU⟩ := exists_simple_on_normalized_chain S hS M hM b hdepth.le
  let β := elementGenerator S.b
  have hEmb : subfieldEmbedding F E V β = S.b := subfieldEmbedding_elementGenerator S.b hS.1.1.1
  have hspM : (s p₀).restrictScalars F ∈ M.endFiltration (-(b : ℤ)) := hp.symm ▸ hscM
  have hspC := (mem_endFiltration_restrictScalars hClat).mpr hspM
  let D' : Stratum (subfieldIntegers F E) E V :=
    ⟨C.chain, b, k, s p₀, by dsimp [b]; omega, by
      exact_mod_cast le_valuation_of_mem_subfield C.chain hspC⟩
  have hD' : U.IsDerivedStratum E p₀ s D' := by
    refine ⟨hU, ⟨β, hEmb.trans hUb.symm, adjoin_elementGenerator S.b⟩, ?_, ?_, hUr.symm, ?_, rfl⟩
    · rw [hUM, hUr]
      exact hpM
    · intro i
      rw [hUM]
      exact hClat i
    · change (k : ℤ) = U.r - 1
      rw [hUr]
      simp [b]
  have hD'C : D'.Equivalent C := by
    unfold Stratum.Equivalent Stratum.coset
    ext x
    change x - s p₀ ∈ C.chain.endFiltration (-(k : ℤ)) ↔ x - C.b ∈ C.chain.endFiltration (-C.r)
    rw [← hCk, hp]
    constructor
    · intro hx
      have h := add_mem hx hscDiff
      rwa [sub_add_sub_cancel] at h
    · intro hx
      have h := sub_mem hx hscDiff
      rwa [sub_sub_sub_cancel_right] at h
  obtain ⟨T, hTU, hTN, hTr', hT, hTcos, _⟩ :=
    refinement_aux (C := C) hD' rfl hCk hD'C hC _ rfl
  have hTr : T.r = (k : ℤ) := by rw [hTr', hUr]; simp [b]
  have hδ : T.b - (U.b + p₀) ∈ M.endFiltration (1 - (b : ℤ)) := by
    have hself : T.b ∈ T.coset := by
      show T.b - T.b ∈ T.chain.endFiltration (-T.r)
      simp
    rw [hTcos, hUM, hUr] at hself
    exact hself
  have hsum : T.b - U.b = p₀ + (T.b - (U.b + p₀)) := by abel
  have hCoeff : T.b - U.b ∈ T.chain.endFiltration (-((k + 1 : ℕ) : ℤ)) := by
    rw [hTU, hUM, hsum]
    exact add_mem hpM (M.endFiltration_antitone (by omega) hδ)
  obtain ⟨qU, -, -⟩ := Stratum.exists_exact_definingSequenceChoice pureStratumSimpleApproximation U hU
  obtain ⟨qT, -, -⟩ := Stratum.exists_exact_definingSequenceChoice pureStratumSimpleApproximation T hT
  let W := U.atDepth k (hTN ▸ hTr ▸ T.r_lt_n)
  have hW : W.IsSimple := ⟨hU.1, hU.2.trans_le (WithBot.coe_le_coe.mpr (by
    change -U.r ≤ -(k : ℤ)
    rw [hUr]
    dsimp [b]
    omega))⟩
  let qW := qU.reindex (S := U) (S' := W) rfl rfl rfl hW
  have hlt : (k : ℤ) * (L.period : ℤ) < S.r * (M.period : ℤ) := by
    rw [← hdepth]
    exact mul_lt_mul_of_pos_right (by dsimp [b]; omega) (by exact_mod_cast L.period_pos)
  have hcross : k * S.chain.period < (j + 1) * U.chain.period := by
    rw [hUM]
    rw [← hm] at hlt
    exact_mod_cast hlt
  let H := simpleHGroup L S.n S.b q.tail m
  let K := simpleHGroup U.chain U.n U.b qU.tail b
  obtain ⟨χ, hχ, hχθ⟩ : ∃ χ ∈ simpleCharacters ψF U.chain U.n U.b qU.tail k,
      characterAgreesOn (H ⊓ K) θ χ (fun _ => 1) := by
    have h := simpleCharacterTransferLowerIndex F V ψF hψ S W j k hUb.symm
      (by omega) rfl hS hW hcross q qW θ hθ
    have hq : qW.tail = qU.tail :=
      Stratum.DefiningSequenceChoice.reindex_tail (S := U) (S' := W) rfl rfl rfl hW qU
    change ∃ χ ∈ simpleCharacters ψF U.chain U.n U.b qW.tail k,
      characterAgreesOn (H ⊓ simpleHGroup U.chain U.n U.b qW.tail b) θ χ (fun _ => 1) at h
    rwa [hq] at h
  let pU : U.chain.endFiltration (-(b : ℤ)) := ⟨p₀, hUM.symm ▸ hpM⟩
  let ξ := traceTwistedCharacter ψF hψ U qU k χ pU
  have hKU : K ≤ M.unitFiltration b := by rw [← hUM]; exact simpleHGroup_le_unitFiltration _ _ _ _ _
  have hπξ : ContainsAutCharacter π ξ :=
    positiveDepthCharacterPropagation_of_finiteIndex F n ψF hψ S hS q j hj θ hθ p π hπirr hπp
      K (hKU.trans hUunits) ξ (by
        intro g hg
        obtain ⟨_, _, he⟩ := hχθ ⟨g, hg, g.2⟩
        apply Units.ext
        change (traceTwistedCharacter ψF hψ U qU k χ pU g : ℂ) =
          (traceTwistedCharacter ψF hψ S q j θ p ⟨(g : G), hg⟩ : ℂ)
        rw [traceTwistedCharacter_val, traceTwistedCharacter_val]
        simp only [mul_one] at he
        exact congrArg (· * elementCharacter (traceCharacter ψF) p₀ (g : G)) he.symm)
  obtain ⟨hGroup, _, hChar⟩ := twist_correspondence ψF simpleCharacterChoice
    simpleCharacterRestrictionTheorem hψ k U T hTU.symm hTN.symm hUr hTr hU hT hCoeff qT qU
  obtain ⟨η, hη, hηχ⟩ := hChar χ hχ
  have hπη : ContainsAutCharacter π η := by
    obtain ⟨v, hv, hvξ⟩ := hπξ
    refine ⟨v, hv, fun g => ?_⟩
    have hg : (g : G) ∈ K := by
      change (g : G) ∈ simpleHGroup U.chain U.n U.b qU.tail (k + 1)
      rw [← hGroup]
      exact g.2
    have hval := hηχ (g : G) g.2 hg
    have ht := elementCharacter_eq_one_of_depth M ψF hψ hδ (by omega) (hKU hg)
    rw [hsum, elementCharacter_add, ht, mul_one] at hval
    have hξ : (ξ ⟨(g : G), hg⟩ : ℂ) = (η g : ℂ) := by
      rw [show (ξ ⟨(g : G), hg⟩ : ℂ) =
        (χ ⟨(g : G), hg⟩ : ℂ) * elementCharacter (traceCharacter ψF) p₀ (g : G) from
        traceTwistedCharacter_val ψF hψ U qU k χ pU ⟨_, hg⟩]
      exact hval.symm
    simpa only [hξ] using hvξ ⟨(g : G), hg⟩
  refine ⟨T, ⟨hT, hTr.symm ▸ Int.natCast_nonneg k, qT, ?_⟩, ?_⟩
  · rw [hTr, Int.toNat_natCast]
    exact ⟨η, hη, hπη⟩
  · rw [hTr, hTU, hUM]
    exact hlt

end Langlands.BushnellKutzko
