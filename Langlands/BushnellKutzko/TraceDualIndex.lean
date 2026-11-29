import Langlands.BushnellKutzko.BetaExtensionTwist.TraceLattice
import Langlands.BushnellKutzko.BetaExtensionTwist.QuotientPairing
import Langlands.BushnellKutzko.LatticeIndexRatio
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Indices of maximal-ideal trace duals -/

noncomputable section

open ValuativeRel

namespace Langlands.BushnellKutzko

universe uK uV

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {V : Type uV} [AddCommGroup V] [Module K V]

local notation "A" => Module.End K V
local notation "tr" => LinearMap.trace K V

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem smul_eq_algebraMap_smul (a : 𝒪[K]) (x : A) : a • x = (a : K) • x := rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem trace_mul_integer_smul (a : 𝒪[K]) (x y : A) :
    tr (x * (a • y)) = (a : K) * tr (x * y) := by
  rw [smul_eq_algebraMap_smul, mul_smul_comm, map_smul, smul_eq_mul]

private theorem mem_maximalIdealInField_iff_mem {t : K} (ht : t ∈ 𝒪[K]) :
    t ∈ maximalIdealInField 𝒪[K] K ↔ (⟨t, ht⟩ : 𝒪[K]) ∈ 𝓂[K] := by
  constructor
  · rintro ⟨a, ha, hat⟩
    have : a = ⟨t, ht⟩ := Subtype.ext hat
    rwa [← this]
  · intro h
    exact ⟨_, h, rfl⟩

/-- When `𝔪P' ⊆ P`, the trace pairing of the dual of `P` with `P'` is integral. -/
theorem trace_mul_mem_integer_of_smul_le {P P' : Submodule 𝒪[K] A}
    (hstep : 𝓂[K] • P' ≤ P) {x y : A} (hx : x ∈ traceLatticeDual P) (hy : y ∈ P') :
    tr (x * y) ∈ 𝒪[K] := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hϖm : ϖ ∈ 𝓂[K] := (IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
  have hmem : ϖ • y ∈ P := hstep (Submodule.smul_mem_smul hϖm hy)
  have h := mem_traceLatticeDual.mp hx _ hmem
  rw [trace_mul_integer_smul, mem_maximalIdealInField_iff hϖ] at h
  obtain ⟨a, ha⟩ := h
  have hϖ0 : ((ϖ : 𝒪[K]) : K) ≠ 0 := by
    intro h0
    exact hϖ.ne_zero (Subtype.ext h0)
  have heq : (a : K) = tr (x * y) := mul_left_cancel₀ hϖ0 ha
  rw [← heq]
  exact a.property

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- A quotient of a finitely generated lattice by a sublattice containing its multiple by an
ideal of finite colength is finite. -/
theorem finiteIndex_of_ideal_smul_le (I : Ideal 𝒪[K]) [Finite (𝒪[K] ⧸ I)]
    {P P' : Submodule 𝒪[K] A} (hfg : P'.FG) (hstep : I • P' ≤ P) :
    (P.toAddSubgroup.addSubgroupOf P'.toAddSubgroup).FiniteIndex := by
  let T := P.comap P'.subtype
  let Q := P' ⧸ T
  have hann : Module.IsTorsionBySet 𝒪[K] Q (I : Set 𝒪[K]) :=
    (Module.isTorsionBySet_quotient_iff _ _).mpr fun x a ha =>
      hstep (Submodule.smul_mem_smul ha x.2)
  let := hann.module
  have : IsScalarTower 𝒪[K] (𝒪[K] ⧸ I) Q := hann.isScalarTower
  have : Module.Finite 𝒪[K] P' := Module.Finite.iff_fg.mpr hfg
  have : Module.Finite (𝒪[K] ⧸ I) Q := Module.Finite.of_restrictScalars_finite 𝒪[K] _ _
  have hQ : Finite Q := Module.finite_of_finite (𝒪[K] ⧸ I)
  have : Finite (P'.toAddSubgroup ⧸ P.toAddSubgroup.addSubgroupOf P'.toAddSubgroup) := hQ
  exact AddSubgroup.finiteIndex_of_finite_quotient

/-- A quotient of a finitely generated lattice by a sublattice containing its maximal-ideal
multiple is finite. -/
theorem finiteIndex_of_smul_le {P P' : Submodule 𝒪[K] A} (hfg : P'.FG)
    (hstep : 𝓂[K] • P' ≤ P) :
    (P.toAddSubgroup.addSubgroupOf P'.toAddSubgroup).FiniteIndex := by
  have : Finite (𝒪[K] ⧸ 𝓂[K]) := inferInstanceAs (Finite (IsLocalRing.ResidueField 𝒪[K]))
  exact finiteIndex_of_ideal_smul_le 𝓂[K] hfg hstep

/-- The relative index of lattices is finite when a power of the maximal ideal moves the
larger lattice into the smaller. -/
theorem relIndex_ne_zero_of_pow_smul_le {P P' : Submodule 𝒪[K] A} (hfg : P'.FG) {N : ℕ}
    (hN : 𝓂[K] ^ N • P' ≤ P) : P.toAddSubgroup.relIndex P'.toAddSubgroup ≠ 0 :=
  (finiteIndex_of_ideal_smul_le (𝓂[K] ^ N) hfg hN).index_ne_zero

/-- The integral trace pairing of an element of the dual of `P` with `P'`. -/
def integralTrace {P P' : Submodule 𝒪[K] A} (hstep : 𝓂[K] • P' ≤ P)
    (x : traceLatticeDual P) : P' →+ 𝒪[K] where
  toFun y := ⟨tr ((x : A) * (y : A)), trace_mul_mem_integer_of_smul_le hstep x.2 y.2⟩
  map_zero' := Subtype.ext (by simp)
  map_add' y z := Subtype.ext (by simp [mul_add])

/-- The residue pairing between the dual of `P` and `P'`. -/
def residuePairing {P P' : Submodule 𝒪[K] A} (hstep : 𝓂[K] • P' ≤ P)
    (χ : AddChar (IsLocalRing.ResidueField 𝒪[K]) ℂ) :
    traceLatticeDual P →+ AddChar P' ℂ where
  toFun x := χ.compAddMonoidHom
    ((IsLocalRing.residue 𝒪[K]).toAddMonoidHom.comp (integralTrace hstep x))
  map_zero' := by
    ext y
    have : integralTrace hstep (0 : traceLatticeDual P) y = 0 := Subtype.ext (by simp [integralTrace])
    simp [this]
  map_add' x x' := by
    ext y
    have : integralTrace hstep (x + x') y = integralTrace hstep x y + integralTrace hstep x' y :=
      Subtype.ext (by simp [integralTrace, add_mul])
    simp [this, AddChar.map_add_eq_mul]

theorem residuePairing_apply {P P' : Submodule 𝒪[K] A} (hstep : 𝓂[K] • P' ≤ P)
    (χ : AddChar (IsLocalRing.ResidueField 𝒪[K]) ℂ) (x : traceLatticeDual P) (y : P') :
    residuePairing hstep χ x y = χ (IsLocalRing.residue 𝒪[K]
      ⟨tr ((x : A) * (y : A)), trace_mul_mem_integer_of_smul_le hstep x.2 y.2⟩) := rfl

/-- The integral trace pairing of the dual of `P` with a fixed element of `P'`. -/
def integralTraceFlip {P P' : Submodule 𝒪[K] A} (hstep : 𝓂[K] • P' ≤ P)
    (y : P') : traceLatticeDual P →+ 𝒪[K] where
  toFun x := ⟨tr ((x : A) * (y : A)), trace_mul_mem_integer_of_smul_le hstep x.2 y.2⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x z := Subtype.ext (by simp [add_mul])

/-- The residue pairing with the arguments exchanged. -/
def residuePairingFlip {P P' : Submodule 𝒪[K] A} (hstep : 𝓂[K] • P' ≤ P)
    (χ : AddChar (IsLocalRing.ResidueField 𝒪[K]) ℂ) :
    P' →+ AddChar (traceLatticeDual P) ℂ where
  toFun y := χ.compAddMonoidHom
    ((IsLocalRing.residue 𝒪[K]).toAddMonoidHom.comp (integralTraceFlip hstep y))
  map_zero' := by
    ext x
    have : integralTraceFlip hstep (0 : P') x = 0 := Subtype.ext (by simp [integralTraceFlip])
    simp [this]
  map_add' y y' := by
    ext x
    have : integralTraceFlip hstep (y + y') x =
        integralTraceFlip hstep y x + integralTraceFlip hstep y' x :=
      Subtype.ext (by simp [integralTraceFlip, mul_add])
    simp [this, AddChar.map_add_eq_mul]

theorem residuePairingFlip_apply {P P' : Submodule 𝒪[K] A} (hstep : 𝓂[K] • P' ≤ P)
    (χ : AddChar (IsLocalRing.ResidueField 𝒪[K]) ℂ) (y : P') (x : traceLatticeDual P) :
    residuePairingFlip hstep χ y x = χ (IsLocalRing.residue 𝒪[K]
      ⟨tr ((x : A) * (y : A)), trace_mul_mem_integer_of_smul_le hstep x.2 y.2⟩) := rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem trace_integer_smul_mul (a : 𝒪[K]) (x y : A) :
    tr ((a • x) * y) = (a : K) * tr (x * y) := by
  rw [smul_eq_algebraMap_smul, smul_mul_assoc, map_smul, smul_eq_mul]

/-- The dual of `P` modulo the dual of `P'` is again killed by the maximal ideal. -/
theorem smul_traceLatticeDual_le {P P' : Submodule 𝒪[K] A} (hstep : 𝓂[K] • P' ≤ P) :
    𝓂[K] • traceLatticeDual P ≤ traceLatticeDual P' := by
  rw [Submodule.smul_le]
  intro m hm x hx
  rw [mem_traceLatticeDual]
  intro y hy
  have hint := trace_mul_mem_integer_of_smul_le hstep hx hy
  rw [trace_integer_smul_mul]
  have hprod : (m : K) * tr (x * y) ∈ 𝒪[K] := mul_mem m.2 hint
  rw [mem_maximalIdealInField_iff_mem hprod]
  have : (⟨(m : K) * tr (x * y), hprod⟩ : 𝒪[K]) = m * ⟨tr (x * y), hint⟩ := rfl
  rw [this]
  exact Ideal.mul_mem_right _ _ hm

private theorem residue_ne_zero_contra {t : 𝒪[K]} (ht : t ∉ 𝓂[K])
    (χ : AddChar (IsLocalRing.ResidueField 𝒪[K]) ℂ) (hχ : χ 1 ≠ 1)
    (h : ∀ a : 𝒪[K], χ (IsLocalRing.residue 𝒪[K] (a * t)) = 1) : False := by
  obtain ⟨u, rfl⟩ := (IsLocalRing.notMem_maximalIdeal.mp ht)
  apply hχ
  have := h (↑u⁻¹)
  rwa [Units.inv_mul, map_one] at this

/-- For nested lattices with `𝔪P' ⊆ P`, duality reverses the relative index. -/
theorem relIndex_traceLatticeDual_of_smul_le [FiniteDimensional K V]
    {P P' : Submodule 𝒪[K] A} (hP : P.FG) (hP' : P'.FG)
    (hPd : (traceLatticeDual P).FG) (hstep : 𝓂[K] • P' ≤ P) :
    (traceLatticeDual P').toAddSubgroup.relIndex (traceLatticeDual P).toAddSubgroup =
      P.toAddSubgroup.relIndex P'.toAddSubgroup := by
  obtain ⟨χ, hχ⟩ :=
    (AddChar.exists_apply_ne_zero (a := (1 : IsLocalRing.ResidueField 𝒪[K]))).mpr one_ne_zero
  have hdstep := smul_traceLatticeDual_le hstep
  have hfin₁ := finiteIndex_of_smul_le hP' hstep
  have hfin₂ := finiteIndex_of_smul_le hPd hdstep
  let b := residuePairing hstep χ
  let U : AddSubgroup (traceLatticeDual P) :=
    (traceLatticeDual P').toAddSubgroup.addSubgroupOf (traceLatticeDual P).toAddSubgroup
  let W : AddSubgroup P' := P.toAddSubgroup.addSubgroupOf P'.toAddSubgroup
  have hU : ∀ x ∈ U, b x = 0 := by
    intro x hx
    ext y
    rw [residuePairing_apply, AddChar.zero_apply]
    have hm := (mem_maximalIdealInField_iff_mem
      (trace_mul_mem_integer_of_smul_le hstep x.2 y.2)).mp
      (mem_traceLatticeDual.mp hx _ y.2)
    rw [(IsLocalRing.residue_eq_zero_iff _).mpr hm, AddChar.map_zero_eq_one]
  have hW : ∀ x y, y ∈ W → b x y = 1 := by
    intro x y hy
    rw [residuePairing_apply]
    have hm := (mem_maximalIdealInField_iff_mem
      (trace_mul_mem_integer_of_smul_le hstep x.2 y.2)).mp
      (mem_traceLatticeDual.mp x.2 _ hy)
    rw [(IsLocalRing.residue_eq_zero_iff _).mpr hm, AddChar.map_zero_eq_one]
  have hker : ∀ x, (∀ y, b x y = 1) → x ∈ U := by
    intro x hx
    change (x : A) ∈ traceLatticeDual P'
    rw [mem_traceLatticeDual]
    intro y hy
    have hint := trace_mul_mem_integer_of_smul_le hstep x.2 hy
    rw [mem_maximalIdealInField_iff_mem hint]
    by_contra hnot
    refine residue_ne_zero_contra hnot χ hχ fun a => ?_
    have := hx ⟨a • y, P'.smul_mem a hy⟩
    rw [residuePairing_apply] at this
    convert this using 3
    apply Subtype.ext
    change (a : K) * tr ((x : A) * y) = tr ((x : A) * (a • y))
    rw [trace_mul_integer_smul]
  have h₁ : U.index ≤ W.index := index_le_of_quotientCharacterPairing U W b hU hW hker
  let b' := residuePairingFlip hstep χ
  have hU' : ∀ y ∈ W, b' y = 0 := by
    intro y hy
    ext x
    rw [residuePairingFlip_apply, AddChar.zero_apply]
    have hm := (mem_maximalIdealInField_iff_mem
      (trace_mul_mem_integer_of_smul_le hstep x.2 y.2)).mp
      (mem_traceLatticeDual.mp x.2 _ hy)
    rw [(IsLocalRing.residue_eq_zero_iff _).mpr hm, AddChar.map_zero_eq_one]
  have hW' : ∀ y x, x ∈ U → b' y x = 1 := by
    intro y x hx
    rw [residuePairingFlip_apply]
    have hm := (mem_maximalIdealInField_iff_mem
      (trace_mul_mem_integer_of_smul_le hstep x.2 y.2)).mp
      (mem_traceLatticeDual.mp hx _ y.2)
    rw [(IsLocalRing.residue_eq_zero_iff _).mpr hm, AddChar.map_zero_eq_one]
  have hker' : ∀ y, (∀ x, b' y x = 1) → y ∈ W := by
    intro y hy
    change (y : A) ∈ P
    rw [← traceLatticeDual_dual_of_fg hP, mem_traceLatticeDual]
    intro x hx
    have hint := trace_mul_mem_integer_of_smul_le hstep hx y.2
    rw [LinearMap.trace_mul_comm, mem_maximalIdealInField_iff_mem hint]
    by_contra hnot
    refine residue_ne_zero_contra hnot χ hχ fun a => ?_
    have := hy ⟨a • x, (traceLatticeDual P).smul_mem a hx⟩
    rw [residuePairingFlip_apply] at this
    convert this using 3
    apply Subtype.ext
    change (a : K) * tr (x * (y : A)) = tr ((a • x) * (y : A))
    rw [trace_integer_smul_mul]
  have h₂ : W.index ≤ U.index := index_le_of_quotientCharacterPairing W U b' hU' hW' hker'
  exact le_antisymm h₁ h₂

/-- For nested lattices with `𝔪^N P' ⊆ P`, duality reverses the relative index,
which is finite. -/
theorem relIndex_traceLatticeDual_of_uniformizerPower_le [FiniteDimensional K V] {P : Submodule 𝒪[K] A}
    (hP : P.FG) (hPd : (traceLatticeDual P).FG) (N : ℕ) :
    ∀ {P' : Submodule 𝒪[K] A}, P ≤ P' → P'.FG → 𝓂[K] ^ N • P' ≤ P →
      (traceLatticeDual P').toAddSubgroup.relIndex (traceLatticeDual P).toAddSubgroup =
        P.toAddSubgroup.relIndex P'.toAddSubgroup ∧
      P.toAddSubgroup.relIndex P'.toAddSubgroup ≠ 0 := by
  induction N with
  | zero =>
    intro P' hle _ hN
    rw [pow_zero, Submodule.one_smul] at hN
    have he : P' = P := le_antisymm hN hle
    subst he
    simp
  | succ N ih =>
    intro P' hle hP' hN
    let Q := P ⊔ 𝓂[K] • P'
    have hPQ : P ≤ Q := le_sup_left
    have hQP' : Q ≤ P' := sup_le hle Submodule.smul_le_right
    have hQ : Q.FG := Submodule.FG.of_le hP' hQP'
    have hQstep : 𝓂[K] • P' ≤ Q := le_sup_right
    have hQd : (traceLatticeDual Q).FG :=
      Submodule.FG.of_le hPd (traceLatticeDual_antitone hPQ)
    have hNQ : 𝓂[K] ^ N • Q ≤ P := by
      rw [Submodule.smul_sup]
      refine sup_le Submodule.smul_le_right ?_
      rw [← Submodule.mul_smul, ← pow_succ]
      exact hN
    obtain ⟨h₁, h₁'⟩ := ih hPQ hQ hNQ
    have h₂ := relIndex_traceLatticeDual_of_smul_le hQ hP' hQd hQstep
    have h₂' : Q.toAddSubgroup.relIndex P'.toAddSubgroup ≠ 0 :=
      (finiteIndex_of_smul_le hP' hQstep).index_ne_zero
    have hdQP : traceLatticeDual Q ≤ traceLatticeDual P := traceLatticeDual_antitone hPQ
    have hdP'Q : traceLatticeDual P' ≤ traceLatticeDual Q := traceLatticeDual_antitone hQP'
    rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ (show P.toAddSubgroup ≤ Q.toAddSubgroup from hPQ)
        (show Q.toAddSubgroup ≤ P'.toAddSubgroup from hQP'),
      ← AddSubgroup.relIndex_mul_relIndex _ _ _
        (show (traceLatticeDual P').toAddSubgroup ≤ (traceLatticeDual Q).toAddSubgroup from hdP'Q)
        (show (traceLatticeDual Q).toAddSubgroup ≤ (traceLatticeDual P).toAddSubgroup from hdQP),
      h₁, h₂]
    exact ⟨mul_comm _ _, mul_ne_zero h₁' h₂'⟩

/-- Trace duality reverses generalized indices of lattices which are commensurable at a
uniform depth. -/
theorem indexRatio_traceLatticeDual [FiniteDimensional K V] {P₁ P₂ : Submodule 𝒪[K] A}
    (h₁ : P₁.FG) (h₂ : P₂.FG) (hd₁ : (traceLatticeDual P₁).FG)
    (hd₂ : (traceLatticeDual P₂).FG) {N : ℕ} (hN₁ : 𝓂[K] ^ N • P₁ ≤ P₁ ⊓ P₂)
    (hN₂ : 𝓂[K] ^ N • P₂ ≤ P₁ ⊓ P₂) :
    indexRatio P₁.toAddSubgroup P₂.toAddSubgroup =
      indexRatio (traceLatticeDual P₂).toAddSubgroup (traceLatticeDual P₁).toAddSubgroup := by
  let D := P₁ ⊓ P₂
  have hD : D.FG := Submodule.FG.of_le h₁ inf_le_left
  have hdD : traceLatticeDual D = traceLatticeDual P₁ ⊔ traceLatticeDual P₂ :=
    traceLatticeDual_inf_of_fg h₁ h₂ hd₁ hd₂
  have hDd : (traceLatticeDual D).FG := hdD ▸ hd₁.sup hd₂
  obtain ⟨e₁, f₁⟩ := relIndex_traceLatticeDual_of_uniformizerPower_le hD hDd N inf_le_left h₁ hN₁
  obtain ⟨e₂, f₂⟩ := relIndex_traceLatticeDual_of_uniformizerPower_le hD hDd N inf_le_right h₂ hN₂
  have hle₁ : (traceLatticeDual P₁).toAddSubgroup ≤ (traceLatticeDual D).toAddSubgroup :=
    traceLatticeDual_antitone (inf_le_left : D ≤ P₁)
  have hle₂ : (traceLatticeDual P₂).toAddSubgroup ≤ (traceLatticeDual D).toAddSubgroup :=
    traceLatticeDual_antitone (inf_le_right : D ≤ P₂)
  rw [indexRatio_eq_of_le (D := D.toAddSubgroup) (show D.toAddSubgroup ≤ P₁.toAddSubgroup from
      fun _ hx => hx.1) (show D.toAddSubgroup ≤ P₂.toAddSubgroup from fun _ hx => hx.2) f₁,
    indexRatio_eq_of_ge hle₂ hle₁ (e₂ ▸ f₂) (e₁ ▸ f₁), e₁, e₂]

end Langlands.BushnellKutzko
