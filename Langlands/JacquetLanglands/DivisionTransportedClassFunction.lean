import Langlands.BaseChange.CentralQuotientWindowMeasure
import Langlands.BaseChange.EllipticConjugationCompactness
import Langlands.JacquetLanglands.DivisionDeterminantWindow
import Langlands.JacquetLanglands.TransportedEllipticCharacter
import Langlands.Representation.Induction.CompactLocallyConstant
import Langlands.Topology.CompactOpen.CompactCentralNormalCore
import Langlands.Topology.LocallyProfiniteProof

/-!
# Transport of class functions from `GL_n(F)` to the units of a division algebra

Let `D` be a central division algebra of reduced degree `n` over a nonarchimedean local field
`F` of characteristic zero. For a function `Λ` on `GL_n(F)`, `divisionTransport Λ` is the
function on `Dˣ` whose value at a regular unit `g'` is `Λ(γ)` for a split correspondent `γ`
of `g'` (an element of `GL_n(F)` whose characteristic polynomial is the reduced
characteristic polynomial of `g'`), and which vanishes at the other units. If `Λ` is
invariant under conjugation, the value does not depend on the correspondent.

The module proves that the transport is invariant under conjugation and transforms under the
scalars as `Λ` does, and that it is locally constant on all of `Dˣ` when `Λ` is locally constant
near every regular elliptic element and vanishes outside the central translates of the
conjugates of a compact set of regular elliptic elements. Near a unit that is not regular the
transport then vanishes identically. Finally, a locally constant function on `Dˣ` that
transforms under the scalars by some function is invariant under right translation by an open
normal subgroup contained in any prescribed neighbourhood of `1`.
-/

noncomputable section

open scoped Topology

namespace Langlands.JacquetLanglands

open Langlands.BaseChange Langlands.CentralSimple _root_.Polynomial Filter
open SigmaLiftCharacterIdentity (coefficients)

universe u

section Transport

variable {F D : Type u} [Field F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] {n : ℕ}

/-- A regular unit of `D` has a split correspondent in `GL_n(F)` when `n` is the reduced
degree of `D`. -/
theorem exists_corresponds_of_reducedDegree_eq (hn : reducedDegree F D = n) {g' : Dˣ}
    (hg' : IsRegular F D g') : ∃ γ : GeneralLinear n F, Corresponds F D γ g' := by
  subst n
  exact exists_corresponds F D g' hg'

open Classical in
/-- The transport of a function `Λ` on `GL_n(F)` to `Dˣ`: its value at a regular unit is the
value of `Λ` at a chosen split correspondent, and it vanishes at the units that are not
regular. -/
def divisionTransport (hn : reducedDegree F D = n) (Λ : GeneralLinear n F → ℂ) (g' : Dˣ) : ℂ :=
  if hg' : IsRegular F D g' then Λ (exists_corresponds_of_reducedDegree_eq hn hg').choose
  else 0

/-- The transport vanishes at the units that are not regular. -/
theorem divisionTransport_of_not_isRegular (hn : reducedDegree F D = n)
    (Λ : GeneralLinear n F → ℂ) {g' : Dˣ} (hg' : ¬ IsRegular F D g') :
    divisionTransport hn Λ g' = 0 := by
  simp [divisionTransport, hg']

/-- For a conjugation-invariant `Λ`, the transport takes the value `Λ(γ)` at every regular unit
corresponding to `γ`. -/
theorem divisionTransport_eq (hn : reducedDegree F D = n) {Λ : GeneralLinear n F → ℂ}
    (hconj : ∀ a γ : GeneralLinear n F, Λ (a * γ * a⁻¹) = Λ γ)
    {γ : GeneralLinear n F} {g' : Dˣ} (hg : Corresponds F D γ g') :
    divisionTransport hn Λ g' = Λ γ := by
  rw [divisionTransport, dite_eq_left_of_eq_true (eq_true hg.2.1)]
  let h := exists_corresponds_of_reducedDegree_eq hn hg.2.1
  have hp : h.choose.val.charpoly = γ.val.charpoly := h.choose_spec.2.2.trans hg.2.2.symm
  have hc : coefficients h.choose = coefficients γ :=
    funext fun i => congrArg (fun p : F[X] => p.coeff i) hp
  obtain ⟨a, ha⟩ := exists_conj_of_regular_coefficients_eq h.choose_spec.1.1 hc
  have key := hconj a⁻¹ h.choose
  rw [inv_inv, ha] at key
  exact key.symm

/-- The transport of a conjugation-invariant function is invariant under conjugation. -/
theorem divisionTransport_conj (hn : reducedDegree F D = n) {Λ : GeneralLinear n F → ℂ}
    (hconj : ∀ a γ : GeneralLinear n F, Λ (a * γ * a⁻¹) = Λ γ) (a g' : Dˣ) :
    divisionTransport hn Λ (a⁻¹ * g' * a) = divisionTransport hn Λ g' := by
  by_cases hg' : IsRegular F D g'
  · obtain ⟨γ, hγ⟩ := exists_corresponds_of_reducedDegree_eq hn hg'
    rw [divisionTransport_eq hn hconj hγ, divisionTransport_eq hn hconj (hγ.conjugate_division a)]
  · have hnot : ¬ IsRegular F D (a⁻¹ * g' * a) := by
      intro h
      apply hg'
      simpa [mul_assoc] using h.conjugate a⁻¹
    rw [divisionTransport_of_not_isRegular hn Λ hnot, divisionTransport_of_not_isRegular hn Λ hg']

variable [CharZero F]

/-- If `Λ(a γ) = c(a) Λ(γ)` for the scalars `a`, the transport satisfies the same relation. -/
theorem divisionTransport_scalar_mul (hn : reducedDegree F D = n) {Λ : GeneralLinear n F → ℂ}
    (hconj : ∀ a γ : GeneralLinear n F, Λ (a * γ * a⁻¹) = Λ γ) (c : Fˣ → ℂ)
    (hcov : ∀ (a : Fˣ) (γ : GeneralLinear n F), Λ (GeneralLinear.scalar a * γ) = c a * Λ γ)
    (a : Fˣ) (g' : Dˣ) :
    divisionTransport hn Λ (Units.map (algebraMap F D : F →* D) a * g') =
      c a * divisionTransport hn Λ g' := by
  by_cases hg' : IsRegular F D g'
  · obtain ⟨γ, hγ⟩ := exists_corresponds_of_reducedDegree_eq hn hg'
    rw [divisionTransport_eq hn hconj hγ, divisionTransport_eq hn hconj (hγ.scalar_mul a), hcov]
  · have hnot : ¬ IsRegular F D (Units.map (algebraMap F D : F →* D) a * g') := by
      intro h
      apply hg'
      have h' := h.scalar_mul a⁻¹
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at h'
    rw [divisionTransport_of_not_isRegular hn Λ hnot, divisionTransport_of_not_isRegular hn Λ hg',
      mul_zero]

end Transport

section Valuation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

open Plancherel

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The constant coefficient of the reduced characteristic polynomial of a unit is nonzero. -/
theorem reducedCharpoly_coeff_zero_ne_zero {D : Type u} [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] [Algebra.IsCentral F D] (g' : Dˣ) :
    (reducedCharpoly F D (g' : D)).coeff 0 ≠ 0 := by
  rw [reducedCharpoly_coeff_zero]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
  have h : reducedNorm F D F ((1 : F) ⊗ₜ[F] (g' : D)) *
      reducedNorm F D F ((1 : F) ⊗ₜ[F] ((g'⁻¹ : Dˣ) : D)) = 1 := by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Units.mul_inv,
      ← Algebra.TensorProduct.one_def, map_one]
  exact left_ne_zero_of_mul_eq_one h

/-- The units of order at most `N` in absolute value form a compact set. -/
theorem isCompact_fieldOrderUnits_abs_le (N : ℤ) :
    IsCompact {a : Fˣ | |(fieldOrderUnits F a).toAdd| ≤ N} := by
  classical
  obtain ⟨ϖ, hϖ⟩ := fieldOrderUnits_surjective F (Multiplicative.ofAdd 1)
  have he : {a : Fˣ | |(fieldOrderUnits F a).toAdd| ≤ N} =
      ⋃ j ∈ Finset.Icc (-N) N, (fun u => ϖ ^ j * u) '' (FML.unitGroup F : Set Fˣ) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Finset.mem_Icc, exists_prop]
    constructor
    · intro ha
      refine ⟨(fieldOrderUnits F a).toAdd, abs_le.mp ha,
        ϖ ^ (-(fieldOrderUnits F a).toAdd) * a, ?_, ?_⟩
      · rw [SetLike.mem_coe, ← fieldOrderUnits_ker, MonoidHom.mem_ker, map_mul, map_zpow, hϖ]
        apply Multiplicative.toAdd.injective
        simp
      · group
    · rintro ⟨j, hj, u, hu, rfl⟩
      rw [SetLike.mem_coe, ← fieldOrderUnits_ker, MonoidHom.mem_ker] at hu
      rw [map_mul, map_zpow, hϖ, hu, mul_one]
      simpa using abs_le.mpr hj
  rw [he]
  exact (Finset.Icc (-N) N).isCompact_biUnion fun j _ =>
    (isCompact_unitGroup F).image (continuous_const.mul continuous_id)

/-- The order of `-1` is zero. -/
theorem fieldOrderUnits_neg_one : fieldOrderUnits F (-1) = 1 := by
  have h : fieldOrderUnits F (-1) ^ 2 = 1 := by
    rw [← map_pow, neg_one_sq, map_one]
  have h' : 2 * (fieldOrderUnits F (-1)).toAdd = 0 := by
    have := congrArg Multiplicative.toAdd h
    rwa [toAdd_pow, toAdd_one, nsmul_eq_mul, Nat.cast_ofNat] at this
  apply Multiplicative.toAdd.injective
  rw [toAdd_one]
  omega

end Valuation

section LocalConstancy

variable {F D : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]
  {n : ℕ}

open Plancherel

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- The order of the constant coefficient of the reduced characteristic polynomial, as a
function on the units of `D`. -/
def reducedConstantOrder (F D : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] [Algebra.IsCentral F D] (g' : Dˣ) : ℤ :=
  (fieldOrderUnits F (Units.mk0 _ (reducedCharpoly_coeff_zero_ne_zero (F := F) g'))).toAdd

omit [CharZero F] in
/-- The order of the constant coefficient of the reduced characteristic polynomial is locally
constant on `Dˣ`. -/
theorem isLocallyConstant_reducedConstantOrder :
    IsLocallyConstant (reducedConstantOrder F D) := by
  apply (IsLocallyConstant.iff_continuous _).mpr
  have hβ : Continuous fun g' : Dˣ =>
      Units.mk0 _ (reducedCharpoly_coeff_zero_ne_zero (F := F) g') :=
    Units.isEmbedding_val₀.isInducing.continuous_iff.mpr
      (continuous_reducedCharpoly_coeff_units F D 0)
  exact continuous_toAdd.comp ((fieldOrderUnits_continuous F).comp hβ)

omit [CharZero F] [TopologicalSpace D] [IsModuleTopology F D] in
/-- If the reduced characteristic polynomial of `a g'` is the characteristic polynomial of `c`,
then `n ord(a) + ord(β(g')) = ord(det c)`, where `β` is the constant coefficient of the reduced
characteristic polynomial. -/
theorem reducedConstantOrder_relation (hn : reducedDegree F D = n) (a : Fˣ) (g' : Dˣ)
    (c : GeneralLinear n F)
    (h : reducedCharpoly F D ((Units.map (algebraMap F D : F →* D) a * g' : Dˣ) : D) =
      c.val.charpoly) :
    (n : ℤ) * (fieldOrderUnits F a).toAdd + reducedConstantOrder F D g' =
      (determinantOrder F n c).toAdd := by
  have hsmul : ((Units.map (algebraMap F D : F →* D) a * g' : Dˣ) : D) = (a : F) • (g' : D) :=
    (Algebra.smul_def _ _).symm
  rw [hsmul, reducedCharpoly_smul _ a.ne_zero, hn] at h
  have h0 := congrArg (fun p : F[X] => p.coeff 0) h
  simp only [coeff_zero_eq_eval_zero, eval_comp, eval_mul, eval_C, eval_X,
    mul_zero] at h0
  have hdet := Matrix.det_eq_sign_charpoly_coeff c.val
  rw [Fintype.card_fin, coeff_zero_eq_eval_zero] at hdet
  have hu : a ^ n * Units.mk0 _ (reducedCharpoly_coeff_zero_ne_zero (F := F) g') =
      (-1) ^ n * GeneralLinear.determinant c := by
    apply Units.ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_neg,
      Units.val_one]
    rw [coeff_zero_eq_eval_zero, h0]
    change _ = (-1) ^ n * c.val.det
    rw [hdet, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have ho := congrArg (fun x => (fieldOrderUnits F x).toAdd) hu
  simp only [map_mul, map_pow, toAdd_mul, toAdd_pow, fieldOrderUnits_neg_one, one_pow,
    toAdd_one, zero_add, nsmul_eq_mul] at ho
  rw [reducedConstantOrder, determinantOrder, MonoidHom.comp_apply]
  exact ho

/-- For a conjugation-invariant `Λ` that is locally constant near every regular elliptic element
and vanishes outside the central translates of the conjugates of a compact set `C` of regular
elliptic elements, the transport to `Dˣ` is locally constant. -/
theorem isLocallyConstant_divisionTransport (hn : reducedDegree F D = n)
    {Λ : GeneralLinear n F → ℂ} (hconj : ∀ a γ : GeneralLinear n F, Λ (a * γ * a⁻¹) = Λ γ)
    (hloc : ∀ γ : GeneralLinear n F, IsRegularElliptic γ → ∀ᶠ x in 𝓝 γ, Λ x = Λ γ)
    {C : Set (GeneralLinear n F)} (hC : IsCompact C) (hCreg : ∀ c ∈ C, IsRegularElliptic c)
    (hsupp : ∀ γ : GeneralLinear n F, IsRegularElliptic γ → Λ γ ≠ 0 →
      ∃ (a : Fˣ) (c : GeneralLinear n F), c ∈ C ∧
        (GeneralLinear.scalar a * γ).val.charpoly = c.val.charpoly) :
    IsLocallyConstant (divisionTransport hn Λ) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have := IsModuleTopology.toContinuousAdd F D
  have := units_isTopologicalGroup F D
  let i : Fˣ →* Dˣ := Units.map (algebraMap F D : F →* D)
  have hi : Continuous i :=
    (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F D)).units_map
      (algebraMap F D).toMonoidHom
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g₀
  by_cases hreg : IsRegular F D g₀
  · -- Near a regular unit, use a continuous local choice of correspondents.
    obtain ⟨γ₀, hγ₀⟩ := exists_corresponds_of_reducedDegree_eq hn hreg
    obtain ⟨U, hgU, s, hU, hs, hsg, hcorr⟩ := exists_local_regularCorrespondent F D hγ₀
    obtain ⟨V, hVsub, hV, hγV⟩ := eventually_nhds_iff.mp (hloc γ₀ hγ₀.1)
    have hW : IsOpen (Subtype.val '' (s ⁻¹' V)) := hU.isOpenMap_subtype_val _ (hV.preimage hs)
    have hgW : g₀ ∈ Subtype.val '' (s ⁻¹' V) := ⟨⟨g₀, hgU⟩, by
      change s ⟨g₀, hgU⟩ ∈ V
      rw [hsg]
      exact hγV, rfl⟩
    filter_upwards [hW.mem_nhds hgW] with g hg
    obtain ⟨b, hb, rfl⟩ := hg
    rw [divisionTransport_eq hn hconj (hcorr b), divisionTransport_eq hn hconj hγ₀]
    exact hVsub _ hb
  · -- Near a unit that is not regular, the transport vanishes.
    have hzero : divisionTransport hn Λ g₀ = 0 := divisionTransport_of_not_isRegular hn Λ hreg
    obtain ⟨M, hM⟩ := ((hC.image (continuous_abs.comp
      (continuous_determinantOrder_toAdd F n))).finite_of_discrete).bddAbove
    let N : ℤ := M + |reducedConstantOrder F D g₀|
    let B : Set Fˣ := {a | |(fieldOrderUnits F a).toAdd| ≤ N}
    have hK : IsCompact (B ×ˢ C) := (isCompact_fieldOrderUnits_abs_le N).prod hC
    have hS : IsClosed {z : Dˣ × (Fˣ × GeneralLinear n F) |
        reducedCharpoly F D ((i z.2.1 * z.1 : Dˣ) : D) = z.2.2.val.charpoly} := by
      have he : {z : Dˣ × (Fˣ × GeneralLinear n F) |
          reducedCharpoly F D ((i z.2.1 * z.1 : Dˣ) : D) = z.2.2.val.charpoly} =
          ⋂ k : ℕ, {z | (reducedCharpoly F D ((i z.2.1 * z.1 : Dˣ) : D)).coeff k =
            z.2.2.val.charpoly.coeff k} := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact Polynomial.ext_iff
      rw [he]
      refine isClosed_iInter fun k => isClosed_eq ?_ ?_
      · exact (continuous_reducedCharpoly_coeff_units F D k).comp
          ((hi.comp (continuous_fst.comp continuous_snd)).mul continuous_fst)
      · exact (continuous_generalLinear_charpoly_coeff F n k).comp
          (continuous_snd.comp continuous_snd)
    have hfar : ∀ᶠ g in 𝓝 g₀, ∀ p ∈ B ×ˢ C,
        reducedCharpoly F D ((i p.1 * g : Dˣ) : D) ≠ p.2.val.charpoly := by
      apply hK.eventually_forall_of_forall_eventually
      intro p hp
      apply hS.isOpen_compl.mem_nhds
      intro heq
      apply hreg
      have h1 : IsRegular F D (i p.1 * g₀) := by
        change (reducedCharpoly F D ((i p.1 * g₀ : Dˣ) : D)).Separable
        rw [heq]
        exact (hCreg p.2 hp.2).1
      have h2 := h1.scalar_mul p.1⁻¹
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at h2
    have hord := (isLocallyConstant_reducedConstantOrder (F := F) (D := D)).eventually_eq g₀
    filter_upwards [hfar, hord] with g hg hgo
    rw [hzero]
    by_contra hne
    have hgreg : IsRegular F D g := by
      by_contra h
      exact hne (divisionTransport_of_not_isRegular hn Λ h)
    obtain ⟨γ, hγ⟩ := exists_corresponds_of_reducedDegree_eq hn hgreg
    rw [divisionTransport_eq hn hconj hγ] at hne
    obtain ⟨a, c, hc, hpoly⟩ := hsupp γ hγ.1 hne
    have hR : reducedCharpoly F D ((i a * g : Dˣ) : D) = c.val.charpoly :=
      (hγ.scalar_mul a).2.2.symm.trans hpoly
    have hrel := reducedConstantOrder_relation hn a g c hR
    have hcM : |(determinantOrder F n c).toAdd| ≤ M := hM ⟨c, hc, rfl⟩
    have hn1 : (1 : ℤ) ≤ n := by
      have := reducedDegree_pos F D
      omega
    have haB : a ∈ B := by
      change |(fieldOrderUnits F a).toAdd| ≤ M + |reducedConstantOrder F D g₀|
      rw [hgo] at hrel
      have hb := abs_nonneg (reducedConstantOrder F D g₀)
      rw [abs_le] at hcM ⊢
      have hb1 := le_abs_self (reducedConstantOrder F D g₀)
      have hb2 := neg_abs_le (reducedConstantOrder F D g₀)
      constructor
      · rcases le_or_gt 0 (fieldOrderUnits F a).toAdd with hj | hj
        · linarith
        · nlinarith
      · rcases le_or_gt (fieldOrderUnits F a).toAdd 0 with hj | hj
        · linarith
        · nlinarith
    exact hg (a, c) ⟨haB, hc⟩ hR

end LocalConstancy

section Level

variable (F D : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [TopologicalSpace D] [IsModuleTopology F D]

open Plancherel

omit [TopologicalSpace D] [IsModuleTopology F D] in
/-- Every unit of `D` has a scalar multiple in the determinant window. -/
theorem exists_scalar_mul_mem_divisionDeterminantWindow (g : Dˣ) :
    ∃ a : Fˣ, Units.map (algebraMap F D : F →* D) a * g ∈ divisionDeterminantWindow F D := by
  have hd : (0 : ℤ) < Module.finrank F D := by exact_mod_cast Module.finrank_pos (R := F) (M := D)
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hd (divisionNormOrder F D g).toAdd 0
  obtain ⟨ϖ, hϖ⟩ := fieldOrderUnits_surjective F (Multiplicative.ofAdd (1 : ℤ))
  refine ⟨ϖ ^ m, ?_⟩
  have hs : divisionNormOrder F D (Units.map (algebraMap F D : F →* D) (ϖ ^ m)) =
      fieldOrderUnits F (ϖ ^ m) ^ Module.finrank F D :=
    divisionNormOrder_scalar F D (ϖ ^ m)
  have hdeg : (divisionNormOrder F D (Units.map (algebraMap F D : F →* D) (ϖ ^ m) * g)).toAdd =
      (divisionNormOrder F D g).toAdd + m • (Module.finrank F D : ℤ) := by
    rw [map_mul, toAdd_mul, hs, map_zpow, hϖ, toAdd_pow, toAdd_zpow, toAdd_ofAdd, smul_eq_mul,
      mul_one, nsmul_eq_mul, smul_eq_mul]
    ring
  change 0 ≤ _ ∧ _ < 0 + (Module.finrank F D : ℤ)
  rw [hdeg]
  exact hm

/-- A locally constant function on `Dˣ` that transforms under the scalars by some function is
invariant under right translation by an open normal subgroup contained in any given
neighbourhood of `1`. -/
theorem exists_isOpen_normal_rightInvariant [Algebra.IsCentral F D] (f : Dˣ → ℂ)
    (hf : IsLocallyConstant f) (c : Fˣ → ℂ)
    (hcov : ∀ (a : Fˣ) (g : Dˣ), f (Units.map (algebraMap F D : F →* D) a * g) = c a * f g)
    {N : Set Dˣ} (hN : N ∈ 𝓝 (1 : Dˣ)) :
    ∃ U : Subgroup Dˣ, U.Normal ∧ IsOpen (U : Set Dˣ) ∧ (U : Set Dˣ) ⊆ N ∧
      ∀ g u, u ∈ U → f (g * u) = f g := by
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  have : CompactSpace (Dˣ ⧸ Subgroup.center Dˣ) := compactSpace_divisionCentralQuotient F D
  let i : Fˣ →* Dˣ := Units.map (algebraMap F D : F →* D)
  obtain ⟨U₁, hU₁, hfix⟩ := Langlands.Induction.exists_nhds_one_eq_on_isCompact f hf
    (isCompact_divisionDeterminantWindow F D)
  obtain ⟨K, _, hKN⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig Dˣ).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 (U₁ ∩ N) (Filter.inter_mem hU₁ hN)
  let U := (compactCentralNormalCore K).toSubgroup
  have hUnormal : U.Normal := K.toSubgroup.normalCore_normal
  have hU : IsOpen (U : Set Dˣ) := (compactCentralNormalCore K).isOpen
  have hUN : (U : Set Dˣ) ⊆ U₁ ∩ N := fun _ hg => hKN (K.toSubgroup.normalCore_le hg)
  refine ⟨U, hUnormal, hU, fun _ hg => (hUN hg).2, fun g u hu => ?_⟩
  obtain ⟨a, ha⟩ := exists_scalar_mul_mem_divisionDeterminantWindow F D g
  have hg : g = i a⁻¹ * (i a * g) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hgu : g * u = i a⁻¹ * (i a * g * u) := by
    rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  rw [hgu, hcov, hfix u (hUN hu).1 _ ha, ← hcov, ← hg]

end Level

end Langlands.JacquetLanglands
