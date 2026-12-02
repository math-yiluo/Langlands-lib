import Langlands.BushnellKutzko.SimpleTypeSelfTwistStatement
import Langlands.BushnellKutzko.SupercuspidalSimpleTypeMaximalityProof
import Langlands.BushnellKutzko.MaximalSimpleTypeUnramifiedOrbitProof
import Langlands.BushnellKutzko.CompactLevelBound
import Langlands.BushnellKutzko.StratumApproximationReduction
import Mathlib.RingTheory.Norm.Transitivity

/-! # The unramified self-twist criterion for a simple type -/

noncomputable section

open ValuativeRel

namespace Langlands.BushnellKutzko

open LatticeChain Langlands.Induction Langlands.Induction.Carayol

universe uF uE uρ uπ

section NormOrder

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : 𝒪[F]} (hπ : Irreducible π)
  (E : Type uE) [Field E] [Algebra F E] [FiniteDimensional F E]

private theorem ordOf_norm_integerUnit (u : (subfieldIntegers F E)ˣ) :
    ordOf hπ (Algebra.norm F ((u : subfieldIntegers F E) : E)) = 0 := by
  have : IsFractionRing 𝒪[F] F := (Valuation.integer.integers (valuation F)).isFractionRing
  have hmem {x : E} (hx : IsIntegral 𝒪[F] x) : Algebra.norm F x ∈ 𝒪[F] := by
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      (Algebra.isIntegral_norm F hx)
    exact hr ▸ r.2
  let a := subfieldIntegerUnits E u
  have hne : Algebra.norm F (a : E) ≠ 0 := Algebra.norm_ne_zero_iff.mpr a.ne_zero
  have hpos : 0 ≤ ordOf hπ (Algebra.norm F (a : E)) :=
    ordOf_nonneg hπ hne (hmem u.val.2)
  have hinv : (Algebra.norm F (a : E))⁻¹ ∈ 𝒪[F] := by
    rw [← Algebra.norm_inv, ← Units.val_inv_eq_inv_val]
    exact hmem (u⁻¹ : (subfieldIntegers F E)ˣ).val.2
  have hneg := ordOf_nonneg hπ (inv_ne_zero hne) hinv
  rw [ordOf_inv hπ hne] at hneg
  change ordOf hπ (Algebra.norm F (a : E)) = 0
  omega

/-- The order of the field norm of an extension uniformizer is the residue degree. -/
private theorem ordOf_norm_uniformizer {ϖ : subfieldIntegers F E} (hϖ : Irreducible ϖ) :
    ordOf hπ (Algebra.norm F (ϖ : E)) = subfieldResidueDegree F E := by
  have := subfieldIntegers_isDiscreteValuationRing F E
  obtain ⟨u, hu⟩ := baseUniformizer_factorization F E hπ hϖ
  have hfactor : algebraMap F E (π : F) =
      ((u : subfieldIntegers F E) : E) * (ϖ : E) ^ subfieldRamificationIndex F E := by
    have h := congrArg (algebraMap (subfieldIntegers F E) E) hu
    rw [← IsScalarTower.algebraMap_apply 𝒪[F] (subfieldIntegers F E) E,
      IsScalarTower.algebraMap_apply 𝒪[F] F E, map_mul, map_pow] at h
    exact h
  have hnorm := congrArg (Algebra.norm F) hfactor
  rw [Algebra.norm_algebraMap, map_mul, map_pow] at hnorm
  have horder := congrArg (ordOf hπ) hnorm
  have hunit : Algebra.norm F ((u : subfieldIntegers F E) : E) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (subfieldIntegerUnits E u).ne_zero
  have hϖnorm : Algebra.norm F (ϖ : E) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (subfieldIntegerUnit E hϖ.ne_zero).ne_zero
  rw [← zpow_natCast (π : F), ordOf_zpow hπ,
    ordOf_mul hπ hunit (pow_ne_zero _ hϖnorm), ordOf_norm_integerUnit hπ E u,
    zero_add, ordOf_pow hπ hϖnorm] at horder
  have hdegree := subfieldRamificationIndex_mul_residueDegree F E
  have he : subfieldRamificationIndex F E ≠ 0 := by
    intro h
    rw [h, zero_mul] at hdegree
    exact (Module.finrank_pos (R := F) (M := E)).ne' hdegree.symm
  apply mul_left_cancel₀ (a := (subfieldRamificationIndex F E : ℤ)) (by exact_mod_cast he)
  exact horder.symm.trans (by exact_mod_cast hdegree.symm)

end NormOrder

section CharacterOrder

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {ψF : AddChar F ℂ}
  {J : Subgroup (GeneralLinear n F)} {ρ : SmoothRep.{0, uF, uρ} ℂ J}

private theorem unramified_apply_of_ord {π : 𝒪[F]} (hπ : Irreducible π)
    {χ : Fˣ →* ℂˣ} (hχ : IsUnramifiedQuasicharacter χ) (a : Fˣ) :
    χ a = χ (uniformizerAsUnit hπ) ^ ordOf hπ (a : F) := by
  obtain ⟨u, hu⟩ := exists_eq_zpow_ordOf_mul hπ a.ne_zero
  have ha : a = uniformizerAsUnit hπ ^ ordOf hπ (a : F) *
      Units.map 𝒪[F].subtype.toMonoidHom u := by
    apply Units.ext
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, coe_uniformizerAsUnit]
    exact hu
  conv_lhs => rw [ha]
  rw [map_mul, map_zpow, hχ u, mul_one]

/-- The determinant of the parameter-field action is the field norm raised to the
  dimension of the space over that field. -/
private theorem exists_det_field_eq_norm_pow (d : GLSimpleTypeData ψF ρ) :
    ∃ r : ℕ, n = Module.finrank F d.parameterField * r ∧
      ∀ a : d.parameterFieldˣ, (GeneralLinear.determinant (d.fieldUnitsHom a) : F) =
        Algebra.norm F (a : d.parameterField) ^ r := by
  let E := d.parameterField
  let V := Fin n → F
  let : Module E V := Module.compHom V d.fieldEmbedding.toRingHom
  have : IsScalarTower F E V := ⟨fun c a v => by
    change d.fieldEmbedding (c • a) v = c • d.fieldEmbedding a v
    rw [map_smul]
    rfl⟩
  refine ⟨Module.finrank E V, ?_, ?_⟩
  · rw [Module.finrank_mul_finrank F E V]
    simp [V]
  · intro a
    have hdet : (GeneralLinear.determinant (d.fieldUnitsHom a) : F) =
        LinearMap.det (d.fieldEmbedding (a : E)) := by
      calc
        _ = LinearMap.det ((Matrix.GeneralLinearGroup.toLin (d.fieldUnitsHom a) :
              (Module.End F V)ˣ) : Module.End F V) :=
          (LinearMap.det_toLin' _).symm
        _ = _ := by rw [d.toLin_fieldUnitsHom]; rfl
    have hmul : ((a : E) • (LinearMap.id : V →ₗ[E] V)).restrictScalars F =
        d.fieldEmbedding (a : E) := by ext v; rfl
    rw [hdet, ← hmul, LinearMap.det_restrictScalars, LinearMap.det_smul,
      LinearMap.det_id, mul_one, map_pow]

/-- Triviality on the determinants from the parameter field tests a power of the whole
  unramified character. -/
private theorem fieldUnits_trivial_iff (d : GLSimpleTypeData ψF ρ) (hn : 0 < n)
    (χ : Fˣ →* ℂˣ) (hχ : IsUnramifiedQuasicharacter χ) :
    (∀ a : d.parameterFieldˣ, χ (GeneralLinear.determinant (d.fieldUnitsHom a)) = 1) ↔
      IsOfFinOrder χ ∧ orderOf χ ∣ n / d.ramificationIndex := by
  let E := d.parameterField
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : FiniteDimensional F E := FiniteDimensional.of_injective
    d.fieldEmbedding.toLinearMap d.fieldEmbedding.injective
  have := subfieldIntegers_isDiscreteValuationRing F E
  have := subfieldIntegers_isFractionRing F E
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (subfieldIntegers F E)
  obtain ⟨r, hr, hdet⟩ := exists_det_field_eq_norm_pow d
  let f := subfieldResidueDegree F E
  let e := d.ramificationIndex
  have hdegree : e * f = Module.finrank F E := subfieldRamificationIndex_mul_residueDegree F E
  have hn' : n = e * (f * r) := by rw [hr, ← hdegree, mul_assoc]
  have he : 0 < e := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at hn'
    exact hn.ne' hn'
  have hquot : n / e = f * r := by rw [hn', Nat.mul_div_cancel_left _ he]
  have hquotPos : 0 < n / e := by
    rw [hquot]
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hn'
    exact hn.ne' hn'
  let Φ : Eˣ →* ℂˣ := χ.comp (GeneralLinear.determinant.comp d.fieldUnitsHom)
  let z := χ (uniformizerAsUnit hπ)
  have hΦ (a : Eˣ) : Φ a = z ^ ((r : ℤ) * ordOf hπ (Algebra.norm F (a : E))) := by
    change χ (GeneralLinear.determinant (d.fieldUnitsHom a)) = _
    rw [unramified_apply_of_ord hπ hχ, hdet, ordOf_pow hπ (Algebra.norm_ne_zero_iff.mpr a.ne_zero)]
  have hunit (u : (subfieldIntegers F E)ˣ) : Φ (subfieldIntegerUnits E u) = 1 := by
    rw [hΦ, show ((subfieldIntegerUnits E u : Eˣ) : E) = (u : subfieldIntegers F E) from rfl,
      ordOf_norm_integerUnit hπ E u, mul_zero, zpow_zero]
  have hϖΦ : Φ (subfieldIntegerUnit E hϖ.ne_zero) = z ^ (n / e) := by
    rw [hΦ, subfieldIntegerUnit_val, ordOf_norm_uniformizer hπ E hϖ, ← Nat.cast_mul,
      mul_comm r (subfieldResidueDegree F E), zpow_natCast, hquot]
  have htest : (∀ a : Eˣ, Φ a = 1) ↔ z ^ (n / e) = 1 := by
    constructor
    · intro h
      rw [← hϖΦ]
      exact h _
    · intro h a
      obtain ⟨k, u, hu⟩ := subfieldUnit_factorization E hϖ a
      rw [hu, map_mul, map_zpow, hunit, hϖΦ, h, one_zpow, one_mul]
  change (∀ a : Eˣ, Φ a = 1) ↔ IsOfFinOrder χ ∧ orderOf χ ∣ n / e
  rw [htest]
  constructor
  · intro hz
    have hp : χ ^ (n / e) = 1 := by
      apply MonoidHom.ext
      intro a
      rw [MonoidHom.pow_apply, MonoidHom.one_apply, unramified_apply_of_ord hπ hχ a]
      change (z ^ ordOf hπ (a : F)) ^ (n / e) = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz, one_zpow]
    exact ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hquotPos, hp⟩, orderOf_dvd_iff_pow_eq_one.mpr hp⟩
  · rintro ⟨_, h⟩
    have hp := congrArg (fun ξ : Fˣ →* ℂˣ => ξ (uniformizerAsUnit hπ))
      (orderOf_dvd_iff_pow_eq_one.mp h)
    simpa only [MonoidHom.pow_apply, MonoidHom.one_apply] using hp

end CharacterOrder

/-- A twist that is trivial on a subgroup acting irreducibly is a self-twist
only when the twisting character is trivial everywhere. -/
private theorem character_eq_one_of_twist_equiv
    {G : Type uF} [Group G] {J H : Subgroup G} (hJH : J ≤ H)
    {V : Type uπ} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {τ : Representation ℂ H V} {ξ : H →* ℂˣ}
    (hrest : (twist ξ τ).comp (Subgroup.inclusion hJH) =
      τ.comp (Subgroup.inclusion hJH))
    (hirr : Representation.IsIrreducible (τ.comp (Subgroup.inclusion hJH)))
    (e : (twist ξ τ).Equiv τ) : ξ = 1 := by
  let σ : Representation ℂ J V := τ.comp (Subgroup.inclusion hJH)
  have : σ.IsIrreducible := hirr
  have : Nontrivial V := by
    have := (Representation.irreducible_iff_isSimpleModule_asModule σ).mp hirr
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ J) (Representation.asModule σ)
  let D : σ.IntertwiningMap σ :=
    e.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ fun j v => by
      have h := LinearMap.congr_fun
        (e.toIntertwiningMap.isIntertwining' (Subgroup.inclusion hJH j)) v
      change e (((twist ξ τ).comp (Subgroup.inclusion hJH)) j v) = σ j (e v) at h
      rw [hrest] at h
      exact h
  obtain ⟨c, hc⟩ :=
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 D
  have hscalar (v : V) : e v = c • v :=
    (LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap hc) v).symm
  have hcomm (g : H) (v : V) : τ g (e v) = e (τ g v) := by
    rw [hscalar (τ g v), hscalar v, map_smul]
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  have hew : e w ≠ 0 := fun h => hw (e.injective (h.trans (map_zero e).symm))
  apply MonoidHom.ext
  intro g
  apply Units.ext
  change (ξ g : ℂ) = 1
  have h := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) (τ g⁻¹ w)
  change e ((ξ g : ℂ) • τ g (τ g⁻¹ w)) = τ g (e (τ g⁻¹ w)) at h
  rw [map_smul, hcomm, Representation.self_inv_apply] at h
  exact smul_left_injective ℂ hew (h.trans (one_smul ℂ _).symm)

section InductionCriterion

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {ψF : AddChar F ℂ}
  {J : Subgroup (GeneralLinear n F)} {ρ : SmoothRep.{0, uF, uρ} ℂ J}

/-- For a type of period one, the stabilizing twists are exactly the determinant
characters trivial on the image of its parameter field. -/
private theorem selfTwist_iff_fieldUnits_of_period_one
    (d : GLSimpleTypeData ψF ρ) (hd : d.period = 1) (hn : 0 < n)
    (π : SmoothRep.{0, uF, uπ} ℂ (GeneralLinear n F))
    (hπ : GeneralLinear.supercuspidalProperty π) (hcont : ContainsType π ρ)
    (χ : Fˣ →* ℂˣ) (hχ : IsUnramifiedQuasicharacter χ) :
    Nonempty ((unramifiedTwist π χ hχ).representation.Equiv π.representation) ↔
      ∀ a : d.parameterFieldˣ, χ (GeneralLinear.determinant (d.fieldUnitsHom a)) = 1 := by
  let H := d.extensionSubgroup
  have hJH : J ≤ H := d.le_extensionSubgroup
  have := d.finiteDimensional hd
  have hnorm : ∀ h ∈ H, ∃ hn : ∀ j ∈ J, h * j * h⁻¹ ∈ J, ∃ T : ρ ≃ₗ[ℂ] ρ,
      ∀ (j : J) (w : ρ), T (ρ.representation j w) =
        ρ.representation ⟨h * j * h⁻¹, hn j j.2⟩ (T w) :=
    fun h hh => d.exists_linearEquiv_conj hd hh
  have hint : ∀ x, Intertwines ρ.representation ρ.representation x → x ∈ H :=
    fun x hx => d.mem_extensionSubgroup_of_intertwines hd hx
  obtain ⟨φ, hφ⟩ := hcont
  obtain ⟨X, hXfin, hX⟩ := exists_inducing_subrepresentation hJH d.isOpen
    d.isCompact_isOpen.1 ρ.isSmooth hnorm hπ.2.1 φ hφ
  obtain ⟨eInd⟩ := nonempty_compactInduced_equiv_of_inducing hJH d.isOpen_extensionSubgroup
    d.isOpen d.isCompact_isOpen.1 ρ.isSmooth hnorm hint hπ.1 hX
  let Λ : SmoothRep.{0, uF, uπ} ℂ H := SmoothRep.of X.toRepresentation hX.1
  have hΛ : d.IsInducingRepresentation Λ := ⟨hX.2.1, hX.2.2.1⟩
  let χG : SmoothCharacter ℂ (GeneralLinear n F) :=
    ⟨χ.comp GeneralLinear.determinant, hχ.isOpen_ker_det n⟩
  let ξ := χG.toMonoidHom.comp H.subtype
  have hξJ (j : J) : ξ (Subgroup.inclusion hJH j) = 1 :=
    hχ.apply_determinant_eq_one ((LocalFieldData.ofInstances F).determinantNorm_eq_one_of_mem_compact
      n J d.isCompact_isOpen.1 j j.2)
  have hξopen : IsOpen (ξ.ker : Set H) :=
    χG.isOpen_ker.preimage continuous_subtype_val
  have hrest : (twist ξ X.toRepresentation).comp (Subgroup.inclusion hJH) =
      X.toRepresentation.comp (Subgroup.inclusion hJH) := by
    apply MonoidHom.ext
    intro j
    change (ξ (Subgroup.inclusion hJH j) : ℂ) •
      X.toRepresentation (Subgroup.inclusion hJH j) = _
    rw [hξJ, Units.val_one, one_smul]
    rfl
  let Λχ := Λ.twist ξ hξopen
  have hΛχ : d.IsInducingRepresentation Λχ := by
    refine ⟨(SmoothRep.isIrreducible_twist_iff ξ hξopen Λ).mpr hΛ.1, ?_⟩
    change ∃ φ₀ : ρ.representation.IntertwiningMap
      ((twist ξ X.toRepresentation).comp (Subgroup.inclusion hJH)), φ₀ ≠ 0
    rw [hrest]
    exact hX.2.2.1
  let eTw : (unramifiedTwist π χ hχ).representation.Equiv
      (compactInduced H (twist ξ X.toRepresentation)) :=
    (twistEquiv χG.toMonoidHom eInd.symm).trans
      (compactInductionTwistEquiv H χG X.toRepresentation)
  have hξ_iff : ξ = 1 ↔
      (∀ a : d.parameterFieldˣ, χ (GeneralLinear.determinant (d.fieldUnitsHom a)) = 1) := by
    constructor
    · intro h a
      have hEH : d.fieldUnitsHom.range ≤ H := le_sup_right
      have ha : d.fieldUnitsHom a ∈ H := hEH ⟨a, rfl⟩
      exact DFunLike.congr_fun h ⟨d.fieldUnitsHom a, ha⟩
    · intro h
      have hJ : J ≤ χG.toMonoidHom.ker := fun j hj => MonoidHom.mem_ker.mpr (hξJ ⟨j, hj⟩)
      have hE : d.fieldUnitsHom.range ≤ χG.toMonoidHom.ker := by
        rintro _ ⟨a, rfl⟩
        exact MonoidHom.mem_ker.mpr (h a)
      have hH : H ≤ χG.toMonoidHom.ker := sup_le hJ hE
      exact MonoidHom.ext fun g => MonoidHom.mem_ker.mp (hH g.2)
  rw [← hξ_iff]
  constructor
  · rintro ⟨eπ⟩
    let eLift := compactInducedEquiv H (universeLiftEquiv.{uF} Λ.representation)
    let eLiftχ := compactInducedEquiv H (universeLiftEquiv.{uF} Λχ.representation)
    have hind : Nonempty ((d.compactInduce Λχ).representation.Equiv
        (d.compactInduce Λ).representation) :=
      ⟨eLiftχ.symm.trans (eTw.symm.trans (eπ.trans (eInd.symm.trans eLift)))⟩
    have hunique := (maximalSimpleTypeInduction.{uF, uρ, uπ, uπ, uπ}
      F n hn ψF J ρ d hd).2.2.2
    obtain ⟨e⟩ := hunique Λχ Λ hΛχ hΛ hind
    obtain ⟨w, hdec⟩ := d.exists_mul_zpow hd
    obtain ⟨hw, T, hT⟩ := hnorm w w.2
    obtain ⟨φ₀, hφ₀⟩ := hX.2.2.1
    obtain ⟨ψ, hψ⟩ := exists_bijective_typeMap hJH w hw T hT
      (d.isIrreducible hd) hX.2.1 hdec φ₀ hφ₀
    have hirr := (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv (ψ.ofBijective hψ)).mp
      (d.isIrreducible hd)
    exact character_eq_one_of_twist_equiv hJH hrest hirr e
  · intro h
    have htwist : twist ξ X.toRepresentation = X.toRepresentation :=
      h ▸ twist_one X.toRepresentation
    exact ⟨eTw.trans ((compactInducedEquiv H (equivOfRepresentationEq htwist)).trans eInd)⟩

end InductionCriterion

/-- **BK93 (6.2.5).** The unramified determinant twist fixes the supercuspidal
representation exactly when the character has finite order dividing `n / e(E|F)`
for the parameter field of the given simple type datum. -/
theorem simpleTypeSelfTwist : SimpleTypeSelfTwistStatement.{uF, uρ, uπ} := by
  intro F _ _ _ _ n hn ψF J ρ d π hπ hcont χ hχ
  have hd := supercuspidalSimpleTypeMaximality F n hn ψF J ρ d π hπ hcont
  exact (selfTwist_iff_fieldUnits_of_period_one d hd hn π hπ hcont χ hχ).trans
    (fieldUnits_trivial_iff d hn χ hχ)

/-- For a level-zero type, a determinant twist fixes the representation exactly
when the field character has trivial `n`-th power. -/
theorem levelZeroSimpleTypeSelfTwist
    {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 0 < n)
    {J : Subgroup (GeneralLinear n F)} {ρ : SmoothRep.{0, uF, uρ} ℂ J}
    {L : LatticeChain 𝒪[F] F (Fin n → F)} {e : ℕ}
    (hL : IsLevelZeroSimpleTypeData (W := (ρ : Type uρ)) L e (glRepresentationToAut ρ))
    (π : SmoothRep.{0, uF, uπ} ℂ (GeneralLinear n F))
    (hπ : GeneralLinear.supercuspidalProperty π) (hcont : ContainsType π ρ)
    (χ : Fˣ →* ℂˣ) (hχ : IsUnramifiedQuasicharacter χ) :
    Nonempty ((unramifiedTwist π χ hχ).representation.Equiv π.representation) ↔ χ ^ n = 1 := by
  let d : GLSimpleTypeData (1 : AddChar F ℂ) ρ := .levelZero L e hL
  have he : d.ramificationIndex = 1 := by
    change subfieldRamificationIndex F F = 1
    have h := subfieldRamificationIndex_mul_residueDegree F F
    rw [Module.finrank_self] at h
    exact Nat.eq_one_of_mul_eq_one_right h
  rw [simpleTypeSelfTwist F n hn 1 J ρ d π hπ hcont χ hχ, he, Nat.div_one]
  exact ⟨fun h => orderOf_dvd_iff_pow_eq_one.mp h.2, fun h =>
    ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, h⟩, orderOf_dvd_iff_pow_eq_one.mpr h⟩⟩

end Langlands.BushnellKutzko
