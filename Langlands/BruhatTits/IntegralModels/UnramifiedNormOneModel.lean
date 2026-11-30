import Langlands.BruhatTits.IntegralModels.NormOneTorusDepthZero
import Langlands.BruhatTits.IntegralModels.NormOneTraceSmoothness
import Langlands.Galois.Local.SeparableUnramifiedFiniteArithmetic
import Langlands.Galois.Local.SpectralProof
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.GroupScheme.Rational.TorusCharacterSpectral
import Langlands.BruhatTits.IntegralModels.NormOneModelIntegralPoints

/-! # The norm-one model of an unramified quadratic extension -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel TensorProduct

namespace Langlands.BruhatTits.IntegralModels.UnramifiedNormOne

open Langlands.GroupScheme Langlands.GroupScheme.WeilGm Langlands.LocalGalois

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (E : IntermediateField F (SeparableClosure F)) [FiniteDimensional F E]

local instance unramifiedNormOneNormedField : NontriviallyNormedField F := localNormedField F
local instance unramifiedNormOneUltrametric : IsUltrametricDist F :=
  localNormedField_ultrametric F
local instance unramifiedNormOneComplete : CompleteSpace F := localNormedField_complete F

private instance spectralExtendsCanonical :
    (ValuativeRel.valuation F).HasExtension (spectralValuation F E) where
  val_isEquiv_comap x y := by
    change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
      spectralNorm F E (algebraMap F E x) ≤ spectralNorm F E (algebraMap F E y)
    simp only [spectralNorm_extends]
    exact (localNormedField_le F x y).symm

local instance integersAlgebra : Algebra ↥𝒪[F] (extensionIntegers F E) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := spectralValuation F E)

local instance integersScalarTower : IsScalarTower ↥𝒪[F] (extensionIntegers F E) E :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := spectralValuation F E)

/-- The ring isomorphism between the norm-defined base integers and `𝒪[F]`. -/
def baseIntegersEquiv : baseIntegers F ≃+* ↥𝒪[F] :=
  RingEquiv.subringCongr (localNormedField_integer F)

omit [FiniteDimensional F E] in
theorem isIntegral_iff (x : E) : IsIntegral ↥𝒪[F] x ↔ IsIntegral (baseIntegers F) x := by
  constructor
  · intro hx
    exact IsIntegral.map_of_comp_eq (baseIntegersEquiv F).symm.toRingHom (RingHom.id E)
      (by ext r; rfl) hx
  · intro hx
    exact IsIntegral.map_of_comp_eq (baseIntegersEquiv F).toRingHom (RingHom.id E)
      (by ext r; rfl) hx

instance isIntegralClosure : IsIntegralClosure (extensionIntegers F E) ↥𝒪[F] E := by
  refine ⟨Subtype.val_injective, ?_⟩
  intro x
  rw [isIntegral_iff, integral_iff_mem_spectralIntegers F E]
  exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩

instance integers_finite : Module.Finite ↥𝒪[F] (extensionIntegers F E) :=
  IsIntegralClosure.finite ↥𝒪[F] F E (extensionIntegers F E)

instance integers_free : Module.Free ↥𝒪[F] (extensionIntegers F E) := by
  have : Module.IsTorsionFree ↥𝒪[F] E :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      ((algebraMap F E).injective.comp Subtype.val_injective)
  exact IsIntegralClosure.module_free ↥𝒪[F] F E (extensionIntegers F E)

theorem integers_finrank :
    Module.finrank ↥𝒪[F] (extensionIntegers F E) = Module.finrank F E := by
  have : Module.IsTorsionFree ↥𝒪[F] E :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      ((algebraMap F E).injective.comp Subtype.val_injective)
  exact IsIntegralClosure.rank ↥𝒪[F] F E (extensionIntegers F E)

omit [FiniteDimensional F E] in
theorem isLocalization :
    IsLocalization (Algebra.algebraMapSubmonoid (extensionIntegers F E)
      (nonZeroDivisors ↥𝒪[F])) E :=
  IsIntegralClosure.isLocalization ↥𝒪[F] F E (extensionIntegers F E)

instance isPushout : Algebra.IsPushout ↥𝒪[F] F (extensionIntegers F E) E := by
  have := isLocalization F E
  exact (Algebra.isPushout_of_isLocalization (R := ↥𝒪[F]) (A := F)
    (nonZeroDivisors ↥𝒪[F]) (extensionIntegers F E) E).symm

/-- The generic fibre of the spectral integers is the extension: `F ⊗[𝒪[F]] 𝒪_E ≃ E`. -/
def genericEquiv : F ⊗[↥𝒪[F]] extensionIntegers F E ≃ₐ[F] E :=
  Algebra.IsPushout.equiv ↥𝒪[F] F (extensionIntegers F E) E

/-- The closed fibre `𝒪_E / 𝔪_F 𝒪_E` of the spectral integers. -/
def closedFibre : Type u :=
  extensionIntegers F E ⧸
    (IsLocalRing.maximalIdeal ↥𝒪[F]).map (algebraMap ↥𝒪[F] (extensionIntegers F E))

instance closedFibreCommRing : CommRing (closedFibre F E) :=
  inferInstanceAs (CommRing (extensionIntegers F E ⧸
    (IsLocalRing.maximalIdeal ↥𝒪[F]).map (algebraMap ↥𝒪[F] (extensionIntegers F E))))

instance closedFibreAlgebra : Algebra 𝓀[F] (closedFibre F E) :=
  inferInstanceAs (Algebra (↥𝒪[F] ⧸ IsLocalRing.maximalIdeal ↥𝒪[F]) (extensionIntegers F E ⧸
    (IsLocalRing.maximalIdeal ↥𝒪[F]).map (algebraMap ↥𝒪[F] (extensionIntegers F E))))

/-- The special fibre of the spectral integers is the closed fibre. -/
def residueEquiv : 𝓀[F] ⊗[↥𝒪[F]] extensionIntegers F E ≃ₐ[𝓀[F]] closedFibre F E :=
  (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (extensionIntegers F E)
    (IsLocalRing.maximalIdeal ↥𝒪[F])).symm

omit [FiniteDimensional F E] in
theorem map_maximalIdeal :
    (IsLocalRing.maximalIdeal ↥𝒪[F]).map (algebraMap ↥𝒪[F] (extensionIntegers F E)) =
      (IsLocalRing.maximalIdeal (baseIntegers F)).map
        (algebraMap (baseIntegers F) (extensionIntegers F E)) := by
  rw [← IsLocalRing.map_ringEquiv_maximalIdeal (baseIntegersEquiv F)]
  change Ideal.map _ (Ideal.map (baseIntegersEquiv F).toRingHom _) = _
  rw [Ideal.map_map]
  rfl

omit [FiniteDimensional F E] in
theorem closedFibre_isMaximal (hE : LocalGalois.Separable.ArithmeticUnramified F E) :
    ((IsLocalRing.maximalIdeal ↥𝒪[F]).map
      (algebraMap ↥𝒪[F] (extensionIntegers F E))).IsMaximal := by
  rw [map_maximalIdeal, hE.1]
  exact IsLocalRing.maximalIdeal.isMaximal _

theorem closedFibre_finrank :
    Module.finrank 𝓀[F] (closedFibre F E) = Module.finrank F E := by
  rw [← integers_finrank F E]
  exact IsLocalRing.finrank_quotient_map (R := ↥𝒪[F]) (S := extensionIntegers F E)

/-- The field structure of the closed fibre of an unramified extension. -/
@[instance_reducible]
def closedFibreField (hE : LocalGalois.Separable.ArithmeticUnramified F E) :
    Field (closedFibre F E) :=
  haveI := closedFibre_isMaximal F E hE
  Ideal.Quotient.field _

/-- Over an unramified extension, some integer has trace one: lift an element of residue
trace one, whose trace is then a unit. -/
theorem hasTraceOne (hE : LocalGalois.Separable.ArithmeticUnramified F E) :
    Langlands.Algebra.HasTraceOne ↥𝒪[F] (extensionIntegers F E) := by
  let := closedFibreField F E hE
  have : Module.Free 𝓀[F] (closedFibre F E) := Module.Free.of_divisionRing _ _
  have : FiniteDimensional 𝓀[F] (closedFibre F E) :=
    Module.finite_of_finrank_pos (by rw [closedFibre_finrank]; exact Module.finrank_pos)
  have : Algebra.IsSeparable 𝓀[F] (closedFibre F E) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨y, hy⟩ := Algebra.trace_surjective 𝓀[F] (closedFibre F E) 1
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h := Algebra.trace_quotient_mk (R := ↥𝒪[F]) (S := extensionIntegers F E) b
  have hu : IsUnit (Algebra.trace ↥𝒪[F] (extensionIntegers F E) b) := by
    by_contra hn
    have h0 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal ↥𝒪[F])
        (Algebra.trace ↥𝒪[F] (extensionIntegers F E) b) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal _).mpr hn)
    rw [← h] at h0
    exact one_ne_zero (hy.symm.trans h0)
  refine ⟨((hu.unit⁻¹ : (↥𝒪[F])ˣ) : ↥𝒪[F]) • b, ?_⟩
  rw [map_smul, smul_eq_mul]
  exact hu.val_inv_mul

/-- The norm-one kernel of the spectral integers of an unramified extension is smooth. -/
theorem normOne_smooth (hE : LocalGalois.Separable.ArithmeticUnramified F E) :
    Smooth (normOne (CommRingCat.of ↥𝒪[F]) (extensionIntegers F E)).X.hom :=
  normOne_smooth_of_hasTraceOne _ _ (hasTraceOne F E hE)

/-- **Rational norm-one units are integral.** For a quadratic `E/F`, every norm-one unit of
`𝒪_E ⊗ S'`, with `S' ≃ F` as `𝒪[F]`-algebras, is `c ⊗ 1` for a norm-one unit `c` of `𝒪_E`:
its image `x ∈ E` has field norm one, hence spectral norm one by Galois invariance, so
`x` and `x⁻¹` are integral. -/
theorem exists_unit_of_normOne (h2 : Module.finrank F E = 2)
    (S' : Type u) [CommRing S'] [Algebra ↥𝒪[F] S'] (e : S' ≃ₐ[↥𝒪[F]] F)
    (u : (extensionIntegers F E ⊗[CommRingCat.of ↥𝒪[F]] S')ˣ)
    (hu : Langlands.Algebra.tensorNormUnits (CommRingCat.of ↥𝒪[F]) (extensionIntegers F E)
      S' u = 1) :
    ∃ c : (extensionIntegers F E)ˣ, Algebra.norm ↥𝒪[F] (c : extensionIntegers F E) = 1 ∧
      u.val = (c : extensionIntegers F E) ⊗ₜ (1 : S') := by
  have : Algebra.IsQuadraticExtension F E := ⟨h2⟩
  have : Algebra.IsSeparable F E :=
    Algebra.isSeparable_tower_bot_of_isSeparable F E (SeparableClosure F)
  have : IsGalois F E := inferInstance
  let R := CommRingCat.of ↥𝒪[F]
  let B := extensionIntegers F E
  let Ψ : B ⊗[R] S' ≃ₐ[R] F ⊗[R] B :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[R] B) e).trans
      (Algebra.TensorProduct.comm R B F)
  let x : E := genericEquiv F E (Ψ u.val)
  have hxN : Algebra.norm F x = 1 := by
    have h1 : Langlands.Algebra.tensorNorm R B S' u.val = 1 := congrArg Units.val hu
    have h3 := Langlands.Algebra.tensorNorm_naturality (A := R) (B := B) e.toAlgHom u.val
    rw [h1, map_one] at h3
    change Algebra.norm F (genericEquiv F E (Ψ u.val)) = 1
    rw [Algebra.norm_eq_of_algEquiv]
    exact h3
  have hxS : spectralNorm F E x = 1 := spectralNorm_eq_one_of_algebraNorm_eq_one hxN
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, spectralNorm_zero] at hxS
    exact zero_ne_one hxS
  have hxS' : spectralNorm F E x⁻¹ = 1 := by
    apply spectralNorm_eq_one_of_algebraNorm_eq_one
    have h := map_mul (Algebra.norm F) x x⁻¹
    rw [mul_inv_cancel₀ hx0, map_one, hxN, one_mul] at h
    exact h.symm
  let b : B := ⟨x, by change spectralNorm F E x ≤ 1; rw [hxS]⟩
  let b' : B := ⟨x⁻¹, by change spectralNorm F E x⁻¹ ≤ 1; rw [hxS']⟩
  let c : Bˣ := Units.mkOfMulEqOne b b' (Subtype.ext (mul_inv_cancel₀ hx0))
  have hbx : algebraMap B E b = x := rfl
  refine ⟨c, ?_, ?_⟩
  · have hl := Algebra.norm_localization (R := ↥𝒪[F]) (Rₘ := F) (Sₘ := E)
      (nonZeroDivisors ↥𝒪[F]) b
    rw [hbx, hxN] at hl
    apply IsFractionRing.injective ↥𝒪[F] F
    exact hl.symm.trans (map_one _).symm
  · apply Ψ.injective
    apply (genericEquiv F E).injective
    change x = genericEquiv F E (Ψ (b ⊗ₜ (1 : S')))
    change x = genericEquiv F E (e 1 ⊗ₜ b)
    rw [map_one, genericEquiv, Algebra.IsPushout.equiv_tmul, map_one, one_mul]
    exact hbx.symm

/-- **Every norm-one point is integral** for the norm-one model of the spectral integers of an
unramified quadratic extension. -/
theorem integralPoints_eq_top (h2 : Module.finrank F E = 2)
    (hE : LocalGalois.Separable.ArithmeticUnramified F E) :
    (normOneModel F (extensionIntegers F E) E (genericEquiv F E)
      (normOne_smooth F E hE)).integralPoints = ⊤ :=
  NormOneModel.integralPoints_eq_top F (extensionIntegers F E) E (genericEquiv F E)
    (normOne_smooth F E hE) (fun S' _ _ e u hu => exists_unit_of_normOne F E h2 S' e u hu)

/-- **The standard quotient data.** For an unramified quadratic extension `E/F`, the norm-one
torus `R¹_{E/F} G_m` has relative component model data whose neutral integral points are all of
`R¹_{E/F} G_m (F)`, with a reductive quotient whose residue-field points number `q + 1`: the
norm-one model of `𝒪_E` and the identity quotient of its special fibre. -/
theorem exists_quotientData (h2 : Module.finrank F E = 2)
    (hE : LocalGalois.Separable.ArithmeticUnramified F E) :
    ∃ (D' : RelativeComponentModelData 𝒪[F] F (normOne (CommRingCat.of F) E))
      (Q' : SpecialFibreQuotientData D'), Q'.IsReductiveQuotient ∧
        D'.neutral.integralPoints = ⊤ ∧
        Nat.card (rationalPoints Q'.quotient) = Nat.card 𝓀[F] + 1 := by
  have : Algebra.IsSeparable F E :=
    Algebra.isSeparable_tower_bot_of_isSeparable F E (SeparableClosure F)
  let := closedFibreField F E hE
  have hk : Module.finrank 𝓀[F] (closedFibre F E) = 2 := (closedFibre_finrank F E).trans h2
  have hQ := normOneQuotientData_isReductiveQuotient F (extensionIntegers F E) E
    (genericEquiv F E) (normOne_smooth F E hE) (closedFibre F E) (residueEquiv F E)
  refine ⟨_, _, hQ, integralPoints_eq_top F E h2 hE, ?_⟩
  rw [← SpecialFibreQuotientData.localField_index_positivePoints_subgroupOf _ hQ.1 hQ.2.1]
  exact normOne_index_positivePoints_subgroupOf_of_finrank_eq_two F (extensionIntegers F E) E
    (genericEquiv F E) (normOne_smooth F E hE) (closedFibre F E) (residueEquiv F E) hk

end Langlands.BruhatTits.IntegralModels.UnramifiedNormOne
