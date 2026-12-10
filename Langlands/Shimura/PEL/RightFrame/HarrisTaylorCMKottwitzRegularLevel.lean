import Langlands.JacquetLanglands.HarrisAwaySplitting
import Langlands.Representation.Hecke.PrincipalLevelRegularPowers
import Langlands.Representation.Hecke.ProductLevelPowerSupport
import Langlands.Representation.Hecke.SphericalProductNonNilpotence
import Langlands.Shimura.SplitLevelSubgroups
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularSupport
import Langlands.Shimura.PEL.RightFrame.KottwitzSplitLevelHecke
import Langlands.Shimura.Unitary.KottwitzGoodPrimesFactorization
import Langlands.Shimura.Unitary.KottwitzSplitChartMeasureNormalization

/-! # The level at a split place for regular Hecke support -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open scoped TensorProduct

namespace Langlands.Shimura.KottwitzUnramified

open NumberField Langlands.Global Langlands.Global.AdelicFunctoriality AlgebraInvolution

/-- Local inclusion at one rational prime has trivial evaluation at every other place. -/
theorem finiteLocalMap_localInclusion_of_not_mem
    {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
    (τ : AlgebraInvolution ℚ A) (p : ℕ) [Fact p.Prime] (q : Global.FinitePlace ℚ)
    (hq : (p : 𝓞 ℚ) ∉ q.asIdeal)
    (x : τ.Points (FiniteCompletion ℚ (rationalPrimePlace p))) :
    τ.finiteLocalMap q (localInclusion p τ x) = 1 := by
  let f : PrimeToFiniteAdeles p →ₐ[ℚ] FiniteCompletion ℚ q :=
    { toRingHom := RestrictedProduct.evalRingHom
        (fun v : PrimeToFinitePlace p => FiniteCompletion ℚ v.1) ⟨q, hq⟩
      commutes' := fun _ => rfl }
  have hf : f.comp (primeToFiniteRestriction p).toAlgHom = finiteEvaluation q :=
    AlgHom.ext fun _ => rfl
  have haway : (localSplit p τ (localInclusion p τ x)).2 = 1 := by
    rw [localInclusion_apply, ContinuousMulEquiv.apply_symm_apply]
  change τ.pointsMap (finiteEvaluation q) (localInclusion p τ x) = 1
  rw [← hf, ← pointsMap_apply_apply,
    ← finiteAdelicPointsSplit_apply_snd τ p (Fact.out : p.Prime).ne_zero,
    ← show (localSplit p τ (localInclusion p τ x)).2 =
      (τ.finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero (localInclusion p τ x)).2 by rfl,
    haway, _root_.map_one]

end Langlands.Shimura.KottwitzUnramified

namespace Langlands.Shimura.KottwitzLocal

open NumberField Langlands.Conductor Langlands.BaseChange Langlands.Unramified
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.JacquetLanglands
open KottwitzUnramified CompactOpenLevel
open Langlands.Correspondence (sphericalSubgroup)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A] {r p : ℕ} [Fact p.Prime]
  {σ : SecondKindInvolution E F A}
  (c : UnramifiedChart σ (rationalPrimePlace p) (r + 1))
  (hsplit : IsSplitAbovePrime E F p) (w : UpperPlace E F p)

local notation "GLw" => GeneralLinear (r + 1) (splitPlaceField w.1).Carrier
local notation "Loc" => LocalPoints σ (rationalPrimePlace p)
local notation "J" => σ.rationalInvolution.FiniteAdelicPoints

/-- The factors of the split local chart other than the chosen upper place. -/
abbrev OtherUpperFactors (r : ℕ) (w : UpperPlace E F p) :=
  (∀ v : {v : UpperPlace E F p // v ≠ w}, GeneralLinear (r + 1) (splitPlaceField v.1.1).Carrier) ×
    GeneralLinear 1 (PadicField.rational p).Carrier

/-- Split off one upper factor of the unramified chart. -/
def upperFactorSplit : Loc ≃ₜ* GLw × OtherUpperFactors r w := by
  classical
  exact (baseCoordinates c hsplit).trans
    ((continuousMulEquivProdCongr
      (continuousMulEquivPiSplitAt (fun v => GeneralLinear (r + 1) (splitPlaceField v.1).Carrier) w)
      (ContinuousMulEquiv.refl _)).trans (continuousMulEquivProdAssoc _ _ _))

omit [IsScalarTower E F A] in
theorem upperFactorSplit_apply (g : Loc) :
    upperFactorSplit c hsplit w g =
      ((baseCoordinates c hsplit g).1 w,
        ((fun v : {v : UpperPlace E F p // v ≠ w} => (baseCoordinates c hsplit g).1 v.1),
          (baseCoordinates c hsplit g).2)) :=
  rfl

/-- The hyperspecial subgroup in the rest of the split chart. -/
def otherUpperSphericalLevel : Subgroup (OtherUpperFactors r w) :=
  (Subgroup.pi Set.univ (fun v : {v : UpperPlace E F p // v ≠ w} =>
    sphericalSubgroup (splitPlaceField v.1.1) r)).prod
      (sphericalSubgroup (PadicField.rational p) 0)

theorem mem_level_iff_upperFactorSplit {θ : ℂ →+* PadicAlgCl p} (C : GeometricChart c θ) (g : Loc) :
    g ∈ c.level ↔ upperFactorSplit c hsplit w g ∈
      (sphericalSubgroup (splitPlaceField w.1) r).prod (otherUpperSphericalLevel (r := r) w) := by
  classical
  rw [baseCoordinates_mem_level_iff C hsplit, upperFactorSplit_apply, Subgroup.mem_prod,
    otherUpperSphericalLevel, Subgroup.mem_prod, Subgroup.mem_pi]
  constructor
  · rintro ⟨h, hν⟩
    exact ⟨h w, (fun v _ => h v.1), hν⟩
  · rintro ⟨hw, hv, hν⟩
    refine ⟨fun v => ?_, hν⟩
    by_cases h : v = w
    · subst v
      exact hw
    · exact hv ⟨v, h⟩ (Set.mem_univ _)

/-- The adelic group with the selected upper place as the first factor. -/
def adelicUpperFactorSplit :
    J ≃ₜ* GLw × (OtherUpperFactors r w × σ.rationalInvolution.PrimeToPoints p) :=
  (localSplit p σ.rationalInvolution).trans
    ((continuousMulEquivProdCongr (upperFactorSplit c hsplit w) (ContinuousMulEquiv.refl _)).trans
      (continuousMulEquivProdAssoc _ _ _))

omit [IsScalarTower E F A] in
theorem adelicUpperFactorSplit_apply (g : J) :
    adelicUpperFactorSplit c hsplit w g =
      ((upperFactorSplit c hsplit w (σ.rationalInvolution.finiteLocalMap (rationalPrimePlace p) g)).1,
        ((upperFactorSplit c hsplit w (σ.rationalInvolution.finiteLocalMap (rationalPrimePlace p) g)).2,
          (σ.rationalInvolution.finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero g).2)) := by
  change ((upperFactorSplit c hsplit w (localSplit p σ.rationalInvolution g).1).1,
    ((upperFactorSplit c hsplit w (localSplit p σ.rationalInvolution g).1).2,
      (σ.rationalInvolution.finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero g).2)) = _
  rw [localSplit_apply_fst]

/-- The original product level in the coordinates separating the selected upper place. -/
theorem map_level_adelicUpperFactorSplit {θ : ℂ →+* PadicAlgCl p} (C : GeometricChart c θ)
    {K : Subgroup J} {Kaway : Subgroup (σ.rationalInvolution.PrimeToPoints p)}
    (hK : K.map (σ.rationalInvolution.finiteAdelicPointsSplit p
      (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (c.level.comap (σ.rationalInvolution.dividingLocalMap p
        ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway) :
    K.map (adelicUpperFactorSplit c hsplit w).toMulEquiv.toMonoidHom =
      (sphericalSubgroup (splitPlaceField w.1) r).prod
        ((otherUpperSphericalLevel (r := r) w).prod Kaway) := by
  let e := adelicUpperFactorSplit c hsplit w
  let e₀ := σ.rationalInvolution.finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero
  ext x
  obtain ⟨g, rfl⟩ := e.surjective x
  change e.toMulEquiv.toMonoidHom g ∈ K.map e.toMulEquiv.toMonoidHom ↔ _
  rw [Subgroup.mem_map_iff_mem e.injective, ← Subgroup.mem_map_iff_mem
    (f := e₀.toMulEquiv.toMonoidHom) e₀.injective, hK]
  change _ ↔ adelicUpperFactorSplit c hsplit w g ∈ _
  rw [adelicUpperFactorSplit_apply, Subgroup.mem_prod]
  change σ.rationalInvolution.dividingLocalMap p
    ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩ (e₀ g).1 ∈ c.level ∧
      (e₀ g).2 ∈ Kaway ↔ _
  rw [σ.rationalInvolution.dividingLocalMap_finiteAdelicPointsSplit,
    mem_level_iff_upperFactorSplit c hsplit w C, Subgroup.mem_prod]
  exact and_assoc

/-- The compact open principal congruence level at the selected upper place. -/
def upperPrincipalLevel (a : ℕ) : CompactOpenLevel GLw :=
  ⟨principalLevelOpenSubgroup (splitPlaceField w.1).Carrier r a,
    isCompact_principalLevelOpenSubgroup (splitPlaceField w.1).Carrier r a⟩

/-- The local condition retaining the first principal congruence subgroup of the
selected factor when intersected with the chart level. -/
def upperPrincipalLocalCondition (a : ℕ) : Subgroup Loc :=
  (upperPrincipalLevel (r := r) w a).subgroup.comap
    ((MonoidHom.fst _ _).comp (upperFactorSplit c hsplit w).toMulEquiv.toMonoidHom)

/-- Refine the chosen factor to principal level and retain the projection to the other factors. -/
def upperPrincipalRefinedLevel (K : CompactOpenLevel J) (a : ℕ) : CompactOpenLevel J :=
  let e := adelicUpperFactorSplit c hsplit w
  transport e.symm (prod (upperPrincipalLevel w a) (awayProjectionLevel e K))

omit [IsScalarTower E F A] in
theorem map_upperPrincipalRefinedLevel (K : CompactOpenLevel J) (a : ℕ) :
    (upperPrincipalRefinedLevel c hsplit w K a).subgroup.map
        (adelicUpperFactorSplit c hsplit w).toMonoidHom =
      (upperPrincipalLevel w a).subgroup.prod
        (awayProjectionLevel (adelicUpperFactorSplit c hsplit w) K).subgroup :=
  Subgroup.map_comap_eq_self_of_surjective (adelicUpperFactorSplit c hsplit w).surjective _

omit [IsScalarTower E F A] in
/-- The projection of a product level to the other factors is its second subgroup. -/
theorem subgroup_awayProjectionLevel_upperFactor (K : CompactOpenLevel J)
    {Q : Subgroup GLw} {R : Subgroup (OtherUpperFactors r w × σ.rationalInvolution.PrimeToPoints p)}
    (hK : K.subgroup.map (adelicUpperFactorSplit c hsplit w).toMonoidHom = Q.prod R) :
    (awayProjectionLevel (adelicUpperFactorSplit c hsplit w) K).subgroup = R := by
  let e := adelicUpperFactorSplit c hsplit w
  change K.subgroup.map ((MonoidHom.snd _ _).comp e.toMonoidHom) = R
  rw [← Subgroup.map_map, hK]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx.2
  · intro hy
    exact ⟨(1, y), ⟨Q.one_mem, hy⟩, rfl⟩

omit [IsScalarTower E F A] in
/-- At a product level the refinement is the intersection with the principal local condition. -/
theorem subgroup_upperPrincipalRefinedLevel (K : CompactOpenLevel J) (a : ℕ)
    {R : Subgroup (OtherUpperFactors r w × σ.rationalInvolution.PrimeToPoints p)}
    (hK : K.subgroup.map (adelicUpperFactorSplit c hsplit w).toMonoidHom =
      (sphericalSubgroup (splitPlaceField w.1) r).prod R) :
    (upperPrincipalRefinedLevel c hsplit w K a).subgroup =
      K.subgroup ⊓ (upperPrincipalLocalCondition c hsplit w a).comap
        (σ.rationalInvolution.finiteLocalMap (rationalPrimePlace p)).toMonoidHom := by
  let e := adelicUpperFactorSplit c hsplit w
  have hmemK (g : J) : g ∈ K.subgroup ↔
      (e g).1 ∈ sphericalSubgroup (splitPlaceField w.1) r ∧ (e g).2 ∈ R := by
    rw [← Subgroup.mem_map_iff_mem (f := e.toMonoidHom) e.injective, hK]
    rfl
  have hR := subgroup_awayProjectionLevel_upperFactor c hsplit w K hK
  have hle : (upperPrincipalLevel (r := r) w a).subgroup ≤
      sphericalSubgroup (splitPlaceField w.1) r := by
    change principalLevelSubgroup (splitPlaceField w.1).Carrier r a ≤ _
    simpa only [sphericalSubgroup, principalLevelSubgroup_zero] using
      principalLevelSubgroup_antitone (splitPlaceField w.1).Carrier r (Nat.zero_le a)
  ext g
  rw [upperPrincipalRefinedLevel, mem_transport_symm_prod]
  change (e g).1 ∈ (upperPrincipalLevel w a).subgroup ∧
      (e g).2 ∈ (awayProjectionLevel e K).subgroup ↔ g ∈ K.subgroup ∧
    (upperFactorSplit c hsplit w
      (σ.rationalInvolution.finiteLocalMap (rationalPrimePlace p) g)).1 ∈
        (upperPrincipalLevel w a).subgroup
  have hfirst : (e g).1 = (upperFactorSplit c hsplit w
      (σ.rationalInvolution.finiteLocalMap (rationalPrimePlace p) g)).1 :=
    congrArg Prod.fst (adelicUpperFactorSplit_apply c hsplit w g)
  rw [← hfirst, hR, hmemK]
  exact ⟨fun ⟨hx, hy⟩ => ⟨⟨hle hx, hy⟩, hx⟩, fun ⟨⟨_, hy⟩, hx⟩ => ⟨hx, hy⟩⟩

/-- The principal refinement of a sufficiently small level, in opposite-group conventions. -/
def smallUpperPrincipalRefinedLevel (U : σ.rationalInvolution.SmallLevelCategory) (a : ℕ)
    {R : Subgroup (OtherUpperFactors r w × σ.rationalInvolution.PrimeToPoints p)}
    (hU : (inverseOpposite U.obj).subgroup.map
        (adelicUpperFactorSplit c hsplit w).toMonoidHom =
      (sphericalSubgroup (splitPlaceField w.1) r).prod R) :
    σ.rationalInvolution.SmallLevelCategory := by
  let K := upperPrincipalRefinedLevel c hsplit w (inverseOpposite U.obj) a
  let e := inverseOppositeContinuousEquiv (G := J)
  refine ⟨transport e K, U.property.mono ?_⟩
  intro x hx
  have hk : e.symm x ∈ K.subgroup := hx
  have hsub := subgroup_upperPrincipalRefinedLevel c hsplit w (inverseOpposite U.obj) a hU
  have hg := (Subgroup.mem_inf.mp (hsub ▸ hk)).1
  change e (e.symm x) ∈ U.obj.subgroup at hg
  simpa only [e.apply_symm_apply] using hg

omit [IsScalarTower E F A] in
theorem inverseOpposite_smallUpperPrincipalRefinedLevel
    (U : σ.rationalInvolution.SmallLevelCategory) (a : ℕ)
    {R : Subgroup (OtherUpperFactors r w × σ.rationalInvolution.PrimeToPoints p)}
    (hU : (inverseOpposite U.obj).subgroup.map
        (adelicUpperFactorSplit c hsplit w).toMonoidHom =
      (sphericalSubgroup (splitPlaceField w.1) r).prod R) :
    inverseOpposite (smallUpperPrincipalRefinedLevel c hsplit w U a hU).obj =
      upperPrincipalRefinedLevel c hsplit w (inverseOpposite U.obj) a := by
  apply CompactOpenLevel.ext
  ext g
  let e := inverseOppositeContinuousEquiv (G := J)
  let K := upperPrincipalRefinedLevel c hsplit w (inverseOpposite U.obj) a
  change e.symm (e g) ∈ K.subgroup ↔ g ∈ K.subgroup
  rw [e.symm_apply_apply]

open Langlands.GeneralLinear.Iwasawa in
omit [IsScalarTower E F A] in
/-- A positive torus power in the selected coordinate ensures regularity on the whole
double coset of the refined level. -/
theorem isRegularAtPlace_mul_of_upperFactor_power (K : CompactOpenLevel J)
    (π : (splitPlaceField w.1).Carrierˣ)
    (hπ : (splitPlaceField w.1).canonicalTopologicalData.ord
      (π : (splitPlaceField w.1).Carrier) = 1)
    (ν : Fin (r + 1) → ℤ) (hν : StrictAnti ν) {m : ℕ} (hm : 0 < m)
    {g k₁ k₂ : J}
    (hg : (adelicUpperFactorSplit c hsplit w g).1 = torus π ν ^ m)
    (hk₁ : k₁ ∈ (upperPrincipalRefinedLevel c hsplit w K 1).subgroup)
    (hk₂ : k₂ ∈ (upperPrincipalRefinedLevel c hsplit w K 1).subgroup) :
    IsRegularAtPlace c w.1
      (σ.rationalInvolution.finiteLocalMap (rationalPrimePlace p) (k₁ * g * k₂)) := by
  let e := adelicUpperFactorSplit c hsplit w
  have h₁ := ((mem_transport_symm_prod (e := e)).mp hk₁).1
  have h₂ := ((mem_transport_symm_prod (e := e)).mp hk₂).1
  have hcoord (x : J) : (e x).1 = (baseCoordinatesMulEquiv c hsplit
      (σ.rationalInvolution.finiteLocalMap (rationalPrimePlace p) x)).1 w :=
    congrArg Prod.fst (adelicUpperFactorSplit_apply c hsplit w x)
  unfold IsRegularAtPlace
  rw [← baseCoordinatesMulEquiv_fst_val c hsplit _ w, ← hcoord]
  apply charpoly_separable_of_mem_principalLevel_torus_pow (splitPlaceField w.1) π hπ ν hν hm
  refine DoubleCoset.mem_doubleCoset.mpr ⟨(e k₁).1, h₁, (e k₂).1, h₂, ?_⟩
  change (e (k₁ * g * k₂)).1 = (e k₁).1 * torus π ν ^ m * (e k₂).1
  rw [map_mul, map_mul, Prod.fst_mul, Prod.fst_mul, hg]

end Langlands.Shimura.KottwitzLocal

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField Langlands.BaseChange Langlands.Conductor Langlands.Unramified
open Langlands.GeneralLinear.Iwasawa Langlands.Jacquet
open Langlands.Correspondence (sphericalSubgroup)
open CompactOpenLevel KottwitzLocal KottwitzUnramified LevelHecke

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A] {r p : ℕ} [Fact p.Prime]
  (D : CentralSimpleUnitaryData E F A (r + 1))
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) (r + 1))
  (hsplit : IsSplitAbovePrime E F p) (w : UpperPlace E F p) (U : SmallCMLevel D)

local notation "e" => adelicUpperFactorSplit c hsplit w
local notation "J" => D.rationalInvolution.FiniteAdelicPoints
local notation "K" => inverseOpposite U.obj
local notation "I" => upperPrincipalLevel (r := r) w 1
local notation "L" => awayProjectionLevel e K
local notation "P" => upperPrincipalRefinedLevel c hsplit w K 1
local notation "φ" =>
  productTensorHomOfEquiv (I).subgroup (L).subgroup ℂ (e).toMulEquiv
    (map_upperPrincipalRefinedLevel c hsplit w K 1)

universe v

open Langlands.PositiveTraceForms in
omit [IsScalarTower E F A] in
/-- The torus operator in the refined level acts non-nilpotently on the fixed vectors
of an admissible irreducible representation with a vector fixed at the original level. -/
theorem not_isNilpotent_upperPrincipalRefinement
    (hJac : SphericalCompressionNonNilpotentStatement.{0, v})
    {R : Subgroup (OtherUpperFactors r w × D.rationalInvolution.PrimeToPoints p)}
    (hU : (K).subgroup.map (e).toMonoidHom = (sphericalSubgroup (splitPlaceField w.1) r).prod R)
    (π : (splitPlaceField w.1).Carrierˣ)
    (hπ : IsUniformizingElement (ValuativeRel.valuation (splitPlaceField w.1).Carrier) π)
    (ν : Fin (r + 1) → ℤ) (hν : StrictAnti ν)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ J V)
    (hadm : IsAdmissible ρ) (hirr : ρ.IsIrreducible) (hfix : fixedVectors ρ (K).subgroup ≠ ⊥) :
    ¬ IsNilpotent (act (fixedVectors ρ (P).subgroup)
      (φ (normalizedDoubleCoset I (torus π ν) ⊗ₜ[ℂ]
        (1 : LevelHeckeAlgebra ℂ (L).subgroup)))) := by
  have := (splitPlaceField w.1).canonicalGeneralLinearT2Space (r + 1)
  have := (splitPlaceField w.1).canonicalGeneralLinearLocallyCompactSpace (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
    (splitPlaceField w.1).Carrier (r + 1)
  let embed : OtherUpperFactors r w × D.rationalInvolution.PrimeToPoints p → J :=
    fun y => (e).symm (1, y)
  have hEmbed : Continuous embed := (e).symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hInj : Function.Injective embed := fun _ _ h => congrArg Prod.snd ((e).symm.injective h)
  have := T2Space.of_injective_continuous hInj hEmbed
  have : TotallyDisconnectedSpace (OtherUpperFactors r w × D.rationalInvolution.PrimeToPoints p) :=
    ⟨isTotallyDisconnected_of_image hEmbed.continuousOn hInj
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have := (L).isCompact.locallyCompactSpace_of_mem_nhds_of_group
    ((L).openSubgroup.isOpen.mem_nhds ((L).subgroup.one_mem))
  refine not_isNilpotent_sphericalProductCompression e P L
    (map_upperPrincipalRefinedLevel c hsplit w K 1) hJac ?_ ρ hadm hirr hfix
    (fun i => π ^ ν i) ?_ Nat.one_pos
  · rw [subgroup_awayProjectionLevel_upperFactor c hsplit w K hU, hU]
    congr 1
    exact (principalLevelSubgroup_zero (splitPlaceField w.1).Carrier r).symm
  · intro i j hij
    simp only [Units.val_zpow_eq_zpow_val, map_zpow₀]
    exact zpow_right_strictAnti₀ (valuation_pos _ π) hπ.1 (hν hij)

set_option maxHeartbeats 800000 in
omit [IsScalarTower E F A] in
/-- Every power of an element of the positive tensor span has a regular double-coset expansion
at the refined small level. The zero index may use the empty expansion. -/
theorem exists_regularPowerCombination
    {R : Subgroup (OtherUpperFactors r w × D.rationalInvolution.PrimeToPoints p)}
    (hU : (K).subgroup.map (e).toMonoidHom = (sphericalSubgroup (splitPlaceField w.1) r).prod R)
    (π : (splitPlaceField w.1).Carrierˣ)
    (hπ : (splitPlaceField w.1).canonicalTopologicalData.ord
      (π : (splitPlaceField w.1).Carrier) = 1)
    (hπ' : IsUniformizingElement (ValuativeRel.valuation (splitPlaceField w.1).Carrier) π)
    (ν : Fin (r + 1) → ℤ) (hν : StrictAnti ν)
    {x : LevelHeckeAlgebra ℂ (P).subgroup}
    (hx : x ∈ positivePowerTensorSpan φ (normalizedDoubleCoset I (torus π ν))) :
    let U' := smallUpperPrincipalRefinedLevel c hsplit w U 1 hU
    ∃ (s : ℕ → Finset J) (b : ℕ → J → ℂ),
      (∀ m, HasRegularSupportAt D U' p c w.1 (s m) (b m)) ∧
      (∀ m, 0 < m →
        levelHeckeCombination (inverseOpposite U'.obj) ℂ (s m) (b m) =
          levelHeckeCombination (inverseOpposite U'.obj) ℂ (s 1) (b 1) ^ m) ∧
      levelHeckeCombination P ℂ (s 1) (b 1) = x := by
  classical
  intro U'
  have hP : inverseOpposite U'.obj = P :=
    inverseOpposite_smallUpperPrincipalRefinedLevel c hsplit w U 1 hU
  have hrepr (m : ℕ) : ∃ (s : Finset J) (b : J → ℂ),
      HasRegularSupportAt D U' p c w.1 s b ∧
        (0 < m → levelHeckeCombination P ℂ s b = x ^ m) := by
    by_cases hm : 0 < m
    · have hcontract :=
        isIwahoriContraction_torus_principalLevel (splitPlaceField w.1) π hπ' ν hν 1 Nat.one_pos
      obtain ⟨s, b, hs, hb⟩ := exists_doubleCoset_sum_of_mem_positivePowerTensorSpan P I L
        (e).toMulEquiv (map_upperPrincipalRefinedLevel c hsplit w K 1) hcontract
        (pow_mem_positivePowerTensorSpan _ _ hx hm)
      refine ⟨s, b, ?_, fun _ => ?_⟩
      · intro g hg _ k₁ hk₁ k₂ hk₂
        obtain ⟨j, hj, hgj⟩ := hs g hg
        exact isRegularAtPlace_mul_of_upperFactor_power c hsplit w K π hπ ν hν hj hgj
          (hP ▸ hk₁) (hP ▸ hk₂)
      · simpa only [levelHeckeCombination, Algebra.algebraMap_self, RingHom.id_apply] using hb
    · exact ⟨∅, 0, by simp [HasRegularSupportAt], fun h => (hm h).elim⟩
  choose s b hreg hpow using hrepr
  have h₁ := hpow 1 Nat.one_pos
  rw [pow_one] at h₁
  exact ⟨s, b, hreg, fun m hm => by rw [hP, hpow m hm, h₁], h₁⟩

omit [IsScalarTower E F A] in
/-- A local test away from the selected prime lifts through the second Hecke factor. -/
theorem exists_one_tmul_globalizeRational
    {p₀ : ℕ} [Fact p₀.Prime] (hp₀ : p₀ ≠ p)
    (c' : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) (r + 1))
    (Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀))
    (hs : (P).subgroup.map (D.rationalInvolution.finiteAdelicPointsSplit p₀
      (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (c'.level.comap (D.rationalInvolution.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
    (f : LevelHeckeAlgebra ℚ c'.level) :
    ∃ b : LevelHeckeAlgebra ℂ (L).subgroup,
      φ (1 ⊗ₜ[ℂ] b) = globalizeRational hs ℂ f := by
  classical
  have hp₀' : (p₀ : 𝓞 ℚ) ∉ (rationalPrimePlace p).asIdeal := by
    intro hp₀'
    apply hp₀
    have hplace := eq_rationalPrimePlace p₀ hp₀'
    exact congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.symm.injective hplace.symm)
  refine exists_one_tmul_of_support P I L (e).toMulEquiv
    (map_upperPrincipalRefinedLevel c hsplit w K 1) _ fun g hg => ?_
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hg))
  revert hq
  refine QuotientGroup.induction_on q fun x hq => ?_
  rw [localCosetMap_mk] at hq
  have hmem := QuotientGroup.eq.mp hq
  have hprod := Subgroup.mem_map_of_mem (e).toMulEquiv.toMonoidHom hmem
  rw [map_upperPrincipalRefinedLevel, Subgroup.mem_prod] at hprod
  have hx : (e (localInclusion p₀ D.rationalInvolution x)).1 = 1 := by
    rw [adelicUpperFactorSplit_apply,
      finiteLocalMap_localInclusion_of_not_mem _ _ _ hp₀', map_one]
    rfl
  have heq : (e ((localInclusion p₀ D.rationalInvolution x)⁻¹ * g)).1 = (e g).1 := by
    rw [map_mul, map_inv, Prod.fst_mul, Prod.fst_inv, hx, inv_one, one_mul]
  exact heq ▸ hprod.1

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
