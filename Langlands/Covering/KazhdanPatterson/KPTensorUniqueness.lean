import Langlands.Covering.KazhdanPatterson.BlockScalarCommutator
import Langlands.Covering.KazhdanPatterson.BlockTensorTransfer
import Langlands.Covering.KazhdanPatterson.CoverCenter
import Langlands.Representation.Clifford.TwistSeparation

/-! # Uniqueness of the metaplectic tensor product

Conjugation by the lift of a block scalar `μ` multiplies a genuine representation of the covered
Levi by the character `x ↦ ε(c_μ(x))`, where `c_μ` is the commutator character of `μ`. These
characters are trivial on the ambient centre and on the determinant-power subgroup, and when the
pairing `H` is skew-symmetric with radical the `e`-th powers, an element on which all of them are
trivial is the product of a central element and an element of the determinant-power subgroup.
Combined with the Clifford-theoretic comparison of restrictions, any two metaplectic tensor
products of the same block representations with the same central character are isomorphic.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Representation
open GeneralLinear (BlockShape determinant scalar scalarToCenter)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe uF uA uV

section Algebra

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (c : ℤ)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ (MonoidHom.id A)
    (B.leviEmbedding F))
  (ε : A →* ℂˣ)

/-- The characters `x ↦ ε(c_μ(x))` of the covered Levi, where `c_μ` is the commutator character of
the block scalar `μ` evaluated at the block coordinates of `x`, as a homomorphism in `μ`. -/
def blockScalarTwist : (Fin B.length → Fˣ) →* leviPreimage B σ →* ℂˣ :=
  (MonoidHom.compHom' (coveredLeviBlockProjection B σ)).comp
    ((MonoidHom.compHom ε).comp
      ((blockLeviCocycle B κ H c).centralCommutatorHom.comp (B.blockScalarToCenter F)))

theorem blockScalarTwist_apply (μ : Fin B.length → Fˣ) (x : leviPreimage B σ) :
    blockScalarTwist B c κ H σ ε μ x =
      ε ((blockLeviCocycle B κ H c).centralCommutatorCharacter (B.blockScalarToCenter F μ)
        (coveredLeviBlockProjection B σ x)) :=
  rfl

/-- Conjugation by the lift of a central element `z` of the standard Levi multiplies each element
by the coefficient of its commutator character. -/
theorem coveredLeviCentralLift_conj (z : Subgroup.center (B.Levi F)) (x : leviPreimage B σ) :
    coveredLeviCentralLift B c κ H σ m z * x * (coveredLeviCentralLift B c κ H σ m z)⁻¹ =
      leviPreimageCoefficientInclusion B σ
          ((blockLeviCocycle B κ H c).centralCommutatorCharacter z
            (coveredLeviBlockProjection B σ x)) * x := by
  rw [← commutatorElement_coveredLeviCentralLift, commutatorElement_def, inv_mul_cancel_right]

/-- On a representation on which the coefficients act through `ε`, conjugation by the lift of the
block scalar `μ` multiplies the action by the character `blockScalarTwist μ`. -/
theorem blockScalarTwist_conj {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (leviPreimage B σ) V)
    (hρ : ∀ (a : A) (v : V), ρ (leviPreimageCoefficientInclusion B σ a) v = (ε a : ℂ) • v)
    (μ : Fin B.length → Fˣ) (x : leviPreimage B σ) :
    ρ (coveredLeviCentralLift B c κ H σ m (B.blockScalarToCenter F μ) * x *
        (coveredLeviCentralLift B c κ H σ m (B.blockScalarToCenter F μ))⁻¹) =
      (blockScalarTwist B c κ H σ ε μ x : ℂ) • ρ x := by
  rw [coveredLeviCentralLift_conj, map_mul]
  apply LinearMap.ext
  intro v
  rw [Module.End.mul_apply, hρ, LinearMap.smul_apply]
  rfl

include m in
/-- A representation on which the coefficients act through `ε` is isomorphic to its twist by
every character `blockScalarTwist μ`. -/
theorem nonempty_equiv_twist_blockScalarTwist {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (leviPreimage B σ) V)
    (hρ : ∀ (a : A) (v : V), ρ (leviPreimageCoefficientInclusion B σ a) v = (ε a : ℂ) • v)
    (μ : Fin B.length → Fˣ) :
    Nonempty (ρ.Equiv (Langlands.twist (blockScalarTwist B c κ H σ ε μ) ρ)) :=
  ⟨Clifford.equivTwistOfConj ρ _ _ (blockScalarTwist_conj B c κ H σ m ε ρ hρ μ)⟩

theorem leviPreimageCoefficientInclusion_injective :
    Function.Injective (leviPreimageCoefficientInclusion B σ) := fun _ _ h =>
  NormalizedTwoCocycle.Extension.inl_injective σ (congrArg Subtype.val h)

include m in
/-- The characters `blockScalarTwist μ` are trivial on the ambient centre. -/
theorem blockScalarTwist_eq_one_of_mem_center (μ : Fin B.length → Fˣ) (x : leviPreimage B σ)
    (hx : x ∈ coveredLeviAmbientCenter B σ) :
    blockScalarTwist B c κ H σ ε μ x = 1 := by
  have hx' : (x : σ.Extension) ∈ Subgroup.center σ.Extension := Subgroup.mem_subgroupOf.mp hx
  have hcomm : ⁅coveredLeviCentralLift B c κ H σ m (B.blockScalarToCenter F μ), x⁆ = 1 := by
    rw [commutatorElement_eq_one_iff_mul_comm]
    exact Subtype.ext (Subgroup.mem_center_iff.mp hx' _)
  rw [commutatorElement_coveredLeviCentralLift,
    map_eq_one_iff _ (leviPreimageCoefficientInclusion_injective B σ)] at hcomm
  rw [blockScalarTwist_apply, hcomm, map_one]

variable (hτ : ∀ (i : Fin B.length) (t u : Fin (B.size i) → Fˣ),
    twistedBlockCocycle B κ H c i (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹) (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)

include hτ hskew he hexp in
/-- The characters `blockScalarTwist μ` are trivial on the determinant-power subgroup. -/
theorem blockScalarTwist_eq_one_of_mem_power (μ : Fin B.length → Fˣ) (x : leviPreimage B σ)
    (hx : x ∈ coveredLeviPowerSubgroup B e σ) :
    blockScalarTwist B c κ H σ ε μ x = 1 := by
  have hx' := (mem_blockPowerQuotientMap_ker_iff B e (coveredLeviBlockProjection B σ x)).mp hx
  choose w hw using hx'
  simp only [powMonoidHom_apply] at hw
  have h1 (a : Fˣ) (j : Fin B.length) :
      H a (determinant (coveredLeviBlockProjection B σ x j)) = 1 := by
    rw [← hw j, map_pow, hexp]
  have h2 (a : Fˣ) : H a (∏ j, determinant (coveredLeviBlockProjection B σ x j)) = 1 := by
    rw [map_prod]
    exact Finset.prod_eq_one fun j _ => h1 a j
  rw [blockScalarTwist_apply,
    commutatorCharacter_blockScalarToCenter H c B κ hτ hskew e he hexp μ, h2]
  simp only [h1, Finset.prod_const_one, one_zpow, inv_one, mul_one, map_one]

include hτ hskew he hexp in
/-- The value of `blockScalarTwist` at the block scalar that is `ν` in block `a` and `1`
elsewhere. -/
theorem blockScalarTwist_mulSingle (a : Fin B.length) (ν : Fˣ) (x : leviPreimage B σ) :
    blockScalarTwist B c κ H σ ε (Pi.mulSingle a ν) x =
      ε (H ν (blockScalarCommutatorUnit B c a (coveredLeviBlockProjection B σ x))) := by
  rw [blockScalarTwist_apply, blockScalarToCenter_mulSingle,
    blockLeviCocycle_centralCommutatorCharacter B c κ H hτ hskew e he hexp a ν]
  rfl

include hτ hskew he hexp in
/-- If every character `blockScalarTwist μ` is trivial at `x`, then `x` is the product of an
element of the ambient centre and an element of the determinant-power subgroup. This uses the
Kazhdan–Patterson torus law of the ambient cocycle, a skew-symmetric pairing `H` whose radical
consists of the `e`-th powers, and a faithful `ε`. -/
theorem mem_sup_of_blockScalarTwist_eq_one (hr : 0 < r)
    (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ e = a) (hε : Function.Injective ε)
    (x : leviPreimage B σ) (hx : ∀ μ, blockScalarTwist B c κ H σ ε μ x = 1) :
    x ∈ coveredLeviAmbientCenter B σ ⊔ coveredLeviPowerSubgroup B e σ := by
  set g := coveredLeviBlockProjection B σ x with hg
  set d : Fˣ := ∏ i, determinant (g i) with hd
  set l : Fˣ := d ^ (2 * c + 1) with hl
  have hu (a : Fin B.length) : ∃ w : Fˣ, w ^ e = l ^ B.size a / determinant (g a) := by
    refine (hrad _).mp fun ν => ?_
    have h := hx (Pi.mulSingle a ν)
    rw [blockScalarTwist_mulSingle B c κ H σ ε hτ hskew e he hexp,
      map_eq_one_iff _ hε, blockScalarCommutatorUnit_apply] at h
    have hX : l ^ B.size a = d ^ ((B.size a : ℤ) * (2 * c + 1)) := by
      rw [mul_comm, zpow_mul, zpow_natCast]
    rw [hskew, hX, h, inv_one]
  choose w hw using hu
  have hprod : ∏ a, w a ^ e = l ^ r / d := by
    rw [Finset.prod_congr rfl fun a _ => hw a, Finset.prod_div_distrib,
      Finset.prod_pow_eq_pow_sum, B.sum_eq]
  have hcenter : sectionMap σ (scalar l) ∈ Subgroup.center σ.Extension := by
    refine (cover_mem_center_iff_scalar_power σ H c hσ hr hskew e he hexp hrad _).mpr
      ⟨l, rfl, (∏ a, w a) ^ (2 * c + 1), ?_⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← Finset.prod_pow, hprod,
      div_zpow, ← zpow_natCast, ← zpow_mul, ← hl,
      show (r : ℤ) - 1 + 2 * r * c = r * (2 * c + 1) - 1 by ring, zpow_sub_one, div_eq_mul_inv]
  let z : leviPreimage B σ := ⟨sectionMap σ (scalar l), center_le_leviPreimage B σ hcenter⟩
  have hz : z ∈ coveredLeviAmbientCenter B σ := Subgroup.mem_subgroupOf.mpr hcenter
  have hproj : coveredLeviBlockProjection B σ z = fun _ => scalar l := by
    apply B.leviEmbedding_injective F
    rw [leviEmbedding_coveredLeviBlockProjection, B.leviEmbedding_diagonalScalar F l]
    rfl
  have hN : z⁻¹ * x ∈ coveredLeviPowerSubgroup B e σ := by
    change coveredLeviBlockProjection B σ (z⁻¹ * x) ∈ (blockPowerQuotientMap (F := F) B e).ker
    rw [mem_blockPowerQuotientMap_ker_iff, map_mul, map_inv, hproj]
    intro i
    refine ⟨(w i)⁻¹, ?_⟩
    change (w i)⁻¹ ^ e = determinant ((scalar l)⁻¹ * g i)
    rw [map_mul, map_inv, determinant_scalar_eq_pow (B.size i) l, inv_pow, hw i, inv_div,
      div_eq_inv_mul]
  have h := Subgroup.mul_mem_sup hz hN
  rwa [mul_inv_cancel_left] at h

end Algebra

section Uniqueness

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)
  (π : ∀ i : Fin B.length,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    GenuineSmoothRep.{uA, max uF uA, uV} (inl (twistedBlockCocycle B κ H c i)) ε)

/-- Two metaplectic tensor products of the same irreducible block representations with the same
central character are isomorphic, when the ambient cocycle and the twisted block cocycles have
the Kazhdan–Patterson torus law and `H` is skew-symmetric with radical the `e`-th powers. -/
theorem nonempty_iso_of_isGenuineMetaplecticTensorProduct [Countable A] (hr : 0 < r)
    (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hτ : ∀ (i : Fin B.length) (t u : Fin (B.size i) → Fˣ),
      twistedBlockCocycle B κ H c i (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ e = a)
    (hπ : ∀ i : Fin B.length,
      letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
      (π i).obj.IsIrreducible)
    (ω : Subgroup.center σ.Extension →* ℂˣ)
    (τ τ' : letI : TopologicalSpace σ.Extension := D.topology
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε)
    (h : IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π ω τ)
    (h' : IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π ω τ') :
    Nonempty (τ ≅ τ') := by
  let : TopologicalSpace σ.Extension := D.topology
  obtain ⟨hirr, hω, f, x, hx⟩ := h
  obtain ⟨hirr', hω', f', x', hx'⟩ := h'
  obtain ⟨P, hP⟩ := exists_coveredLeviPowerRestriction_intertwining B e σ he D ε κ H c m hexp Dᵢ
    hB π (isIrreducible_blockCoverExternal B ε κ H c Dᵢ π hπ) τ τ' hirr f x hx f' x' hx'
  have : (coveredLeviPowerSubgroup B e σ).FiniteIndex :=
    coveredLeviPowerSubgroup_finiteIndex B e σ he
  have : (coveredLeviAmbientCenter B σ ⊔ coveredLeviPowerSubgroup B e σ).FiniteIndex :=
    Subgroup.finiteIndex_of_le le_sup_right
  have : (coveredLeviAmbientCenter B σ ⊔ coveredLeviPowerSubgroup B e σ).Normal :=
    Subgroup.sup_normal _ _
  obtain ⟨E⟩ := Clifford.nonempty_equiv_of_separating_twists (coveredLeviPowerSubgroup B e σ)
    (coveredLeviAmbientCenter B σ) (commutatorElement_mem_coveredLeviPowerSubgroup B e σ)
    (blockScalarTwist B c κ H σ ε.val)
    (fun μ => sup_le (fun y hy => blockScalarTwist_eq_one_of_mem_center B c κ H σ m ε.val μ y hy)
      (fun y hy => blockScalarTwist_eq_one_of_mem_power B c κ H σ ε.val hτ hskew e he hexp μ y hy))
    (mem_sup_of_blockScalarTwist_eq_one B c κ H σ ε.val hτ hskew e he hexp hr hσ hrad
      ε.property)
    τ.obj.representation τ'.obj.representation hirr hirr'
    (nonempty_equiv_twist_blockScalarTwist B c κ H σ m ε.val τ'.obj.representation
      (fun a v => τ'.property a v))
    (coveredLeviCenterCharacter B σ ω) (fun z v => hω (coveredLeviAmbientCenterEquiv B σ z) v)
    (fun z v => hω' (coveredLeviAmbientCenterEquiv B σ z) v)
    (SmoothRep.hom f x) hx P hP
  exact ⟨ObjectProperty.isoMk _ (SmoothRep.mkIso E)⟩

end Uniqueness

end Langlands.KazhdanPatterson
