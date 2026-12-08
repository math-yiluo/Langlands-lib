import Langlands.Shimura.PEL.HarrisCoefficientPrimeValuation
import Langlands.Shimura.PEL.HarrisKottwitzTameCoefficientLevel

/-! # The single-place coefficient levels in the Harris tame tower -/

noncomputable section

open CategoryTheory NumberField Opposite
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.Coefficients
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
variable {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
variable [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
variable {C : HarrisSignatureCharts D.toSecondKindInvolution n
  (harrisCMSection E (algebraMap L F) τ₀)}
variable {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
variable (Kp : PrimeLocalHyperspecialLevel D C p Dat) (U : SmallTameLevel D p)
variable {K : Type} [Field K] [NumberField K]
variable {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
variable (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove K ℓ.1)

local notation "split" => cmPrimeToSplit D p (Fact.out : p.Prime).ne_zero
local notation "wide" => Kp.smallProductLevelFunctor.obj U
local notation "ordinary" => inverseOpposite (wide).obj
local notation "Oλ" => CoefficientIntegers lam.1
local notation "𝔪" => IsLocalRing.maximalIdeal Oλ
local notation "m" => harrisCoefficientPrime ℓ.1

private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

/-- Insertion into the full level by the identity at `p`, followed by inverse-unop. -/
def cmTameOrdinaryLevelHom : U.obj.subgroup →* (ordinary).subgroup :=
  (inverseOppositeEquiv (wide).obj).toMonoidHom.comp
    (((awayHom split).comp U.obj.subgroup.subtype).codRestrict (wide).obj.subgroup
      (fun g => awayHom_mem_transport_symm_prod split Kp.dividingLevel g.property))

omit [IsCMField F] in
private theorem continuous_cmTameOrdinaryLevelHom :
    Continuous (cmTameOrdinaryLevelHom Kp U) :=
  (continuous_inverseOppositeEquiv (wide).obj).comp
    (((split).symm.continuous.comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _)

omit [IsCMField F] [IsScalarTower E F A] [Module.Finite K W] in
/-- The full coefficient representation of a tame element is evaluation at
the coefficient place of its inverse-unop tame component. -/
theorem cmHarrisPlaceAction_awayHom (g : TameGroup D p) :
    ρ.placeAction ℓ.1 lam.1 (MulOpposite.unop (awayHom split g))⁻¹ =
      ρ.actVia (FiniteExtension.completionMap ℓ.1 lam.1).toRatAlgHom
        (DefiniteForms.primeToLocalMap D.rationalInvolution p ℓ g.unop⁻¹) := by
  unfold AlgebraInvolution.AlgebraicRepresentation.placeAction
    AlgebraInvolution.AlgebraicRepresentation.finiteAdelicVia
  rw [MonoidHom.comp_apply, ContinuousMonoidHom.coe_toMonoidHom]
  apply congrArg (ρ.actVia (FiniteExtension.completionMap ℓ.1 lam.1).toRatAlgHom)
  change D.rationalInvolution.finiteLocalMap ℓ.1
    (MulOpposite.unop (awayHom split g))⁻¹ = _
  rw [← DefiniteForms.primeToLocalMap_finiteAdelicPointsSplit D.rationalInvolution
    (Fact.out : p.Prime).ne_zero ℓ]
  rw [map_inv, Prod.snd_inv]
  congr 1
  apply congrArg Inv.inv
  change ((D.rationalInvolution.finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero)
    ((D.rationalInvolution.finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero).symm
      (1, g.unop))).2 = g.unop
  rw [ContinuousMulEquiv.apply_symm_apply]

/-- The Harris coefficient lattice at the chosen place of the coefficient field. -/
abbrev cmHarrisTameLambdaLattice :=
  algebraicCompactCoefficientLattice ρ ℓ.1 lam.1 ordinary

local notation "Λ" => cmHarrisTameLambdaLattice Kp U ρ ℓ lam
local notation "tameHom" => cmTameOrdinaryLevelHom Kp U

/-- The integral action of the tame level on the single-place coefficient lattice. -/
def cmHarrisTameLambdaLatticeAction : Action (ModuleCat.{0} Oλ) U.obj.subgroup where
  V := (Λ).action.V
  ρ := (Λ).action.ρ.comp tameHom

local notation "M" => cmHarrisTameLambdaLatticeAction Kp U ρ ℓ lam
local notation "N[" k "]" => congruenceKernel 𝔪 M k

private theorem congruenceKernel_of_ideal_le
    {R G : Type} [CommRing R] [Group G] {I J : Ideal R} (h : I ≤ J)
    (V : Action (ModuleCat.{0} R) G) (k : ℕ) :
    congruenceKernel I V k ≤ congruenceKernel J V k := by
  intro g hg
  rw [mem_congruenceKernel] at hg ⊢
  intro x
  exact (Submodule.Quotient.eq _).mpr
    (Submodule.smul_mono_left (pow_le_pow_left' h k) ((Submodule.Quotient.eq _).mp (hg x)))

omit [Fact p.Prime] in
private theorem coefficientScalarIdeal_le_maximalIdeal :
    coefficientScalarIdeal lam.1 m ≤ 𝔪 := by
  unfold coefficientScalarIdeal
  exact (Ideal.span_singleton_le_iff_mem (α := (Oλ : Type)) 𝔪).mpr
    ((IsLocalRing.mem_maximalIdeal (m : Oλ)).2 (harrisCoefficientPrime_not_isUnit ℓ.1 lam))

omit [IsCMField F] in
private theorem congruenceKernel_tame_comap (I : Ideal Oλ) (k : ℕ) :
    congruenceKernel I M k = (congruenceKernel I (Λ).action k).comap tameHom := rfl

omit [IsCMField F] in
private theorem cmHarrisTameLambdaKernel_isOpen (k : ℕ) :
    IsOpen (N[k] : Set U.obj.subgroup) := by
  have ho : IsOpen (congruenceKernel (coefficientScalarIdeal lam.1 m) M k : Set U.obj.subgroup) :=
    (algebraicCompactCoefficient_congruenceKernel ρ ℓ.1 lam.1 ordinary m
      (harrisCoefficientPrime_ne_zero ℓ.1) k).1.preimage (continuous_cmTameOrdinaryLevelHom Kp U)
  exact Subgroup.isOpen_mono
    (congruenceKernel_of_ideal_le (coefficientScalarIdeal_le_maximalIdeal ℓ lam) M k) ho

/-- The compact open tame level cut out by reduction modulo the `k`th power
of the maximal ideal at the chosen coefficient place. -/
def cmHarrisTameLambdaLevel (k : ℕ) : SmallTameLevel D p :=
  ⟨U.obj.sublevel N[k] (cmHarrisTameLambdaKernel_isOpen Kp U ρ ℓ lam k),
    U.property.mono (LevelSpace.sublevelSubgroup_le _ _)⟩

local notation "V[" k "]" => cmHarrisTameLambdaLevel Kp U ρ ℓ lam k

omit [IsCMField F] in
theorem cmHarrisTameLambdaLevel_le (k : ℕ) : (V[k]).obj.subgroup ≤ U.obj.subgroup :=
  LevelSpace.sublevelSubgroup_le _ _

omit [IsCMField F] in
theorem mem_cmHarrisTameLambdaLevel (k : ℕ) (g : U.obj.subgroup) :
    g.1 ∈ (V[k]).obj.subgroup ↔ g ∈ N[k] := by
  change g.1 ∈ (N[k]).map U.obj.subgroup.subtype ↔ _
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, h⟩
    exact (Subtype.ext h : x = g) ▸ hx
  · intro hg
    exact ⟨g, hg, rfl⟩

omit [IsCMField F] in
theorem cmHarrisTameLambdaLevel_subgroupOf (k : ℕ) :
    ((V[k]).obj.subgroup.subgroupOf U.obj.subgroup) = N[k] :=
  Subgroup.ext (mem_cmHarrisTameLambdaLevel Kp U ρ ℓ lam k)

instance cmHarrisTameLambdaLevel_normal (k : ℕ) :
    ((V[k]).obj.subgroup.subgroupOf U.obj.subgroup).Normal := by
  rw [cmHarrisTameLambdaLevel_subgroupOf]
  infer_instance

/-- The single-place levels form a decreasing tower, with all transition maps
given by the forgetting arrow. -/
def cmHarrisTameLambdaLevels : ℕᵒᵖ ⥤ SmallTameLevel D p where
  obj k := V[k.unop]
  map f := ObjectProperty.homMk (inclusion (LevelSpace.sublevelSubgroup_mono U.obj.subgroup
    (congruenceKernel_antitone 𝔪 M (leOfHom f.unop))))
  map_id _ := by apply ObjectProperty.hom_ext; apply CompactOpenLevel.Arrow.ext; rfl
  map_comp _ _ := by
    apply ObjectProperty.hom_ext
    apply CompactOpenLevel.Arrow.ext
    exact (mul_one 1).symm

/-- At equal exponents the all-place tame coefficient level refines the
single-place level. The rational coefficient prime lies in the maximal ideal
of the chosen coefficient ring. -/
theorem cmHarrisTameCoefficientLevel_le_lambda (k : ℕ) :
    (cmHarrisTameCoefficientLevel Kp ρ ℓ U m (harrisCoefficientPrime_ne_zero ℓ.1) k).obj.subgroup ≤
      (V[k]).obj.subgroup := by
  intro g hg
  let gU : U.obj.subgroup :=
    ⟨g, cmHarrisTameCoefficientLevel_le Kp ρ ℓ U m (harrisCoefficientPrime_ne_zero ℓ.1) k hg⟩
  let gFull : (wide).obj.subgroup :=
    ⟨awayHom split g, awayHom_mem_transport_symm_prod split Kp.dividingLevel gU.property⟩
  have hFull : gFull ∈ cmHarrisCongruenceKernel D ρ ℓ.1 (wide) m k := by
    rw [← cmHarrisCoefficientLevel_subgroupOf D ρ ℓ.1 (wide) m (harrisCoefficientPrime_ne_zero ℓ.1)]
    change awayHom split g ∈ (cmHarrisCoefficientLevel D ρ ℓ.1 (wide) m
      (harrisCoefficientPrime_ne_zero ℓ.1) k).obj.subgroup
    rw [← cmHarrisTameCoefficientLevel_product Kp ρ ℓ U m (harrisCoefficientPrime_ne_zero ℓ.1) k]
    exact awayHom_mem_transport_symm_prod split Kp.dividingLevel hg
  have hLocal := (mem_cmHarrisCongruenceKernel D ρ ℓ.1 (wide) m k gFull).mp hFull lam
  apply (mem_cmHarrisTameLambdaLevel Kp U ρ ℓ lam k gU).mpr
  rw [congruenceKernel_tame_comap]
  exact congruenceKernel_of_ideal_le (coefficientScalarIdeal_le_maximalIdeal ℓ lam) (Λ).action k hLocal

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
