import Langlands.Shimura.PEL.HarrisTaylorCMBettiLattice
import Langlands.Shimura.PEL.HarrisTaylorCMBettiTransport
import Langlands.Shimura.PEL.HarrisTaylorCMNormalActions
import Langlands.Topology.LocallyConstant.QuotientDescent

/-! # Descent of reduced Harris Betti lattice sections through the actual coefficient levels

For `m ≠ 0`, the relative reduction modulo `m^j` of an integral Betti-frame section descends
from the adelic preimage of an open to its preimage in the `j`-th fine coefficient level
(`cmHarrisBettiLatticeReduce`). The descended function is equivariant for the residual
coefficient action (`cmHarrisBettiCoefficientSections`). -/

noncomputable section

open CategoryTheory TopologicalSpace Topology Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Global Langlands.Shimura.Coefficients

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Langlands.Global.FinitePlace ℚ) (U : SmallCMLevel D)

local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "R" => HarrisCoefficientIntegers K p
local notation "B" => K ⊗[ℚ] FiniteCompletion ℚ p
local notation "Points" => (C.Domain × Gf)
local notation "Kf" => CompactOpenLevel.inverseOpposite U.obj
local notation "eU" => CompactOpenLevel.inverseOppositeEquiv U.obj
local notation "Λ" => harrisLattice ρ p Kf

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
@[simp] theorem cmHarrisComplexPointTower_inclusion_projection
    {V U : SmallCMLevel D} (hVU : V.obj.subgroup ≤ U.obj.subgroup) (x : Points) :
    (cmHarrisComplexPointTower D C).map (smallCMInclusion D hVU)
      (cmHarrisComplexProjection D C V x) = cmHarrisComplexProjection D C U x := by
  rw [← cmHarrisComplexProjection_transportLift]
  simp [cmHarrisComplexTransportLift, cmHarrisInverseOppositeLevel, smallCMInclusion,
    CompactOpenLevel.inclusion]

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
@[simp] theorem cmHarrisComplexPointTower_inverseArrow_projection
    {V : SmallCMLevel D} (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal] (a : U.obj.subgroup) (x : Points) :
    (cmHarrisComplexPointTower D C).map (smallCMNormalInverseArrow D U V hVU a)
      (cmHarrisComplexProjection D C V x) =
        cmHarrisComplexProjection D C V (x.1, x.2 * MulOpposite.unop a.1) := by
  rw [← cmHarrisComplexProjection_transportLift]
  simp [cmHarrisComplexTransportLift, cmHarrisInverseOppositeLevel]

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The projections from the adelic domain are quotient maps in the given topology. -/
theorem isQuotientMap_cmHarrisComplexProjection (V : SmallCMLevel D) :
    IsQuotientMap (cmHarrisComplexProjection D C V) :=
  isQuotientMap_quotient_mk'

variable (m : ℕ) (hm : m ≠ 0)

local notation "V(" j ")" => cmHarrisCoefficientLevel D ρ p U m hm j
local notation "proj(" j ")" => (cmHarrisCoefficientLevelProjection D ρ p U m hm).app (op j)
local notation "q(" j ")" => cmHarrisComplexProjection D C (V(j))
local notation "X" => cmHarrisComplexPointTower D C
local notation "M(" j ")" => ((cmHarrisCoefficientDiagram D ρ p U m hm).obj.obj (op j))
local notation "deck(" j "," a ")" => (X).map (smallCMNormalInverseArrow D U (V(j))
  (cmHarrisCoefficientLevel_le D ρ p U m hm j) a)

/-- The identity-induced fine level cuts out the ordinary coefficient kernel under
inverse-unop, including on an element already in the ordinary coarse level. -/
theorem mem_cmHarrisBettiCoefficientLevel_iff (j : ℕ) (a : (Kf).subgroup) :
    (a : Gf) ∈ (CompactOpenLevel.inverseOpposite (V(j)).obj).subgroup ↔
      a ∈ harrisCongruenceKernel ρ p Kf m j := by
  change ((eU).symm a) ∈ (V(j)).obj.subgroup.subgroupOf U.obj.subgroup ↔ _
  rw [cmHarrisCoefficientLevel_subgroupOf, cmHarrisCongruenceKernel_eq]
  change eU ((eU).symm a) ∈ harrisCongruenceKernel ρ p Kf m j ↔ _
  rw [MulEquiv.apply_symm_apply]

/-- The map of complex points from the `j`-th fine coefficient level to the coarse level. -/
def cmHarrisBettiFineToCoarse (j : ℕ) :
    C(cmHarrisComplexPoints D C (V(j)), cmHarrisComplexPoints D C U) :=
  ((X).map (smallCMInclusion D (cmHarrisCoefficientLevel_le D ρ p U m hm j))).hom

@[simp] theorem cmHarrisBettiFineToCoarse_projection (j : ℕ) (x : Points) :
    cmHarrisBettiFineToCoarse D C ρ p U m hm j (q(j) x) = cmHarrisComplexProjection D C U x :=
  cmHarrisComplexPointTower_inclusion_projection D C (cmHarrisCoefficientLevel_le D ρ p U m hm j) x

variable (O : Opens (cmHarrisComplexPoints D C U))

local notation "Up" => cmHarrisComplexProjection D C U ⁻¹' (O : Set _)
local notation "Fine(" j ")" => cmHarrisBettiFineToCoarse D C ρ p U m hm j ⁻¹'
  (O : Set (cmHarrisComplexPoints D C U))

/-- The fine quotient on the preimage of an open of the coarse Betti level. -/
def cmHarrisBettiCoefficientProjection (j : ℕ) (x : Up) : Fine(j) :=
  ⟨q(j) x.1, by
    change cmHarrisBettiFineToCoarse D C ρ p U m hm j (q(j) x.1) ∈ (O : Set (cmHarrisComplexPoints D C U))
    rw [cmHarrisBettiFineToCoarse_projection]
    exact x.2⟩

/-- Restricting the quotient to this open preimage again gives a quotient map. -/
theorem isQuotientMap_cmHarrisBettiCoefficientProjection (j : ℕ) :
    IsQuotientMap (cmHarrisBettiCoefficientProjection D C ρ p U m hm O j) := by
  have hset : q(j) ⁻¹' Fine(j) = Up := by
    ext x
    change cmHarrisBettiFineToCoarse D C ρ p U m hm j (q(j) x) ∈ (O : Set (cmHarrisComplexPoints D C U)) ↔ _
    rw [cmHarrisBettiFineToCoarse_projection]
    rfl
  have hopen : IsOpen (Fine(j) : Set (cmHarrisComplexPoints D C (V(j)))) :=
    O.isOpen.preimage (cmHarrisBettiFineToCoarse D C ρ p U m hm j).continuous
  have restrict (T : Set Points) (hT : q(j) ⁻¹' Fine(j) = T) :
      IsQuotientMap (fun x : T => (⟨q(j) x.1, hT.symm ▸ x.2⟩ : Fine(j))) := by
    subst T
    exact (isQuotientMap_cmHarrisComplexProjection D C (V(j))).restrictPreimage_isOpen hopen
  exact restrict _ hset

/-- A right transporter preserves the preimage of the open of the coarse level. -/
def cmHarrisBettiCoefficientDeck (j : ℕ) (a : U.obj.subgroup) (x : Fine(j)) : Fine(j) :=
  ⟨deck(j,a) x.1, by
    obtain ⟨y, rfl⟩ :=
      (isQuotientMap_cmHarrisBettiCoefficientProjection D C ρ p U m hm O j).surjective x
    change cmHarrisBettiFineToCoarse D C ρ p U m hm j (deck(j,a) (q(j) y.1)) ∈ (O : Set (cmHarrisComplexPoints D C U))
    rw [cmHarrisComplexPointTower_inverseArrow_projection, cmHarrisBettiFineToCoarse_projection]
    have he : cmHarrisComplexProjection D C U (y.1.1, y.1.2 * MulOpposite.unop a.1) =
        cmHarrisComplexProjection D C U y.1 := by
      symm
      apply (LevelSpace.mk_eq_mk (ι := D.rationalInvolution.finiteAdelicDiagonal)
        (Kf).subgroup y.1 _).2
      refine ⟨1, MulOpposite.unop a.1, ?_, ?_, ?_⟩
      · rw [CompactOpenLevel.mem_inverseOpposite]
        simp
      · simp
      · simp
    exact he ▸ y.2⟩

local notation "Q(" j ")" => cmHarrisBettiCoefficientProjection D C ρ p U m hm O j
local notation "aFun(" j "," a ")" => cmHarrisBettiCoefficientDeck D C ρ p U m hm O j a
local notation "coeff(" j "," a ")" =>
  ((cmHarrisCoefficientDiagram D ρ p U m hm).ρ (op j) (QuotientGroup.mk a)).asHom.hom
local notation "IL" => cmHarrisIntegralBettiLocalSections D C ρ p U (O : Set _)
local notation "rel(" j "," s ")" =>
  cmHarrisIntegralBettiRelativeReduction D C ρ p U (O : Set _) m j s

/-- Sections on the fine preimage with the prescribed deck equivariance.
Equivariance is tested on coarse group representatives. -/
def cmHarrisBettiCoefficientSections (j : ℕ) : Submodule R (Fine(j) → M(j)) where
  carrier := {t | IsLocallyConstant t ∧ ∀ (a : U.obj.subgroup) (y : Fine(j)),
    t (aFun(j,a) y) = coeff(j,a) (t y)}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ => (map_zero _).symm⟩
  add_mem' {s t} hs ht := ⟨hs.1.add ht.1, fun a y => by
    simp only [Pi.add_apply, hs.2 a y, ht.2 a y]
    exact (map_add _ _ _).symm⟩
  smul_mem' r s hs := ⟨hs.1.comp (r • ·), fun a y => by
    simp only [Pi.smul_apply, hs.2 a y]
    exact (map_smul _ _ _).symm⟩

/-- A finite relative reduction is constant on the fibres of the fine quotient. -/
private theorem cmHarrisIntegralBettiRelativeReduction_factors (j : ℕ) (s : IL) :
    Function.FactorsThrough (rel(j,s)) (Q(j)) := by
  intro x y he
  have hxy : q(j) x.1 = q(j) y.1 := congrArg Subtype.val he
  obtain ⟨γ, a, ha, h₁, h₂⟩ := (LevelSpace.mk_eq_mk
    (ι := D.rationalInvolution.finiteAdelicDiagonal)
    (CompactOpenLevel.inverseOpposite (V(j)).obj).subgroup x.1 y.1).1 hxy
  have haU : a ∈ (Kf).subgroup := by
    rw [CompactOpenLevel.mem_inverseOpposite] at ha ⊢
    exact cmHarrisCoefficientLevel_le D ρ p U m hm j ha
  let k : (Kf).subgroup := ⟨a, haU⟩
  have hk := (mem_cmHarrisBettiCoefficientLevel_iff D ρ p U m hm j k).1 ha
  have hi : k⁻¹ ∈ congruenceKernel (harrisCoefficientScalarIdeal K p m)
      (harrisLatticeAction ρ p Kf) j := (harrisCongruenceKernel ρ p Kf m j).inv_mem hk
  unfold cmHarrisIntegralBettiRelativeReduction
  rw [cmHarrisIntegralBettiRelativeValue_equivariant D C ρ p U (O : Set _) s x y γ k h₁ h₂]
  exact ((mem_congruenceKernel _ _ _ _).1 hi _).symm

private def cmHarrisBettiCoefficientDescend (j : ℕ) (s : IL) : LocallyConstant Fine(j) M(j) :=
  LocallyConstantQuotient.descend _
    (isQuotientMap_cmHarrisBettiCoefficientProjection D C ρ p U m hm O j)
    ⟨rel(j,s), isLocallyConstant_cmHarrisIntegralBettiRelativeReduction D C ρ p U
      (O : Set _) m hm j s⟩ (cmHarrisIntegralBettiRelativeReduction_factors D C ρ p U m hm O j s)

private theorem cmHarrisBettiCoefficientDescend_apply (j : ℕ) (s : IL) (x : Up) :
    cmHarrisBettiCoefficientDescend D C ρ p U m hm O j s (Q(j) x) = rel(j,s) x :=
  LocallyConstantQuotient.descend_apply _ _ _ _ x

/-- Two fine equivariant sections agree if they agree on the image of the coarse preimage. -/
theorem cmHarrisBettiCoefficientSections_ext (j : ℕ)
    {s t : cmHarrisBettiCoefficientSections D C ρ p U m hm O j}
    (h : ∀ x : Up, s.1 (Q(j) x) = t.1 (Q(j) x)) : s = t := by
  apply Subtype.ext
  funext y
  obtain ⟨x, rfl⟩ :=
    (isQuotientMap_cmHarrisBettiCoefficientProjection D C ρ p U m hm O j).surjective y
  exact h x

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem cmHarrisIntegralBettiRelativeReduction_add (j : ℕ) (s t : IL) (x : Up) :
    rel(j, s + t) x = rel(j,s) x + rel(j,t) x := by
  have hv : cmHarrisIntegralBettiLocalValue D C ρ p U (O : Set _) (s + t) x =
      cmHarrisIntegralBettiLocalValue D C ρ p U (O : Set _) s x +
        cmHarrisIntegralBettiLocalValue D C ρ p U (O : Set _) t x := Subtype.ext rfl
  simp only [cmHarrisIntegralBettiRelativeReduction, cmHarrisIntegralBettiRelativeValue, hv,
    map_add, Submodule.Quotient.mk_add]

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem cmHarrisIntegralBettiRelativeReduction_smul (j : ℕ) (r : R) (s : IL) (x : Up) :
    rel(j, r • s) x = r • rel(j,s) x := by
  have hv : cmHarrisIntegralBettiLocalValue D C ρ p U (O : Set _) (r • s) x =
      r • cmHarrisIntegralBettiLocalValue D C ρ p U (O : Set _) s x := Subtype.ext rfl
  simp only [cmHarrisIntegralBettiRelativeReduction, cmHarrisIntegralBettiRelativeValue, hv,
    map_smul, Submodule.Quotient.mk_smul]

/-- The descended reduction of one lattice section, with its deck equivariance. -/
private def cmHarrisBettiLatticeReduceFun (j : ℕ) (s : IL) :
    cmHarrisBettiCoefficientSections D C ρ p U m hm O j := by
    let t := cmHarrisBettiCoefficientDescend D C ρ p U m hm O j s
    refine ⟨t, t.isLocallyConstant, ?_⟩
    intro a y
    obtain ⟨x, rfl⟩ :=
      (isQuotientMap_cmHarrisBettiCoefficientProjection D C ρ p U m hm O j).surjective y
    let k : (Kf).subgroup := (eU a)⁻¹
    have hk : (k : Gf) = MulOpposite.unop a.1 := by
      simp [k]
    let x' : Up := ⟨(x.1.1, x.1.2 * (k : Gf)), by
      have he : cmHarrisComplexProjection D C U x.1 =
          cmHarrisComplexProjection D C U (x.1.1, x.1.2 * (k : Gf)) := by
        apply (LevelSpace.mk_eq_mk (ι := D.rationalInvolution.finiteAdelicDiagonal)
          (Kf).subgroup x.1 _).2
        exact ⟨1, k, k.property, by simp, by simp⟩
      change cmHarrisComplexProjection D C U (x.1.1, x.1.2 * (k : Gf)) ∈ (O : Set (cmHarrisComplexPoints D C U))
      rw [← he]
      exact x.2⟩
    have he : aFun(j,a) (Q(j) x) = Q(j) x' := by
      apply Subtype.ext
      change deck(j,a) (q(j) x.1) = q(j) x'.1
      rw [cmHarrisComplexPointTower_inverseArrow_projection]
      change q(j) (x.1.1, x.1.2 * MulOpposite.unop a.1) =
        q(j) (x.1.1, x.1.2 * (k : Gf))
      rw [hk]
    change t (aFun(j,a) (Q(j) x)) = coeff(j,a) (t (Q(j) x))
    dsimp only [t]
    rw [he, cmHarrisBettiCoefficientDescend_apply, cmHarrisBettiCoefficientDescend_apply]
    unfold cmHarrisIntegralBettiRelativeReduction
    rw [cmHarrisIntegralBettiRelativeValue_equivariant D C ρ p U (O : Set _) s x x' 1 k
      (by change x.1.1 = _; simp) (by change x.1.2 * (k : Gf) = _; simp),
      cmHarrisCoefficientDiagram_action_mk]
    simp [k]

private theorem cmHarrisBettiLatticeReduceFun_apply (j : ℕ) (s : IL) (x : Up) :
    (cmHarrisBettiLatticeReduceFun D C ρ p U m hm O j s).1 (Q(j) x) = rel(j,s) x :=
  cmHarrisBettiCoefficientDescend_apply D C ρ p U m hm O j s x

/-- The relative finite reduction of a lattice section descends with the actual
residual coefficient action. -/
def cmHarrisBettiLatticeReduce (j : ℕ) :
    IL →ₗ[R] cmHarrisBettiCoefficientSections D C ρ p U m hm O j where
  toFun := cmHarrisBettiLatticeReduceFun D C ρ p U m hm O j
  map_add' s t := cmHarrisBettiCoefficientSections_ext D C ρ p U m hm O j fun x => by
    rw [Submodule.coe_add, Pi.add_apply, cmHarrisBettiLatticeReduceFun_apply,
      cmHarrisBettiLatticeReduceFun_apply, cmHarrisBettiLatticeReduceFun_apply,
      cmHarrisIntegralBettiRelativeReduction_add]
  map_smul' r s := cmHarrisBettiCoefficientSections_ext D C ρ p U m hm O j fun x => by
    rw [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, cmHarrisBettiLatticeReduceFun_apply,
      cmHarrisBettiLatticeReduceFun_apply, cmHarrisIntegralBettiRelativeReduction_smul]

@[simp] theorem cmHarrisBettiLatticeReduce_apply (j : ℕ) (s : IL) (x : Up) :
    (cmHarrisBettiLatticeReduce D C ρ p U m hm O j s).1 (Q(j) x) = rel(j,s) x :=
  cmHarrisBettiLatticeReduceFun_apply D C ρ p U m hm O j s x

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
