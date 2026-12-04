import Langlands.Shimura.PEL.HarrisTaylorCMCompactComponents
import Langlands.Shimura.PEL.HarrisTaylorCMBettiTransport
import Langlands.Shimura.Unitary.HarrisUnitaryCentralSplitting

/-! # Transporters on the actual compact component quotients -/

noncomputable section

open CategoryTheory NumberField _root_.Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "Gℝ" => HarrisRealGroup n I d
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "GQ" => D.rationalInvolution.similitudes
local notation "X₁" => HarrisUnitaryDomain n I d
local notation "X" => Gℝ ⧸ harrisKInfinity n I d
local notation "j" => (harrisArchimedeanInvolution n I d).unitaryInclusion
local notation "Δ" => D.rationalInvolution.finiteAdelicDiagonal

variable {V U : SmallCMLevel D} (b : V ⟶ U)
  {t t' : (HarrisRealGroup n (E →+* ℝ) (C.distinguished))} {g g' : (D.rationalInvolution.FiniteAdelicPoints)}

local notation "Kf(" U ")" => (inverseOpposite U.obj).subgroup
local notation "a" => ((cmHarrisInverseOppositeLevel D).map b).element

/-- Data expressing a transporter in the chosen source and target component frames. -/
structure CMHarrisComponentTransportData (t t' : Gℝ) (g g' : Gf) where
  rational : GQ
  finiteLevel : Kf(U)
  unitary : G¹
  scalar : ℝˣ
  scalar_pos : 0 < (scalar : ℝ)
  finite_eq : g * a = Δ rational * g' * finiteLevel.val
  real_eq : t = C.rationalMap rational * t' * j unitary * harrisSplitCentralScalar n I d scalar

variable (c : CMHarrisComponentTransportData D C b t t' g g')

/-- Rational stabilizers are sent to rational stabilizers by conjugation by the
inverse of the rational change of representative. -/
def cmHarrisRationalComponentTransport :
    cmHarrisRationalComponentGroup D V g →* cmHarrisRationalComponentGroup D U g' where
  toFun δ := ⟨c.rational⁻¹ * δ.1 * c.rational, by
    apply (mem_cmHarrisRationalComponentGroup D U g' _).mpr
    have hδ := (mem_cmHarrisRationalComponentGroup D V g δ.1).mp δ.2
    refine ⟨?_, by simp [hδ.2]⟩
    have hconj := ((cmHarrisInverseOppositeLevel D).map b).respects _ hδ.1
    have h : (g * a)⁻¹ * Δ δ.1 * (g * a) ∈ Kf(U) := by
      have hc := hconj
      simp only [mul_inv_rev, mul_assoc] at hc ⊢
      exact hc
    rw [c.finite_eq] at h
    have h' := (Kf(U)).mul_mem ((Kf(U)).mul_mem c.finiteLevel.2 h)
      ((Kf(U)).inv_mem c.finiteLevel.2)
    convert h' using 1
    simp only [_root_.map_mul, map_inv]
    group⟩
  map_one' := Subtype.ext (by simp)
  map_mul' δ δ' := Subtype.ext (by
    change c.rational⁻¹ * (δ.1 * δ'.1) * c.rational =
      (c.rational⁻¹ * δ.1 * c.rational) * (c.rational⁻¹ * δ'.1 * c.rational)
    group)

/-- Transport on the Betti coefficient vectors is given by the same rational element
that changes the representatives. -/
theorem cmHarrisRationalAction_componentTransport
    {K : Type} [Field K] [NumberField K] {W : Type} [AddCommGroup W] [Module K W]
    (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
    (δ : cmHarrisRationalComponentGroup D V g) (x : W) :
    cmHarrisRationalAction D ρ δ.1 (cmHarrisRationalAction D ρ c.rational x) =
      cmHarrisRationalAction D ρ c.rational
        (cmHarrisRationalAction D ρ (cmHarrisRationalComponentTransport D C b c δ).1 x) := by
  simp only [← LinearEquiv.mul_apply, ← _root_.map_mul]
  congr 2
  change δ.1 * c.rational = c.rational * (c.rational⁻¹ * δ.1 * c.rational)
  group

private theorem componentMap_transport (δ : cmHarrisRationalComponentGroup D V g) :
    cmHarrisRealComponentMap D C U t' g' (cmHarrisRationalComponentTransport D C b c δ) =
      c.unitary * cmHarrisRealComponentMap D C V t g δ * c.unitary⁻¹ := by
  apply (harrisArchimedeanInvolution n I d).unitaryInclusion_injective
  simp only [cmHarrisRealComponentMap_inclusion, _root_.map_mul, map_inv]
  change t'⁻¹ * C.rationalMap (c.rational⁻¹ * δ.1 * c.rational) * t' =
    j c.unitary * (t⁻¹ * C.rationalMap δ.1 * t) * (j c.unitary)⁻¹
  let z := harrisSplitCentralScalar n I d c.scalar
  let t₀ := C.rationalMap c.rational * t' * j c.unitary
  have ht : t = t₀ * z := c.real_eq
  have h (x : Gℝ) : t⁻¹ * x * t = t₀⁻¹ * x * t₀ := by
    rw [ht, mul_inv_rev]
    calc
      z⁻¹ * t₀⁻¹ * x * (t₀ * z) = z⁻¹ * ((t₀⁻¹ * x * t₀) * z) := by group
      _ = z⁻¹ * (z * (t₀⁻¹ * x * t₀)) := by
        rw [← (harrisSplitCentralScalar_commute n I d c.scalar (t₀⁻¹ * x * t₀)).eq]
      _ = t₀⁻¹ * x * t₀ := inv_mul_cancel_left _ _
  rw [h]
  simp only [t₀, _root_.map_mul, map_inv]
  group

/-- Left translation by the unitary change of representative respects the component lattices. -/
def cmHarrisComponentTransport :
    CMHarrisComponentQuotient D C V t g → CMHarrisComponentQuotient D C U t' g' :=
  Quotient.map (fun y : X₁ => c.unitary • y) (by
    intro x y hxy
    obtain ⟨δ, hδ⟩ := MulAction.orbitRel_apply.mp hxy
    obtain ⟨γ, hγ⟩ := δ.property
    let δ' : cmHarrisComponentLattice D C U t' g' :=
      ⟨_, ⟨cmHarrisRationalComponentTransport D C b c γ, rfl⟩⟩
    apply MulAction.orbitRel_apply.mpr
    refine ⟨δ', ?_⟩
    change (cmHarrisRealComponentMap D C U t' g'
      (cmHarrisRationalComponentTransport D C b c γ)) • (c.unitary • y) = c.unitary • x
    rw [componentMap_transport D C b c, hγ, ← mul_smul, inv_mul_cancel_right, mul_smul]
    exact congrArg (c.unitary • ·) hδ)

private theorem scalar_smul_domain (r : ℝˣ) (x : X) :
    harrisSplitCentralScalar n I d r • x = x := by
  refine Quotient.inductionOn' x fun h => ?_
  change (QuotientGroup.mk (harrisSplitCentralScalar n I d r * h) : X) = QuotientGroup.mk h
  rw [(harrisSplitCentralScalar_commute n I d r h).eq]
  exact QuotientGroup.mk_mul_of_mem _ (harrisSplitCentralScalar_mem n I d r)

/-- The chart-wise translated point represents precisely the actual transporter image. -/
theorem cmHarrisComponentProjection_transport (x : CMHarrisComponentQuotient D C V t g) :
    cmHarrisComponentProjection D C U t' g' (cmHarrisComponentTransport D C b c x) =
      (cmHarrisComplexPointTower D C).map b (cmHarrisComponentProjection D C V t g x) := by
  refine Quotient.inductionOn' x fun y => ?_
  change cmHarrisComponentProjection D C U t' g' (Quotient.mk'' (c.unitary • y)) =
    (cmHarrisComplexPointTower D C).map b
      (cmHarrisComponentProjection D C V t g (Quotient.mk'' y))
  simp only [cmHarrisComponentProjection_mk, cmHarrisComponentPoint,
    ← cmHarrisComplexProjection_transportLift, cmHarrisComplexTransportLift]
  apply (LevelSpace.mk_eq_mk (ι := Δ) Kf(U) _ _).mpr
  refine ⟨c.rational, c.finiteLevel.1, c.finiteLevel.2, ?_, c.finite_eq⟩
  change t • (harrisUnitaryDomainInclusion y : X) =
    C.rationalMap c.rational • (t' • (harrisUnitaryDomainInclusion (c.unitary • y) : X))
  conv_lhs => rw [c.real_eq]
  rw [mul_smul, scalar_smul_domain, mul_smul, mul_smul,
    harrisUnitaryDomainInclusion_smul]

/-- A compact component atlas at the target supplies transporter data for every source
representative, by using the image of its base point and the compact stabilizer projection. -/
theorem exists_cmHarrisComponentTransportData (S : CMHarrisCompactComponents D C U)
    (t : Gℝ) (g : Gf) :
    ∃ i : S.index, Nonempty (CMHarrisComponentTransportData D C b t (S.archimedean i)
      g (S.finiteAdelic i)) := by
  let p := cmHarrisComplexProjection D C U
    (t • (harrisUnitaryDomainInclusion (QuotientGroup.mk (1 : G¹) : X₁) : X), g * a)
  obtain ⟨⟨i, q⟩, hq⟩ := S.chart.surjective p
  rw [S.chart_apply] at hq
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  obtain ⟨u, rfl⟩ := Quotient.exists_rep y
  rw [cmHarrisComponentProjection_mk] at hq
  obtain ⟨γ, k, hk, hInf, hf⟩ := (LevelSpace.mk_eq_mk (ι := Δ) Kf(U) _ _).mp hq
  let t₀ := C.rationalMap γ * S.archimedean i * j u
  have hcoset : (QuotientGroup.mk t : X) = QuotientGroup.mk t₀ := by
    change (QuotientGroup.mk (t * j (1 : G¹)) : X) =
      QuotientGroup.mk (C.rationalMap γ * (S.archimedean i * j u)) at hInf
    simp only [_root_.map_one, mul_one] at hInf
    rw [hInf]
    simp only [t₀, mul_assoc]
  let kInf : harrisKInfinity n I d := ⟨t₀⁻¹ * t, QuotientGroup.eq.mp hcoset.symm⟩
  let s := harrisAbsMultiplierRoot n I d kInf.val
  let z := harrisSplitCentralScalar n I d s
  have hn : 0 < n := Nat.zero_lt_of_lt C.rank_gt_one
  let k₁ := harrisKInfinityUnitaryProjection n I d hn kInf
  have hk₁ : j k₁.1 = z⁻¹ * kInf.1 :=
    harrisKInfinityUnitaryProjection_inclusion n I d _ kInf
  have hkInf : j k₁.1 * z = kInf.1 := by
    rw [hk₁, mul_assoc, ← (harrisSplitCentralScalar_commute n I d s kInf.1).eq,
      inv_mul_cancel_left]
  refine ⟨i, ⟨⟨γ, ⟨k, hk⟩, u * k₁.1, s, ?_, hf, ?_⟩⟩⟩
  · exact Real.sqrt_pos.2 (abs_pos.2 (Units.ne_zero _))
  · calc
      t = t₀ * kInf.1 := (mul_inv_cancel_left t₀ t).symm
      _ = C.rationalMap γ * S.archimedean i * j (u * k₁.1) * z := by
        dsimp only [t₀]
        rw [← hkInf, _root_.map_mul]
        group

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
