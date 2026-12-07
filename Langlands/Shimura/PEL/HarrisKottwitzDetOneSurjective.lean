import Langlands.Shimura.PEL.HarrisKottwitzDetOneLift
import Langlands.Shimura.PEL.HarrisKottwitzDetOnePacket

/-! # Restriction to the determinant-one packet is surjective on classes -/

noncomputable section

open Langlands.Archimedean Langlands.Archimedean.Kostant MeasureTheory
open NumberField _root_.Algebra
open scoped BigOperators Classical ENNReal InnerProductSpace LieAlgebra.Pi TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

set_option hygiene false in
local notation "I" => E →+* ℝ
set_option hygiene false in
local notation "d" => C.distinguished
set_option hygiene false in
local notation "σ" => D.rationalInvolution
set_option hygiene false in
local notation "G" => AlgebraInvolution.Points σ ℝ
set_option hygiene false in
local notation "G₁" => ↥(normOne σ)
set_option hygiene false in
local notation "U" => ↥(HarrisUnitaryGroup n I d)
set_option hygiene false in
local notation "S" => HarrisDetOneProduct n d
set_option hygiene false in
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

section ScalarDirection

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem harrisSignatureCircleScalar_matrix_apply (z : I → Circle) (j : I) :
    (harrisSignatureCircleScalar n d z).val.val j = (z j : ℂ) • (1 : Mat) := by
  have h := congrArg (fun u : signatureUnitary n (harrisPositiveRank n d j) => u.val.val)
    (harrisSignatureCircleScalar_component n d z j)
  change (harrisSignatureCircleScalar n d z).val.val j = algebraMap ℂ Mat (z j : ℂ) at h
  rw [h, Algebra.algebraMap_eq_smul_one]

/-- In positive dimension every circle point at one real place is a central real point of
multiplier one. -/
private theorem exists_center_harrisPlaceCircle (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (hn : 0 < n)
    (i : I) (u : Circle) :
    ∃ z : Subgroup.center G, multiplier σ z.val = 1 ∧
      ∀ j : I, pointMatrices D C z.val j = if j = i then (u : ℂ) • 1 else 1 := by
  let t : I → Circle := Pi.mulSingle i u
  let g : Subgroup.center U := harrisSignatureCenterEquiv d hn t
  let p := (harrisNormOneMatrixChart D C hr).symm g.val
  let z : Subgroup.center G := ⟨p.val, (mem_center_normOne_iff σ p).mp
    ((Subgroup.centerCongr (harrisNormOneMatrixChart D C hr).symm.toMulEquiv g).property)⟩
  refine ⟨z, MonoidHom.mem_ker.mp (D.normOne_eq_multiplierKer C hr ▸ p.property), fun j => ?_⟩
  have h := congrArg (fun q : HarrisRealGroup n I d => q.val.1.val j)
    (harrisNormOneGroupChart_inclusion D C hr p)
  change (harrisNormOneMatrixChart D C hr p).val.val j = pointMatrices D C z.val j at h
  rw [show harrisNormOneMatrixChart D C hr p = g.val from
    (harrisNormOneMatrixChart D C hr).apply_symm_apply g.val] at h
  rw [← h, harrisSignatureCenterEquiv_val, harrisSignatureCircleScalar_matrix_apply]
  by_cases hj : j = i <;> simp [t, hj, Pi.mulSingle_eq_of_ne]

/-- With a central character and a product highest-weight vector, the identity direction at a
real place acts on the dual coefficient by the sum of the dual weights at that place. -/
theorem harrisCoefficientDualMatrixLie_harrisScalarLieDirection
    (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (hn : 0 < n)
    (χ : Subgroup.center G →* ℂˣ)
    (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (f : Module.Dual ℂ (ℂ ⊗[L] W)) (wt : I → Fin n → ℤ)
    (hf : IsProductHighestWeightVector (harrisCoefficientDualMatrixLie D C ρ)
      (fun i p => (wt i p : ℂ)) f) (i : I) :
    harrisCoefficientDualMatrixLie D C ρ (harrisScalarLieDirection i) =
      ((∑ p, wt i p : ℤ) : ℂ) • 1 := by
  have h := harrisCoefficientDualMatrixLie_placeIdentity D C ρ χ hχ f wt hf i
    (exists_center_harrisPlaceCircle D C hr hn i)
  have hX : (harrisScalarLieDirection i : GLProd ℂ (fun _ : I => n)) =
      fun j => if j = i then 1 else 0 := by
    funext j
    change Pi.single (M := fun _ => Mat) i 1 j = if j = i then 1 else 0
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  exact (congrArg (harrisCoefficientDualMatrixLie D C ρ) hX).trans h

end ScalarDirection

section Surjective

variable {hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished} (hn : 0 < n)
  (μ : Measure ↥(normOne D.rationalInvolution)) [μ.IsHaarMeasure]
  (μS : Measure (HarrisDetOneProduct n C.distinguished)) [μS.IsHaarMeasure] [SFinite μS]
  (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)
  (hχ : HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ)
  (f : Module.Dual ℂ (ℂ ⊗[L] W)) (wt : (E →+* ℝ) → Fin n → ℤ)
  (hf : IsProductHighestWeightVector (harrisCoefficientDualMatrixLie D C ρ)
    (fun i p => (wt i p : ℂ)) f)

set_option hygiene false in
local notation "chart" => harrisNormOneMatrixChart D C hr
set_option hygiene false in
local notation "k" => fun i => ∑ p, wt i p
set_option hygiene false in
local notation "ξ" => (harrisCoefficientDualMatrixLie D C ρ).comp harrisTracelessLieInclusion

set_option maxHeartbeats 400000 in
include hn hχ hf in
/-- The norm-one lift of a determinant-one packet member is a norm-one packet member. -/
private theorem liftNormOne_isPacketMember
    (T : HarrisDetOneRealRepresentation.{u,h} n I d) (hT : IsHarrisDetOnePacketMember μS k ξ T)
    (π : U →* (T.Space →L[ℂ] T.Space)) (hre : harrisDetOneProductRestrict π = T.action)
    (hs : ∀ (z : I → Circle) (x : T.Space),
      π (harrisSignatureCircleScalar n d z) x = harrisScalarPowerCharacter k z • x) :
    IsNormOnePacketMember D C ρ μ χ (T.liftNormOne (hr := hr) π k hre hs hn hT.1) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro g x y
    exact harrisDetOneLift_unitary T π k hre hs hn hT.1 (chart g) x y
  · intro x y
    have hfin := SetLike.ext_iff.mp (T.liftNormOne_finitePart (hr := hr) π k hre hs hn hT.1)
    have hπ : IsContinuousRepresentation π := by
      apply (isContinuousRepresentation_harrisDetOneProductRestrict_iff π hs hn
        (continuous_harrisScalarPowerCharacter k)).mp
      rw [hre]
      exact T.continuous_action
    let μU := harrisNormOneMatrixMeasure D C hr μ
    let : μU.IsHaarMeasure := harrisNormOneMatrixMeasure_isHaar D C hr μ
    have hU : MemLp (fun g : U => ⟪(x.val : T.Space), π g (y.val : T.Space)⟫_ℂ) 2 μU := by
      apply (memLp_harrisDetOneProductRestrict_iff_haar hn π k hs hπ μU μS x.val y.val).mpr
      rw [hre]
      exact hT.2.1 ⟨x.val, (hfin x.val).mp x.property⟩ ⟨y.val, (hfin y.val).mp y.property⟩
    exact (harrisNormOneMatrixMeasure_memLp_iff D C hr μ _).mp hU
  · apply (harrisNormOneRestrictedCentralCharacter_iff_harrisScalarPower D C ρ hr hn χ hχ f wt hf
      (T.liftNormOne (hr := hr) π k hre hs hn hT.1).action).mpr
    intro t x
    change π ((chart) ((chart).symm (harrisSignatureCircleScalar n d t))) x = _
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact hs t x
  · have hc (i : I) : harrisCoefficientDualMatrixLie D C ρ (harrisScalarLieDirection i) =
        ((k i : ℤ) : ℂ) • 1 :=
      harrisCoefficientDualMatrixLie_harrisScalarLieDirection D C ρ hr hn χ hχ f wt hf i
    exact (T.liftNormOne_commonCharacter_iff (hr := hr) π k hre hs hn hT.1
      (harrisCoefficientDualMatrixLie D C ρ) hc).mpr hT.2.2.2

/-- Every determinant-one packet class is the restriction of a norm-one packet class. -/
theorem harrisNormOnePacketToDetOne_surjective :
    Function.Surjective (harrisNormOnePacketToDetOne.{u,v,w,a,h} D C ρ (hr := hr)
      hn μ μS χ hχ f wt hf) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro T
  obtain ⟨π, hre, hs⟩ :=
    (existsUnique_extendHarrisDetOneProductAction hn T.val.action k T.property.2.2.1).exists
  refine ⟨Quotient.mk _ ⟨T.val.liftNormOne (hr := hr) π k hre hs hn T.property.1,
    liftNormOne_isPacketMember D C ρ hn μ μS χ hχ f wt hf T.val T.property π hre hs⟩, ?_⟩
  apply Quotient.sound
  refine Exists.intro (ContinuousLinearEquiv.refl ℂ T.val.Space) fun g x => ?_
  change π ((chart) ((chart).symm (harrisSignatureDetOneProductInclusion n d g))) x =
    T.val.action g x
  rw [ContinuousMulEquiv.apply_symm_apply]
  exact congrArg (fun τ : S →* (T.val.Space →L[ℂ] T.val.Space) => τ g x) hre

/-- Restriction is a bijection from the norm-one packet classes to the determinant-one packet
classes. -/
theorem harrisNormOnePacketToDetOne_bijective :
    Function.Bijective (harrisNormOnePacketToDetOne.{u,v,w,a,h} D C ρ (hr := hr)
      hn μ μS χ hχ f wt hf) :=
  ⟨harrisNormOnePacketToDetOne_injective D C ρ hn μ μS χ hχ f wt hf,
    harrisNormOnePacketToDetOne_surjective D C ρ hn μ μS χ hχ f wt hf⟩

include hn hχ hf in
/-- Restriction from the norm-one packet classes to the determinant-one packet classes, as an
equivalence. -/
def harrisNormOnePacketDetOneEquiv :
    HarrisNormOnePacketClasses.{u,v,w,a,h} D C ρ hr μ χ ≃
      HarrisDetOnePacketClasses.{u,a,h} μS k ξ :=
  Equiv.ofBijective _ (harrisNormOnePacketToDetOne_bijective D C ρ (hr := hr) hn μ μS χ hχ f wt hf)

theorem harrisNormOnePacketDetOneEquiv_apply
    (q : HarrisNormOnePacketClasses.{u,v,w,a,h} D C ρ hr μ χ) :
    harrisNormOnePacketDetOneEquiv D C ρ hn μ μS χ hχ f wt hf q =
      harrisNormOnePacketToDetOne D C ρ hn μ μS χ hχ f wt hf q :=
  rfl

end Surjective

end Langlands.Shimura.KottwitzReal
