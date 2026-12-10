import Langlands.Shimura.PEL.HarrisKottwitzGoodPrimeDatum
import Langlands.Shimura.Unitary.KottwitzIntegralChartLocalImage

/-! # The right lattice stabilizer at an integral chart -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter
open Langlands.Global Langlands.PrimeLocalIntegers
open AlgebraInvolution KottwitzUnramified KottwitzUnramified.PadicCharts
open HarrisKottwitzPrimeLocalTuple
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

local instance (v : Langlands.Global.FinitePlace ℚ) : Algebra ℚ (v.adicCompletion ℚ) :=
  instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

private theorem padicCompletionEquiv_eq (p : ℕ) [Fact p.Prime] :
    (Padic.adicCompletionEquiv (𝓞 ℚ) (⟨p, Fact.out⟩ : Nat.Primes)).toAlgEquiv =
      (rationalPlaceCompletionEquiv p).symm.toAlgEquiv := by
  let e := Padic.adicCompletionEquiv (𝓞 ℚ) (⟨p, Fact.out⟩ : Nat.Primes)
  let f := (rationalPlaceCompletionEquiv p).symm
  apply AlgEquiv.ext
  intro x
  exact congrFun ((Padic.denseRange_ratCast p).equalizer e.continuous f.continuous
    (funext fun q => (e.commutes q).trans (f.commutes q).symm)) x

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
  [Algebra L F] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (p : ℕ) [Fact p.Prime]

local notation "Bp" => ℚ_[p] ⊗[ℚ] A
local notation "v" => rationalPrimePlace p
local notation "G" => LocalPoints D.toSecondKindInvolution v
local notation "Λ" => D.harrisOrderPadicLattice C p

omit [IsScalarTower E F A] in
private theorem padicMatrixChart_localPoint (chart : UnramifiedChart D.toSecondKindInvolution v n)
    (g : G) :
    padicMatrixChart chart.charts (localPointAtPadic D p g) =
      (pointUnit chart.charts g : MatrixProduct F v n) := by
  let e := (rationalPlaceCompletionEquiv p).toAlgEquiv
  let eA : A ≃ₐ[ℚ] A := AlgEquiv.refl
  change chartEquiv chart.charts (Algebra.TensorProduct.congr
      (Padic.adicCompletionEquiv (𝓞 ℚ) (⟨p, Fact.out⟩ : Nat.Primes)).toAlgEquiv eA
      (Algebra.TensorProduct.congr e eA (g.val.1 : (v).adicCompletion ℚ ⊗[ℚ] A))) =
    chartEquiv chart.charts (g.val.1 : (v).adicCompletion ℚ ⊗[ℚ] A)
  rw [padicCompletionEquiv_eq]
  exact congrArg (chartEquiv chart.charts)
    ((Algebra.TensorProduct.congr e eA).symm_apply_apply _)

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
private theorem localPointAtPadic_inv_mul (g : G) :
    localPointAtPadic D p g⁻¹ * localPointAtPadic D p g = 1 := by
  let f := D.rationalInvolution.pointsMap (rationalPlaceCompletionEquiv p).toAlgEquiv.toAlgHom
  let u := ((D.rationalInvolution.baseChange ℚ_[p]).underlyingUnit).comp f
  change (↑(u g⁻¹) : Bp) * ↑(u g) = 1
  rw [← Units.val_mul, ← _root_.map_mul, inv_mul_cancel, _root_.map_one, Units.val_one]

/-- The level of an integral chart is the right stabilizer of the completed Harris order. -/
theorem mem_chartLevel_iff_stabilizes_harrisOrderPadicLattice
    (chart : UnramifiedChart D.toSecondKindInvolution v n) (hc : chart.isIntegralIn (D.harrisOrderRatBasis C))
    (g : G) :
    g ∈ chart.level ↔ (fun x => x * localPointAtPadic D p g) '' (Λ : Set Bp) = Λ := by
  have h := D.mem_harrisOrderPadicLattice_iff_chart C p chart hc
  have hmem (z : G) : localPointAtPadic D p z ∈ Λ ↔
      (pointUnit chart.charts z : MatrixProduct F v n) ∈ integralMatrices F v n := by
    rw [h, padicMatrixChart_localPoint D p chart z, mem_integralMatrixOrder, mem_integralMatrices]
  rw [chart.mem_level, ← _root_.map_inv, ← hmem, ← hmem]
  have hone : (1 : Bp) ∈ Λ := (h 1).2 (by rw [_root_.map_one]; exact one_mem _)
  have hmul {x y : Bp} (hx : x ∈ Λ) (hy : y ∈ Λ) : x * y ∈ Λ :=
    D.harrisOrderPadicLattice_mul_mem C p chart hc hx hy
  constructor
  · rintro ⟨hg, hginv⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hmul hx hg
    · intro x hx
      refine ⟨x * localPointAtPadic D p g⁻¹, hmul hx hginv, ?_⟩
      change x * localPointAtPadic D p g⁻¹ * localPointAtPadic D p g = x
      rw [mul_assoc, localPointAtPadic_inv_mul D p g, mul_one]
  · intro hstab
    have hg : localPointAtPadic D p g ∈ (Λ : Set Bp) := by
      rw [← hstab]
      exact ⟨1, hone, one_mul _⟩
    have hone' : (1 : Bp) ∈ (fun x => x * localPointAtPadic D p g) '' (Λ : Set Bp) :=
      hstab.symm ▸ hone
    obtain ⟨y, hy, hy'⟩ := hone'
    change y * localPointAtPadic D p g = 1 at hy'
    have he : y = localPointAtPadic D p g⁻¹ := by
      have hInv := localPointAtPadic_inv_mul D p g⁻¹
      rw [inv_inv] at hInv
      calc
        y = (y * localPointAtPadic D p g) * localPointAtPadic D p g⁻¹ := by
          rw [mul_assoc, hInv, mul_one]
        _ = localPointAtPadic D p g⁻¹ := by rw [hy', one_mul]
    exact ⟨hg, he ▸ hy⟩

variable [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [Algebra ℚ (Adeles E)]

/-- Outside a finite set, any chart factor of a fixed compact open level is the
hyperspecial level of the localized Harris datum. -/
theorem exists_harrisOrderPrimeLocalDatum_at_splitLevels [Module.Finite ℚ A]
    (J : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints) :
    ∃ S : Finset ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∉ S →
      ∀ (chart : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace ℓ) n)
        (Kaway : Subgroup (D.rationalInvolution.PrimeToPoints ℓ)),
        J.subgroup.map (D.rationalInvolution.finiteAdelicPointsSplit ℓ
            (Fact.out : ℓ.Prime).ne_zero).toMulEquiv.toMonoidHom =
          (chart.level.comap (D.rationalInvolution.dividingLocalMap ℓ
            ⟨rationalPrimePlace ℓ, natCast_mem_rationalPrimePlace ℓ⟩).toMonoidHom).prod Kaway →
        ∃ (Dat : HarrisKottwitzPrimeLocalDatum D C ℓ)
          (Kp : PrimeLocalHyperspecialLevel D C ℓ Dat),
          chart.level = Kp.level.subgroup ∧
          Dat.order.toSubmodule =
            Submodule.span (PrimeLocalIntegers ℓ) (D.harrisHodgePELIntegralOrder C : Set A) := by
  classical
  obtain ⟨T, f, hf⟩ := D.exists_integer_integralBasisReflexDeterminant C
  obtain ⟨S, hS⟩ := exists_integralChart_localImage_of_cofinite (D.harrisOrderRatBasis C) D
    (D.eventually_integralHarrisOrderChart C) J
  let bad := (eventually_cofinite.mp (D.eventually_harrisOrder_dualCoordinates C)).toFinset
  let e : Langlands.Global.FinitePlace ℚ ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv
  refine ⟨S ∪ (bad.image (fun w => (e w).1) ∪ primesBelow F T), ?_⟩
  intro ℓ hℓ hnot chart Kaway hsplit
  simp only [Finset.mem_union, not_or] at hnot
  have hw : rationalPrimePlace ℓ ∉ bad := by
    intro hw
    apply hnot.2.1
    exact Finset.mem_image.mpr ⟨rationalPrimePlace ℓ, hw,
      congrArg Subtype.val (e.apply_symm_apply ⟨ℓ, hℓ.out⟩)⟩
  have hdual := not_not.mp (fun hbad => hw ((Set.Finite.mem_toFinset _).2 hbad))
  obtain ⟨hunr, c, hc, himage⟩ := hS ℓ hnot.1
  have hlevel : c.level = chart.level := SetLike.coe_injective
    (himage.trans (coe_eq_image_localSplit_fst ℓ D.rationalInvolution hsplit).symm)
  let level := splitLevel ℓ D.rationalInvolution J chart.level Kaway hsplit
  let Dat := D.harrisOrderPrimeLocalDatum C ℓ c hc f hf hnot.2.2 hunr hdual
  let Kp : PrimeLocalHyperspecialLevel D C ℓ Dat :=
    ⟨level, ⟨hunr, c, hlevel⟩, fun g => by
      change g ∈ chart.level ↔ _
      rw [← hlevel]
      exact D.mem_chartLevel_iff_stabilizes_harrisOrderPadicLattice C ℓ c hc g⟩
  exact ⟨Dat, Kp, rfl, D.harrisOrderPrimeLocal_toSubmodule C ℓ⟩

end Langlands.Shimura.CentralSimpleUnitaryData
