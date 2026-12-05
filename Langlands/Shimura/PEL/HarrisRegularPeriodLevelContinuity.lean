import Langlands.Shimura.PEL.HarrisRegularPeriodQuotient
import Langlands.Shimura.PEL.HarrisDomainMatrixTopology

/-! # Continuity of level coordinates of regular periods with a fixed finite frame -/

noncomputable section

open NumberField _root_.Algebra
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisRegularPeriod

open Global HarrisSignatureCharts

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [IsScalarTower ℚ E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "B" => (ℝ ⊗[ℚ] A)
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "I" => HarrisRegularFormClasses D
local notation "X" => HarrisRegularPeriod D C

omit [IsScalarTower ℚ E F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- A family of points of the positive Harris domain is continuous when the
complex structures at `i` of its points vary continuously in some real linear
coordinates of the real algebra: the domain is a closed subspace of its
matrix complex structures. -/
theorem continuous_positiveDomain_of_kottwitzI {T : Type*} [TopologicalSpace T]
    (p : T → C.PositiveDomain) {m : ℕ} (G : B ≃ₗ[ℝ] (Fin m → ℝ))
    (hp : Continuous fun t => G (D.domainKottwitzI C (p t).val)) : Continuous p := by
  classical
  have hemb := isClosedEmbedding_harrisDomainMatrix (n := n) (d := C.distinguished)
  apply continuous_induced_rng.mpr
  apply hemb.isInducing.continuous_iff.mpr
  let e := D.realMatrixEquiv C
  let L : (Fin m → ℝ) →ₗ[ℝ] ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) :=
    -(e.toLinearMap ∘ₗ G.symm.toLinearMap)
  have hL (t : T) : harrisDomainMatrix
      (show (harrisDomainHom n (E →+* ℝ) C.distinguished).Domain from (p t).val) =
        L (G (D.domainKottwitzI C (p t).val)) := by
    change _ = -(e (G.symm (G (D.domainKottwitzI C (p t).val))))
    rw [LinearEquiv.symm_apply_apply]
    change _ = -(e (e.symm (-harrisDomainMatrix _)))
    rw [AlgEquiv.apply_symm_apply, neg_neg]
  exact (L.continuous_of_finiteDimensional.comp hp).congr fun t => (hL t).symm

variable (harith : HarrisFormArithmeticStatement D)
  (hreal : HarrisRealHodgeComparisonStatement D C)

include harith hreal in
/-- **Continuity of level coordinates.** Let a family of regular periods share
the finite frame of a fixed period, with twist forms which are positive
rational multiples of its twist form, and with complex structures at `i`
varying continuously in some real linear coordinates. Then the level
coordinates of their classes vary continuously, the form index carrying the
discrete topology. -/
theorem continuous_periodLevelEquiv_of_twist {T : Type*} [TopologicalSpace T]
    (K : CompactOpenLevel Gf) (x : X) (y : T → X) (r : T → ℚ) (hr : ∀ t, 0 < r t)
    (hframe : ∀ t, (y t).frame = x.frame)
    (htwist : ∀ t (a a' : A), regularFormTwist (D.harrisHodgePELForm C) (y t).form.unit a a' =
      r t * regularFormTwist (D.harrisHodgePELForm C) x.form.unit a a')
    {m : ℕ} (G : B ≃ₗ[ℝ] (Fin m → ℝ))
    (hcont : Continuous fun t => G ((y t).hodge.hom Complex.I)) :
    letI : TopologicalSpace I := ⊥
    Continuous fun t => periodLevelEquiv D C harith hreal K (classOf D C K.subgroup (y t)) := by
  let _ : TopologicalSpace I := ⊥
  let i := LocallyStandardRegularForm.classOf D.rationalInvolution x.form
  have hi : LocallyStandardRegularForm.classOf D.rationalInvolution x.form =
      LocallyStandardRegularForm.classOf D.rationalInvolution
        (HarrisPeriodReference.chosen D harith i).form :=
    (HarrisPeriodReference.classOf_chosen D harith i).symm
  obtain ⟨g, c, hc, he⟩ :=
    (LocallyStandardRegularForm.classOf_eq_iff D.rationalInvolution _ _).mp hi
  obtain ⟨Q, hQ⟩ := exists_periodLevelEquiv_classOf_of_twist D C harith hreal K x i g c hc
    (Units.ext he)
  choose p hp heq using fun t => hQ (y t) (r t) (hr t) (hframe t) (htwist t)
  have hpc : Continuous p := by
    apply continuous_positiveDomain_of_kottwitzI D C p G
    let L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      G.toLinearMap ∘ₗ LinearMap.mulLeft ℝ (regularUnitDiagonal ℝ g : B) ∘ₗ
        LinearMap.mulRight ℝ (↑(regularUnitDiagonal ℝ g)⁻¹ : B) ∘ₗ G.symm.toLinearMap
    have hL (t : T) : G (D.domainKottwitzI C (p t).val) =
        L (G ((y t).hodge.hom Complex.I)) := by
      rw [hp t]
      change _ = G ((regularUnitDiagonal ℝ g : B) *
        (G.symm (G ((y t).hodge.hom Complex.I)) * (↑(regularUnitDiagonal ℝ g)⁻¹ : B)))
      rw [LinearEquiv.symm_apply_apply, mul_assoc]
    exact (L.continuous_of_finiteDimensional.comp hcont).congr fun t => (hL t).symm
  have hfun : (fun t => periodLevelEquiv D C harith hreal K (classOf D C K.subgroup (y t))) =
      fun t => (i, C.positiveLevelHomeomorph D K.subgroup harith
        (LevelSpace.mk K.subgroup (p t, Q))) :=
    funext heq
  rw [hfun]
  exact continuous_const.prodMk ((C.positiveLevelHomeomorph D K.subgroup harith).continuous.comp
    ((LevelSpace.continuous_mk K.subgroup).comp (hpc.prodMk continuous_const)))

end Langlands.Shimura.PEL.HarrisRegularPeriod
