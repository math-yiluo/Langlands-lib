import Langlands.Global.AdelicNormOneMonicPairing
import Langlands.Global.AdelicMonicWavePacketSupport
import Langlands.Global.AdelicSplitCentreEnvelopingPairing

/-! # Norm-one wave-packet support by enveloping adjunction -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Set TopologicalSpace
open scoped CategoryTheory.MonObj ContDiff Distributions Manifold Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Geometry.Manifold Langlands.Algebra

section Test

variable {X : Type}

private theorem support_conjugate (a : X → ℂ) :
    Function.support (fun x => starRingEnd ℂ (a x)) = Function.support a := by
  ext x
  simp only [Function.mem_support]
  exact not_congr ((map_eq_zero_iff _ Complex.conjCLE.injective))

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

private def conjugateSpectralTest : 𝓓((⊤ : Opens X), ℂ) →ₛₗ[starRingEnd ℂ] 𝓓((⊤ : Opens X), ℂ) where
  toFun a :=
    ⟨fun x => starRingEnd ℂ (a x),
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp a.contDiff,
      by simpa only [HasCompactSupport, tsupport, support_conjugate] using a.hasCompactSupport,
      subset_univ _⟩
  map_add' a b := TestFunction.ext (fun x => map_add (starRingEnd ℂ) (a x) (b x))
  map_smul' c a := TestFunction.ext (fun x => map_mul (starRingEnd ℂ) c (a x))

private theorem tsupport_conjugateSpectralTest (a : 𝓓((⊤ : Opens X), ℂ)) :
    tsupport (conjugateSpectralTest a) = tsupport a := by
  change closure (Function.support (fun x => starRingEnd ℂ (a x))) = closure (Function.support a)
  rw [support_conjugate]

private theorem conjugateSpectralTest_involution (a : 𝓓((⊤ : Opens X), ℂ)) :
    conjugateSpectralTest (conjugateSpectralTest a) = a := by
  apply TestFunction.ext
  intro x
  exact star_star (a x)

end Test

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "S" => FinitePlotSmoothRationalFunctions F G
local notation "Ev" => finitePlotSmoothEvaluation F G
local notation "centre" => RestrictionSplitCentre.canonicalSubgroup F G
local notation "Q" => NormOneRationalQuotient F G
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "slice" => normOnePairingSlice (1 : A)

local instance : AddCommGroup S := Module.addCommMonoidToAddCommGroup ℂ

/-- In the norm-one pairing, a monic central differential relation for the smooth packet
transforms into a monic recurrence on a finite-dimensional central orbit of the test. -/
def NormOneMonicPacketPairingStatement : Prop :=
  IsConnectedReductive G →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth), IsClosedSubgroup rho →
  ∀ {n : ℕ} (c : ℂ) (ell : (Fin n → ℝ) →L[ℝ] ℂ), (∃ h : Fin n → ℝ, ell h ≠ 0) →
    let X := Fin n → ℝ
    let B := 𝓓((⊤ : Opens X), ℂ)
    let κ (x : X) := c + ell x
    let hκ : ContDiff ℝ ∞ κ := contDiff_const.add ell.contDiff
    let act := adelicEnvelopingAction F G hsmooth hcalc
    ∀ (r : ℕ) (z : Fin r → AdelicEnvelopingCenter F G hsmooth) (packet : B →ₗ[ℂ] S) (g : S),
      IsLeftInvariantUnder F G centre (Ev g) →
      IsAdelicCenterFinite F G hsmooth hcalc g →
      (∀ a, IsLeftInvariantUnder F G centre (Ev (packet a))) →
      (∀ a u v, Integrable (fun q => slice (act u (packet a)) q * star (slice (act v g) q)) dG) →
      (∀ a, packet (Langlands.Analysis.multiplyTest (κ ^ r) (hκ.pow r) a) +
        ∑ j : Fin r, act (z j).val (packet (Langlands.Analysis.multiplyTest
          (κ ^ j.val) (hκ.pow j.val) a)) = 0) →
      ∃ V₀ : Set X, IsOpen V₀ ∧ Dense V₀ ∧
        ∀ a : B, tsupport a ⊆ V₀ →
          Integrable (fun q => slice (packet a) q * star (slice g q)) dG ∧
          ∫ q, slice (packet a) q * star (slice g q) ∂dG = 0

set_option maxHeartbeats 4500000 in
theorem normOneMonicPacketPairing : NormOneMonicPacketPairingStatement (F := F) (G := G) := by
  classical
  intro hG N d rho hsmooth hcalc hrho n c ell hnon X B κ hκ act r z packet g hg hfin hp hInt hMonic
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let I := 𝓘(ℝ, smoothModel F d)
  let M := InfiniteAdelicGroupPoints F G
  let : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
  let LG := GroupLieAlgebra I M
  let U := AdelicEnvelopingAlgebra F G hsmooth
  let actZ := adelicCenterAction F G hsmooth hcalc
  let orbit := adelicCenterOrbitMap F G hsmooth hcalc g
  let V := LinearMap.range orbit
  let : FiniteDimensional ℂ V := by
    change Module.Finite ℂ (LinearMap.range (adelicCenterOrbitMap F G hsmooth hcalc g))
    rw [← adelicCenterOrbitSpan_eq_range]
    exact hfin
  let v₀ : V := ⟨g, ⟨1, by change actZ 1 g = g; rw [map_one, Module.End.one_apply]⟩⟩
  let adj := envelopingCenterFormalAdjoint (L := LG)
  let D (j : Fin r) : Module.End ℂ V :=
    (actZ (adj (z j))).restrict (p := V) (q := V) (by
      rintro _ ⟨v, rfl⟩
      exact ⟨adj (z j) * v, by
        change actZ (adj (z j) * v) g = actZ (adj (z j)) (actZ v g)
        rw [map_mul, Module.End.mul_apply]⟩)
  let J (f : S) (v : V) (q : Q) := slice f q * star (slice v.val q)
  let P (f : S) (v : V) := ∫ q, J f v q ∂dG
  have hI (a : B) (u w : U) (v : V) :
      Integrable (fun q => slice (act u (packet a)) q * star (slice (act w v.val) q)) dG := by
    obtain ⟨t, ht⟩ := v.property
    rw [← ht]
    change Integrable (fun q => slice (act u (packet a)) q * star (slice (act w (act t.val g)) q)) dG
    rw [← Module.End.mul_apply, ← map_mul]
    exact hInt a u (w * t.val)
  have hIV (a : B) (v : V) : Integrable (J (packet a) v) dG := by
    simpa only [J, map_one, Module.End.one_apply] using hI a 1 1 v
  have hright (f : S) (hf : IsLeftInvariantUnder F G centre (Ev f))
      (t : A) (ht : t ∈ centre) (x : A) : Ev f (x * t) = Ev f x := by
    rw [Subgroup.mem_center_iff.mp (RestrictionSplitCentre.canonicalSubgroup_le_center F G ht) x]
    exact hf t ht x
  have hVright (v : V) (t : A) (ht : t ∈ centre) (x : A) : Ev v.val (x * t) = Ev v.val x := by
    obtain ⟨w, hw⟩ := v.property
    rw [← hw]
    change Ev (act w.val g) (x * t) = Ev (act w.val g) x
    rw [Subgroup.mem_center_iff.mp (RestrictionSplitCentre.canonicalSubgroup_le_center F G ht) x]
    simpa only [one_mul] using adelicEnvelopingAction_leftCovariance hsmooth hcalc g w.val t 1
      (fun y => by rw [hg t ht y, one_mul]) x
  have hAdj (a : B) (v : V) (j : Fin r) : P (act (z j).val (packet a)) v = P (packet a) (D j v) := by
    exact splitCentreEnvelopingPairing hG rho hsmooth hcalc hrho
      (1 : Subgroup.center A) (packet a) v.val (hright _ (hp a)) (hVright v) (fun u w => hI a u w v) (z j).val
  let conjTest : B →ₛₗ[starRingEnd ℂ] B := conjugateSpectralTest
  let L : B →ₗ[ℂ] Module.Dual ℂ V :=
    { toFun := fun a =>
        { toFun := fun v => starRingEnd ℂ (P (packet (conjTest a)) v)
          map_add' v w := by
            have heq : J (packet (conjTest a)) (v + w) =
                fun q => J (packet (conjTest a)) v q + J (packet (conjTest a)) w q := by
              funext q
              simp only [J, Submodule.coe_add, map_add, Pi.add_apply, star_add, mul_add]
            simp only [P, heq, integral_add (hIV _ v) (hIV _ w), map_add]
          map_smul' t v := by
            have heq : J (packet (conjTest a)) (t • v) = fun q => star t * J (packet (conjTest a)) v q := by
              funext q
              simp only [J, Submodule.coe_smul, map_smul, Pi.smul_apply, smul_eq_mul, star_mul]
              ring
            simp only [P, heq, integral_const_mul, map_mul, starRingEnd_apply,
              star_star, RingHom.id_apply, smul_eq_mul] }
      map_add' a b := by
        ext v
        change starRingEnd ℂ (P (packet (conjTest (a + b))) v) =
          starRingEnd ℂ (P (packet (conjTest a)) v) + starRingEnd ℂ (P (packet (conjTest b)) v)
        rw [map_add, map_add]
        have heq : J (packet (conjTest a) + packet (conjTest b)) v =
            fun q => J (packet (conjTest a)) v q + J (packet (conjTest b)) v q := by
          funext q
          simp only [J, map_add, Pi.add_apply, add_mul]
        simp only [P, heq, integral_add (hIV _ v) (hIV _ v), map_add]
      map_smul' t a := by
        ext v
        change starRingEnd ℂ (P (packet (conjTest (t • a))) v) =
          t * starRingEnd ℂ (P (packet (conjTest a)) v)
        rw [map_smulₛₗ, map_smul]
        have heq : J (starRingEnd ℂ t • packet (conjTest a)) v =
            fun q => starRingEnd ℂ t * J (packet (conjTest a)) v q := by
          funext q
          simp only [J, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
        change starRingEnd ℂ (∫ q, J (starRingEnd ℂ t • packet (conjTest a)) v q ∂dG) = _
        rw [show (fun q => J (starRingEnd ℂ t • packet (conjTest a)) v q) =
          (fun q => starRingEnd ℂ t * J (packet (conjTest a)) v q) from heq,
          integral_const_mul, map_mul]
        simp only [P, starRingEnd_apply, star_star] }
  let ellBar := (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ell
  let κBar (x : X) := starRingEnd ℂ c + ellBar x
  have hκBar : ContDiff ℝ ∞ κBar := contDiff_const.add ellBar.contDiff
  have hNonBar : ∃ h : X, ellBar h ≠ 0 := by
    obtain ⟨h, hh⟩ := hnon
    exact ⟨h, fun hz => hh (Complex.conjCLE.injective (hz.trans (map_zero Complex.conjCLE).symm))⟩
  let mulTest (j : ℕ) : B → B := Langlands.Analysis.multiplyTest (κ ^ j) (hκ.pow j)
  let mulTestBar (j : ℕ) : B → B := Langlands.Analysis.multiplyTest (κBar ^ j) (hκBar.pow j)
  have hConjMul (j : ℕ) (a : B) : conjTest (mulTestBar j a) = mulTest j (conjTest a) := by
    apply TestFunction.ext
    intro x
    change starRingEnd ℂ ((starRingEnd ℂ c + starRingEnd ℂ (ell x)) ^ j * a x) =
      (c + ell x) ^ j * starRingEnd ℂ (a x)
    rw [← map_add]
    simp only [map_mul, map_pow, starRingEnd_apply, star_star]
  have hRel (a : B) (v : V) :
      L (mulTestBar r a) v + ∑ j : Fin r, L (mulTestBar j.val a) (D j v) = 0 := by
    let b := conjTest a
    let f₀ := packet (mulTest r b)
    let f₁ (j : Fin r) := act (z j).val (packet (mulTest j.val b))
    have hpt (q : Q) : J f₀ v q + ∑ j : Fin r, J (f₁ j) v q = 0 := by
      have h := congrArg (fun f : S => J f v q) (hMonic b)
      simpa only [J, map_add, map_sum, map_zero, Pi.add_apply, Pi.zero_apply, Finset.sum_apply,
        add_mul, Finset.sum_mul, zero_mul] using h
    have hI₁ (j : Fin r) : Integrable (J (f₁ j) v) dG := by
      simpa only [J, f₁, map_one, Module.End.one_apply] using hI (mulTest j.val b) (z j).val 1 v
    have hZ : P f₀ v + ∑ j : Fin r, P (f₁ j) v = 0 := by
      change (∫ q, J f₀ v q ∂dG) + ∑ j : Fin r, ∫ q, J (f₁ j) v q ∂dG = 0
      rw [← integral_finsetSum _ (fun j _ => hI₁ j),
        ← integral_add (hIV _ _) (integrable_finsetSum _ (fun j _ => hI₁ j))]
      calc
        _ = ∫ _ : Q, (0 : ℂ) ∂dG := integral_congr_ae (ae_of_all _ fun q => by
          simpa only [Pi.add_apply, Finset.sum_apply] using hpt q)
        _ = 0 := integral_zero _ _
    have hZ' := congrArg (starRingEnd ℂ) hZ
    simp only [map_add, map_sum, map_zero, f₁, hAdj] at hZ'
    simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, hConjMul, b, f₀] using hZ'
  obtain ⟨S₀, _, hopen, hdense, hzero⟩ :=
    monicWavePacketSupport (X := X) (starRingEnd ℂ c) ellBar hNonBar r D L hRel
  refine ⟨κBar ⁻¹' S₀ᶜ, hopen, hdense, fun a ha => ⟨hIV a v₀, ?_⟩⟩
  have ha' : tsupport (conjTest a) ⊆ κBar ⁻¹' S₀ᶜ := by
    rw [show tsupport (conjTest a) = tsupport a from tsupport_conjugateSpectralTest a]
    exact ha
  have h := LinearMap.congr_fun (hzero (conjTest a) ha') v₀
  change starRingEnd ℂ (P (packet (conjTest (conjTest a))) v₀) = 0 at h
  rw [show conjTest (conjTest a) = a from conjugateSpectralTest_involution a] at h
  exact Complex.conjCLE.injective (h.trans (map_zero Complex.conjCLE).symm)

end Langlands.Global
