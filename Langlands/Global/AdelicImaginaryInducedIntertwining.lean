import Langlands.Global.AdelicImaginaryInducedActionProof

/-! # Equivariance of the continued standard operators on the imaginary axis -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Global.ImaginaryAction

open Langlands.GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi

variable {F : Type} [Field F] [NumberField F]
  {G M M' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  [IsAffine M'.X.left] [LocallyOfFiniteType M'.X.hom]
  {X : InducingParabolic D M} {Y : InducingParabolic D M'}

local notation "H" => AdelicGroupPoints F G
local notation "dh" => (Measure.haar : Measure H)
local notation "Param" => RealCharacterParameter F X.P
local notation "im" => imaginaryParameter F X.P
abbrev Test (D : InductionData F G) (φ : H → ℂ) :=
  IsLeftFiniteTestFunction F G (D.K.comap (ofInfinite F G).toMonoidHom) φ

variable {ρ : RealCharacterParameter F X.P → Representation ℂ (AdelicGroupPoints F G) X.Space}
  {σ : RealCharacterParameter F Y.P → Representation ℂ (AdelicGroupPoints F G) Y.Space}
  {φ : AdelicGroupPoints F G → ℂ}

theorem orbit (hr : IsImaginaryInducedAction X ρ) (ν : Param) (x : X.Space) :
    Continuous (fun y => ρ ν y x) := by
  simpa only [Function.comp_def, LinearEquiv.apply_symm_apply, id_eq] using
    (hr.continuous x).comp ((continuous_const (y := X.e.symm ν)).prodMk continuous_id)

theorem test_integrable (hr : IsImaginaryInducedAction X ρ) (ν : Param) (x : X.Space)
    (hφ : Test D φ) : Integrable (fun y => φ y • (ρ ν y x : X.Space)) dh :=
  (hφ.1.smul (orbit hr ν x)).integrable_of_hasCompactSupport («μ» := dh)
    (hφ.2.1.smul_right (f' := fun y => ρ ν y x))

theorem eq_sum (X : InducingParabolic D M) {m : ℕ} {v : Fin m → H → ℂ} {x : X.Space}
    (hv : ∀ i, X.IsForm (v i)) (c : Fin m → ℂ)
    (hx : X.Represents x (fun g => ∑ i, c i * v i g)) :
    ∃ z : Fin m → X.Space, (∀ i, X.Represents (z i) (v i)) ∧ x = ∑ i, c i • z i := by
  choose z hz using fun i => (inducedRealization F G X).1 _ (hv i)
  have hrep := fun i => (hz i).2.2.2
  exact ⟨z, hrep, Subtype.ext (Lp.ext (hx.trans (represents_sum X hrep c).symm))⟩

theorem average_sum (hr : IsImaginaryInducedAction X ρ) (ν : Param) (hφ : Test D φ)
    {m : ℕ} {v : Fin m → H → ℂ} {x : X.Space}
    (hv : ∀ i, X.IsForm (v i)) (c : Fin m → ℂ)
    (hx : X.Represents x (fun g => ∑ i, c i * v i g)) :
    X.Represents (∫ y, φ y • (ρ ν y x : X.Space) ∂dh)
      (fun g => ∑ i, c i * X.hK.inducedConvolution (im ν) φ (v i) g) := by
  obtain ⟨z, hz, rfl⟩ := eq_sum X hv c hx
  let u (i : Fin m) (y : H) := φ y • (ρ ν y (z i) : X.Space)
  have hi (i : Fin m) : Integrable (u i) dh := test_integrable hr ν (z i) hφ
  have he (y : H) : φ y • (ρ ν y (∑ i, c i • z i) : X.Space) = ∑ i, c i • u i y := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_comm]
  simp_rw [he]
  rw [integral_finsetSum (f := fun i y => c i • u i y) _ (fun i _ => (hi i).smul (c i))]
  simp_rw [integral_smul]
  exact represents_sum X (fun i => hr.average (hv i) (hz i) ν φ hφ.1 hφ.2.1) c

variable {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {cw : M' ⟶ M}
  {T : (Fin X.n → ℝ) → X.Space →L[ℂ] Y.Space}

local notation "Standard" => IsImaginaryIntertwiningOperator X.hK Y.hK D.rho D.hsmooth D.hcalc
  X.iU X.l X.a X.r X.hA X.hT Y.iU Y.l Y.π w cw X.μM Y.μM X.e Y.e X.β Y.β T
local notation "W" => realWeylParameter X.l cw Y.π

private theorem intertwine_average (hw : IsWeylConjugation X.p X.l Y.p Y.l w cw)
    (hr : IsImaginaryInducedAction X ρ) (hs : IsImaginaryInducedAction Y σ) (hT : Standard)
    (a : Fin X.n → ℝ) {x : X.Space} {v : H → ℂ} (hv : X.IsForm v) (hx : X.Represents x v)
    (hφ : Test D φ) :
    T a (∫ y, φ y • (ρ (X.e a) y x : X.Space) ∂dh) =
      ∫ y, φ y • (σ (W (X.e a)) y (T a x) : Y.Space) ∂dh := by
  let expand := fun u (hu : X.IsForm u) =>
    MainTermFamily.intertwiningSquareIntegrableExpansion F G X.P M X.U Y.P M' Y.U X.A Y.A
      X.p X.iU X.l X.a X.r X.hA X.hT Y.p Y.iU Y.l Y.a Y.r Y.π w cw
      D.hG X.hUR Y.hUR Y.hMul Y.hπ hw D.K X.hK Y.hK D.rho D.hsmooth D.hcalc
      u D.hmax D.hrho hu
  obtain ⟨m, ψ, c, Ω, e⟩ := expand _ hv
  obtain ⟨k, u, b, hu, hcu⟩ := finite_convolution X hv hφ
  choose n ξ d Ω' e' using fun j => expand _ (hu j)
  choose l υ q _ha hcv using fun i => finite_convolution Y (e.1 i) hφ
  have src := hr.average hv hx (X.e a) φ hφ.1 hφ.2.1
  have tgt := average_sum hs (W (X.e a)) hφ e.1 (fun i => c i (im (X.e a)))
    (hT _ hv _ _ _ _ e.1 e.2.1 e.2.2.1 e.2.2.2 x hx a)
  unfold IsIwasawaCompact.inducedConvolution at src tgt
  simp_rw [hcu.2 (im (X.e a))] at src
  simp_rw [fun i => (hcv i).2 (imaginaryParameter F Y.P (W (X.e a)))] at tgt
  obtain ⟨z, hz, hz'⟩ := eq_sum X hu (fun j => b j (im (X.e a))) src
  rw [hz', map_sum]
  simp only [map_smul]
  have hsrc := represents_sum Y (fun j => hT _ (hu j) _ _ _ _ (e' j).1 (e' j).2.1
    (e' j).2.2.1 (e' j).2.2.2 (z j) (hz j) a) (fun j => b j (im (X.e a)))
  have hvals (g : H) : (∑ j, b j (im (X.e a)) * ∑ t, d j t (im (X.e a)) * ξ j t g) =
      ∑ i, c i (im (X.e a)) * ∑ t, q i t (imaginaryParameter F Y.P (W (X.e a))) * υ i t g := by
    simpa only [weylParameter_imaginaryParameter] using
      continuedIntertwining_integral_translate X.hK Y.hK D.rho D.hsmooth D.hcalc
        X.iU X.l X.r X.hA X.hT Y.iU Y.l Y.π w cw D.hG X.hUR
        Y.r.isCompatible.parabolic Y.hUR Y.r.isCompatible.levi Y.hMul Y.hπ hw
        D.hmax D.hrho hφ.1 hφ.2.1 hv.1 e (fun j => (hu j).1) hcu e' hcv (X.e a) g
  rw [funext hvals] at hsrc
  exact Subtype.ext (Lp.ext (hsrc.trans tgt.symm))

/-- The standard operator is equivariant at every imaginary parameter, including
singular parameters of the Weyl action. -/
theorem intertwine (hw : IsWeylConjugation X.p X.l Y.p Y.l w cw)
    (hr : IsImaginaryInducedAction X ρ) (hs : IsImaginaryInducedAction Y σ) (hT : Standard)
    (a : Fin X.n → ℝ) (g : H) (x : X.Space) :
    T a (ρ (X.e a) g x) = σ (W (X.e a)) g (T a x) := by
  let A : X.Space →ₗᵢ[ℂ] X.Space := ⟨ρ (X.e a) g, hr.norm _ _⟩
  let B : Y.Space →ₗᵢ[ℂ] Y.Space := ⟨σ (W (X.e a)) g, hs.norm _ _⟩
  suffices he : (T a).comp A.toContinuousLinearMap = B.toContinuousLinearMap.comp (T a) from
    congrArg (fun L : X.Space →L[ℂ] Y.Space => L x) he
  refine ext_on_forms X fun v hv z hz => sub_eq_zero.mp ?_
  refine zero_of_averages (D := D) X.hK.isCompact
    (fun y => T a (ρ (X.e a) y z) - σ (W (X.e a)) y (T a z))
    (((T a).continuous.comp (orbit hr _ z)).sub (orbit hs _ (T a z))) ?_ g
  intro φ hφ
  have hi := test_integrable hr (X.e a) z hφ
  simp only [smul_sub, ← (T a).map_smul]
  exact (integral_sub ((T a).integrable_comp hi) (test_integrable hs _ (T a z) hφ)).trans
    (sub_eq_zero.mpr (((T a).integral_comp_comm hi).trans (intertwine_average hw hr hs hT a hv hz hφ)))

end Langlands.Global.ImaginaryAction
