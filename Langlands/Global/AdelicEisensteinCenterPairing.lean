import Langlands.Global.AdelicNormOneHaarRightInvariantProof
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Dominated norm-one adjoints and finite central spectral separation -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints

section NormOneAdjoint

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G)

local notation "Q" => NormOneRationalQuotient F G
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "translate" => LeftCosetSpace.rightTranslate (rationalNormOneSubgroup F G)

include hG in
/-- A derivative of a norm-one right translate has integral zero when dominated
locally by an integrable derivative bound. -/
theorem integral_rightTranslate_derivative_eq_zero (f : Q → ℂ) (hf : Integrable f dG)
    (flow : ℝ → normOneSubgroup F G) (hflow : flow 0 = 1)
    (df : ℝ → Q → ℂ) (hdf : AEStronglyMeasurable (df 0) dG) {U : Set ℝ} (hU : U ∈ 𝓝 0)
    (bound : Q → ℝ) (hbound : Integrable bound dG)
    (hDom : ∀ᵐ q ∂dG, ∀ t ∈ U, ‖df t q‖ ≤ bound q)
    (hDeriv : ∀ᵐ q ∂dG, ∀ t ∈ U, HasDerivAt (fun s => f (translate (flow s) q)) (df t q) t) :
    Integrable (df 0) dG ∧ (∫ q, df 0 q ∂dG) = 0 := by
  let := normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  let H (t : ℝ) (q : Q) := f (translate (flow t) q)
  have hMP (t : ℝ) : MeasurePreserving (translate (flow t)) dG dG :=
    measurePreserving_rightTranslate_normOneRationalQuotientHaarMeasure F G (flow t)
  have hMeas (t : ℝ) : AEStronglyMeasurable (H t) dG := hf.aestronglyMeasurable.comp_measurePreserving (hMP t)
  have hI : Integrable (H 0) dG := by
    change Integrable (fun q => f (translate (flow 0) q)) dG
    simpa [hflow, LeftCosetSpace.rightTranslate_one] using hf
  obtain ⟨hi, hD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := H) (F' := df) hU
    (Eventually.of_forall hMeas) hI hdf hDom hbound hDeriv
  have hC : (fun t => ∫ q, H t q ∂dG) = fun _ : ℝ => ∫ q, f q ∂dG := by
    funext t
    let e := (LeftCosetSpace.rightTranslateHomeomorph (rationalNormOneSubgroup F G) (flow t)).toMeasurableEquiv
    exact (show MeasurePreserving e dG dG from hMP t).integral_comp' f
  rw [hC] at hD
  exact ⟨hi, hD.unique (hasDerivAt_const (0 : ℝ) (∫ q, f q ∂dG))⟩

include hG in
/-- The negative of the same directional derivative is the adjoint on a norm-one
pairing, provided the differentiated product has an integrable local majorant. -/
theorem integral_normOne_directional_adjoint (f g df dg : Q → ℂ)
    (flow : ℝ → normOneSubgroup F G) (hflow : flow 0 = 1)
    (hfg : Integrable (fun q => f q * starRingEnd ℂ (g q)) dG)
    (hdfg : Integrable (fun q => df q * starRingEnd ℂ (g q)) dG)
    (hfdg : Integrable (fun q => f q * starRingEnd ℂ (dg q)) dG)
    {U : Set ℝ} (hU : U ∈ 𝓝 0) (bound : Q → ℝ) (hb : Integrable bound dG)
    (hDom : ∀ᵐ q ∂dG, ∀ t ∈ U,
      ‖df (translate (flow t) q) * starRingEnd ℂ (g (translate (flow t) q)) +
        f (translate (flow t) q) * starRingEnd ℂ (dg (translate (flow t) q))‖ ≤ bound q)
    (hDeriv : ∀ᵐ q ∂dG, ∀ t ∈ U,
      HasDerivAt (fun s => f (translate (flow s) q)) (df (translate (flow t) q)) t ∧
      HasDerivAt (fun s => g (translate (flow s) q)) (dg (translate (flow t) q)) t) :
    (∫ q, df q * starRingEnd ℂ (g q) ∂dG) =
      -(∫ q, f q * starRingEnd ℂ (dg q) ∂dG) := by
  let H (t : ℝ) (q : Q) :=
    df (translate (flow t) q) * starRingEnd ℂ (g (translate (flow t) q)) +
      f (translate (flow t) q) * starRingEnd ℂ (dg (translate (flow t) q))
  have hH0 : H 0 = (fun q => df q * starRingEnd ℂ (g q) + f q * starRingEnd ℂ (dg q)) := by
    funext q
    simp only [H, hflow, LeftCosetSpace.rightTranslate_one]
  have hHm : AEStronglyMeasurable (H 0) dG := by
    rw [hH0]
    exact hdfg.aestronglyMeasurable.add hfdg.aestronglyMeasurable
  have hHd : ∀ᵐ q ∂dG, ∀ t ∈ U, HasDerivAt
      (fun s => (fun y => f y * starRingEnd ℂ (g y)) (translate (flow s) q)) (H t q) t := by
    filter_upwards [hDeriv] with q hq
    intro t ht
    obtain ⟨hF, hG'⟩ := hq t ht
    have hc : HasDerivAt (fun s => starRingEnd ℂ (g (translate (flow s) q)))
        (starRingEnd ℂ (dg (translate (flow t) q))) t :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hG'
    simpa only [H, Pi.mul_def, add_comm] using hF.mul hc
  have h := (integral_rightTranslate_derivative_eq_zero hG _ hfg flow hflow H hHm hU
    bound hb hDom hHd).2
  rw [hH0, integral_add hdfg hfdg] at h
  exact eq_neg_of_add_eq_zero_left h

end NormOneAdjoint

section Centre

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The pairing of a fixed test with a family of generalized infinitesimal characters vanishes
at the parameter zero if the transposed central action has a nonconstant polynomial eigenvalue
along the parameter line. -/
private theorem linearPairing_eq_zero_at_zero (D : Module.End ℂ V) (p : Polynomial ℂ)
    (hp : 0 < p.natDegree) (L : ℝ → Module.Dual ℂ V) (v : V)
    (hEig : ∀ᶠ t : ℝ in 𝓝 0, ∀ w, L t (D w) = p.eval (t : ℂ) * L t w)
    (hCont : ContinuousAt (fun t => L t v) 0) : L 0 v = 0 := by
  let Ddual := D.dualMap
  let q := Ddual.charpoly
  have hq : q ≠ 0 := Ddual.charpoly_monic.ne_zero
  let R := q.comp p
  have hR : R ≠ 0 := by
    rw [← Polynomial.leadingCoeff_ne_zero, Polynomial.leadingCoeff_comp hp.ne']
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq)
      (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hp)))
  have hRoots : {t : ℝ | R.IsRoot (t : ℂ)}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hR).preimage Complex.ofReal_injective.injOn
  have hAvoid : ∀ᶠ t : ℝ in 𝓝[≠] 0, ¬R.IsRoot (t : ℂ) :=
    nhdsNE_le_cofinite 0 hRoots.compl_mem_cofinite
  have hz : (fun t : ℝ => L t v) =ᶠ[𝓝[≠] 0] (fun _ => 0) := by
    filter_upwards [hAvoid, hEig.filter_mono nhdsWithin_le_nhds] with t ht hE
    by_contra hneq
    have hL : L t ≠ 0 := fun he => hneq (by rw [he]; rfl)
    have hvec : Module.End.HasEigenvector Ddual (p.eval (t : ℂ)) (L t) :=
      ⟨Module.End.mem_eigenspace_iff.mpr (LinearMap.ext fun w => hE w), hL⟩
    apply ht
    change (q.comp p).eval (t : ℂ) = 0
    rw [Polynomial.eval_comp]
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp
      (Module.End.hasEigenvalue_of_hasEigenvector hvec)
  exact tendsto_nhds_unique (hCont.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hz.symm)

variable {X : Type*} [MeasurableSpace X] (dX : Measure X)
  (test : V →ₗ[ℂ] (X → ℂ)) (E : ℝ → X → ℂ)
  (D : Module.End ℂ V) (p : Polynomial ℂ) (v : V)

local notation "pair(" t "," w ")" => (fun x => test w x * starRingEnd ℂ (E t x))

/-- The scalar step of the adjoint argument for Eisenstein orthogonality. The finite test space
carries the transposed central action `D`. The integrated adjoint identity supplies a varying
polynomial eigenvalue of the functional along the imaginary line. -/
def EisensteinCenterPairingStatement : Prop :=
  have := ‹FiniteDimensional ℂ V›;
  0 < p.natDegree →
  (∀ (t : ℝ) (w : V), Integrable pair(t, w) dX) →
  (∀ᶠ t : ℝ in 𝓝 0, ∀ w : V,
    (∫ x, pair(t, D w) x ∂dX) = p.eval (t : ℂ) * (∫ x, pair(t, w) x ∂dX)) →
  (∃ bound : X → ℝ, Integrable bound dX ∧
    ∀ᶠ t : ℝ in 𝓝 0, ∀ᵐ x ∂dX, ‖pair(t, v) x‖ ≤ bound x) →
  (∀ᵐ x ∂dX, ContinuousAt (fun t : ℝ => pair(t, v) x) 0) →
  ∫ x, pair(0, v) x ∂dX = 0

/-- Build the linear functionals by absolutely convergent integration and use the
local integrable majorant to pass the scalar vanishing to the center of the parameter line. -/
theorem eisensteinCenterPairing : EisensteinCenterPairingStatement dX test E D p v := by
  intro hp hI hEq hDom hCont
  let L (t : ℝ) : Module.Dual ℂ V :=
    { toFun w := ∫ x, pair(t, w) x ∂dX
      map_add' := fun w u => by
        simp only [map_add, Pi.add_apply, add_mul]
        exact integral_add (hI t w) (hI t u)
      map_smul' := fun a w => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
          RingHom.id_apply] }
  obtain ⟨b, hb, hD⟩ := hDom
  have hC : ContinuousAt (fun t : ℝ => L t v) 0 :=
    continuousAt_of_dominated (Eventually.of_forall fun t => (hI t v).aestronglyMeasurable)
      hD hb hCont
  exact linearPairing_eq_zero_at_zero D p hp L v hEq hC

end Centre

end Langlands.Global
