import Langlands.Shimura.PEL.HarrisKottwitzRegularVirtualOccurrence
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateSimpleProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateBimoduleProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTatePolarizeProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateConjugationProof
import Langlands.Shimura.Unitary.DefiniteTraceForm
import Langlands.JacquetLanglands.RegularDivisionParameters
import Langlands.AbelianScheme.PolarizedFiniteLevel.QuasiSeparatedDualWitness
import Langlands.AbelianScheme.FieldAmpleExistenceProof
import Langlands.AlgebraicGeometry.Picard.FieldBaseChangeAmpleProof

/-! # The regular Harris rational virtual reference -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField ComplexConjugate
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount
open CentralSimpleUnitaryData KottwitzLocal

private theorem initialForm (P : Prerequisites.{0}) {k : Type} [Field k]
    (X : AbelianScheme (Spec (.of k))) (W : DualWitness X) :
    ∃ μ, W.IsRationalPolarization P μ := by
  obtain ⟨L,hL⟩ := GroupScheme.fieldAmpleExistence k X.toGrp X.smooth X.proper X.geometricallyConnected
  let μ := lineBundleMumford P X W L
  refine ⟨homToHom0 μ, 1, μ, one_pos, ?_, by simp⟩
  exact isPolarization_of_nsmul_mumford P X algebraicallyClosedFieldPolarizationDivision W _ 1
    one_pos L (fun K _ _ t => Langlands.AlgebraicGeometry.Picard.fieldBaseChangeAmple k K t
      X.X.left X.X.hom L hL) (one_nsmul _)

private theorem tracePositive {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
    (σ : AlgebraInvolution ℚ A) (hσ : (σ.baseChange ℝ).IsPositive) (x : A) (hx : x ≠ 0) :
    0 < Langlands.Algebra.regularTrace ℚ A (x * σ x) := by
  have hy : σ x ≠ 0 := fun h => hx (σ.involutive.injective (h.trans σ.apply_zero.symm))
  have h := σ.traceForm_self_pos hσ hy
  rw [σ.traceForm_apply, σ.apply_apply] at h
  linarith

private theorem fieldTracePositive {M : Type} [Field M] [NumberField M]
    (j : AlgebraInvolution ℚ M) (hj : ∀ (τ : M →+* ℂ) x, τ (j x) = conj (τ x))
    (x : M) (hx : x ≠ 0) : 0 < _root_.Algebra.trace ℚ M (x * j x) := by
  classical
  have H := congrArg Complex.re (_root_.trace_eq_sum_embeddings ℂ (x := x * j x) (K := ℚ))
  rw [eq_ratCast (algebraMap ℚ ℂ), Complex.ratCast_re, Complex.re_sum] at H
  apply Rat.cast_pos (K := ℝ) |>.mp
  rw [H]
  have : Nonempty (M →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro τ _
  rw [map_mul, show τ (j x) = conj (τ x) from hj τ.toRingHom x, Complex.mul_conj,
    Complex.ofReal_re]
  exact Complex.normSq_pos.mpr ((map_ne_zero τ).mpr hx)

private theorem adjointMultiplier (P : Prerequisites.{0}) {k : Type} [Field k]
    {X : AbelianScheme (Spec (.of k))} (W : DualWitness X) (μ : Hom0 X (W.dual P))
    (f g : End0 X) (q : ℚ)
    (h : comp0 _ _ _ f.asHom μ = comp0 _ _ _ μ (W.rationalMap P W g.asHom))
    (he : g * f = algebraMap ℚ (End0 X) q) :
    W.rationalPullback P W f.asHom μ = q • μ := by
  have he' : comp0 _ _ _ f.asHom g.asHom = q • id0 X := by
    rw [Algebra.algebraMap_eq_smul_one] at he
    exact congrArg End.asHom he
  unfold DualWitness.rationalPullback
  rw [h, comp0_assoc, ← W.rationalMap_comp P W W, he', map_smul, W.rationalMap_id,
    map_smul, comp0_id0]

private theorem commuteIff {k : Type} [Field k] {X : AbelianScheme (Spec (.of k))}
    (u f : End0 X) : Commute u f ↔ comp0 _ _ _ u.asHom f.asHom = comp0 _ _ _ f.asHom u.asHom :=
  ⟨fun h => congrArg End.asHom h.eq.symm, fun h => congrArg End.of h.symm⟩

set_option maxHeartbeats 4200000 in
theorem harrisKottwitzRegularVirtualReference
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] [IsCMField K] {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    {p : ℕ} [Fact p.Prime] (P : Prerequisites.{0})
    (v : FinitePlacesAbove K (rationalPrimePlace p)) {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (U : FrobeniusExtension.{0} p r)
    (γ : D.rationalInvolution.similitudes) :
    HarrisKottwitzRegularVirtualReferenceStatement D C P v hAway U γ := by
  intro hD H
  let := D.finite
  let := D.similitudeSubfieldField γ hD
  let := D.similitudeSubfieldBaseAlgebra γ
  let : NumberField (D.similitudeSubfield γ) := NumberField.of_module_finite K _
  have : IsSimpleRing A := D.simple
  let M := ↥(D.similitudeSubfield γ)
  let a := (D.rationalInvolution.underlyingUnit γ : A)
  let g : M := ⟨a, Algebra.self_mem_adjoin_singleton _ _⟩
  let ι := (D.similitudeSubfield γ).val
  have hreg : ∀ x : A, Commute x (ι g) → ∃ d : ℕ, ∃ c : Fin d → K,
      x = ∑ i, c i • (ι g) ^ (i : ℕ) := by
    let := D.divisionRingOfIsDivision hD
    let := D.central
    intro x hx
    exact ⟨_, Langlands.JacquetLanglands.exists_sum_pow_of_commute_regular_division K A
      (a := a) (b := x) H.2.2.1 hx⟩
  obtain ⟨X,ρ,hρ,hg,hc⟩ := virtualSimpleAction D C hD U v γ H
  obtain ⟨Y,act,s,⟨d,hd,hd'⟩,hs,hK,hsF,hC,hZ,hT⟩ :=
    virtualBimodule X ρ g ι hAway hρ hg hc hreg
  have dim : HarrisTaylor.PrescribedRelativeDimension E Y.abelian n := by
    rw [← Module.finrank_mul_finrank ℚ K A, D.dimension, ← Module.finrank_mul_finrank ℚ E K,
      Algebra.IsQuadraticExtension.finrank_eq_two E K] at hd'
    have he : d = Module.finrank ℚ E * n ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [hd']
      ac_rfl
    rw [he] at hd
    exact hd
  let k := LocalResidueClosure v.1
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : IsAlgClosed k := IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
  let W := DualWitness.ofQuasiSeparated Y.abelian
  obtain ⟨μ,hμ⟩ := initialForm P Y.abelian W
  let σ := (D.harrisHodgePELAlgebra C).rationalInvolution
  obtain ⟨ν,hν,hA,_⟩ := virtualPolarize σ (Langlands.Algebra.regularTrace ℚ A) P Y.abelian W act μ
    hD (tracePositive σ (D.harrisHodgePELAlgebra_isPositive C)) hμ
  let j := D.similitudeSubfieldInvolution γ hD
  let e : M →+* M := {
    toFun := j
    map_zero' := j.map_zero
    map_one' := j.map_one
    map_add' := j.map_add
    map_mul' := fun x y => (j.map_mul x y).trans (mul_comm _ _) }
  let J : AlgebraInvolution ℚ M := {
    linear := e.toRatAlgHom.toLinearMap
    map_one := j.map_one
    map_mul := j.map_mul
    involutive := j.apply_apply }
  have hj : ∀ (τ : M →+* ℂ) x, τ (J x) = conj (τ x) :=
    virtualReferenceConjugation D C hD γ H.2.1
  obtain ⟨lam,hlam,hM,hkeep⟩ := virtualPolarize J (_root_.Algebra.trace ℚ M) P Y.abelian W
    s.toRatAlgHom ν (fun _ hx => isUnit_iff_ne_zero.mpr hx) (fieldTracePositive J hj) hν
  obtain ⟨u,hu,_⟩ := H.2.2.2.1
  have hm : g * J g = algebraMap ℚ M (virtualMultiplier r u : ℚ) := by
    let i := ι.toRingHom.toRatAlgHom
    apply i.injective
    rw [map_mul, i.toRingHom.map_rat_algebraMap, ← hu]
    exact (D.rationalInvolution.mem_similitudes_iff _).mp γ.property
  have hf : s (J g) * s g = algebraMap ℚ (End0 Y.abelian) (virtualMultiplier r u : ℚ) := by
    rw [← map_mul, mul_comm, hm, s.map_rat_algebraMap]
  have hpol := adjointMultiplier P W lam (s g) (s (J g)) _ (hM g) hf
  rw [hsF] at hpol
  let Z : VirtualDatum C P v r := {
    toVirtualTwist := Y
    dimension := dim
    action := act
    commute := fun b => hsF ▸ hC b g
    dualWitness := W
    polarization := lam
    isPolarization := hlam
    rosati := fun b => hkeep _ _ (hA b) (fun x => (hC b x).symm) (fun x => (hC (σ b) x).symm)
    scalar := u
    polarized := hpol }
  refine ⟨⟨Z, hu.symm, s, hs, hK, hsF, ?_, ?_, hT⟩⟩
  · intro f
    rw [hZ]
    exact and_congr (commuteIff _ _) (forall_congr' fun b => commuteIff (act b) _)
  · intro x y he
    have Hxy : J x = y := Subtype.ext he
    subst y
    exact hM x

end Langlands.Shimura.PEL.KottwitzPointCount
