import Langlands.Shimura.PEL.HarrisKottwitzOrderPencil
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Geometric factorization of the prime-local determinant condition -/
noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open NumberField IsDedekindDomain.HeightOneSpectrum IsLocalRing
open scoped TensorProduct Langlands.PrimeLocalIntegers KottwitzUnramified.PadicCharts
open Global.AdelicFunctoriality KottwitzLocal KottwitzUnramified KottwitzUnramified.PadicCharts
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalDatum
variable {E K A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] {j : L →+* K} {τ₀ : L →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
  {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} (B : GeometricChart c θ)
  {k : Type} [Field k] (r : ResidueField (geometricIntegers p) →+* k)
  (H : Dat.CompletedOrderChart) {I : Type} [Fintype I]

local notation "hΦ" => isCMSection_harrisCMSection E j τ₀
open scoped Classical
set_option maxHeartbeats 800000

set_option quotPrecheck false
local notation "S" => Algebra.algebraMapSubmonoid (𝓞 K) (Ideal.span {(p : ℤ)}).primeCompl

variable [hk : CharP k p]

omit [NumberField K] [IsTotallyComplex K] in
include r hk in
private theorem unit_cmIntegralEmbedding (i : K →+* ℂ) (a : S) :
    IsUnit (cmIntegralEmbedding θ i a) := by
  obtain ⟨_, ⟨z, hz, rfl⟩⟩ := a
  apply (residue_ne_zero_iff_isUnit _).mp
  intro h
  have hz' := congrArg r h
  change r (residue _ (cmIntegralEmbedding θ i (algebraMap ℤ (𝓞 K) z))) = r 0 at hz'
  rw [eq_intCast, map_intCast, map_intCast, map_intCast, map_zero] at hz'
  exact hz (Ideal.mem_span_singleton.mpr ((CharP.intCast_eq_zero_iff _ p z).mp hz'))

/-- The extension of a geometric embedding to the prime-local integers. -/
def cmPrimeEmbedding (i : K →+* ℂ) : PrimeLocalRingOfIntegers K p →+* geometricIntegers p :=
  IsLocalization.lift (M := S) (unit_cmIntegralEmbedding (θ := θ) r i)

omit [IsTotallyComplex K] in
theorem cmPrimeEmbedding_comp (i : K →+* ℂ) :
    (geometricIntegers p).subtype.comp (cmPrimeEmbedding (θ := θ) r i) =
      θ.comp (i.comp (primeLocalRingOfIntegersToField K p)) := by
  apply IsLocalization.ringHom_ext S
  ext x
  simp only [RingHom.comp_apply, cmPrimeEmbedding, primeLocalRingOfIntegersToField,
    IsLocalization.lift_eq]
  rfl

private theorem map_determinant_complex :
    MvPolynomial.map (C.distinguishedEmbedding.comp (primeLocalRingOfIntegersToField K p))
      Dat.determinant = D.kottwitzHodgeDeterminant C (fun t => (Dat.basis t : A)) := by
  have he : C.distinguishedEmbedding.comp (D.harrisReflexToCM C).toRingHom =
      (D.kottwitzCocharacterReflexField C).val.toRingHom := by
    ext x
    exact D.distinguishedEmbedding_harrisReflexToCM C x
  rw [← MvPolynomial.map_map, Dat.determinant_map, D.map_kottwitzReflexDeterminantBaseChange,
    he, D.kottwitzReflexDeterminantBaseChange_inclusion]

/-- Each complex column contributes one copy of the corresponding integral pencil. -/
theorem map_determinant_integral :
    MvPolynomial.map (cmPrimeEmbedding (θ := θ) r C.distinguishedEmbedding) Dat.determinant =
      ∏ i : K →+* ℂ, pencil (orderFactor B H i ∘ Dat.basis) ^ C.hodgeFunction i := by
  have hc : D.kottwitzHodgeDeterminant C (fun t => (Dat.basis t : A)) =
      ∏ i : K →+* ℂ, pencil (fun t => C.embeddingEvaluation hΦ D.totallyRealBasis i
        (Dat.basis t)) ^ C.hodgeFunction i := by
    apply MvPolynomial.funext
    intro z
    simp only [eval_hodge_columns D C hΦ, map_prod, map_pow, pencil_eval, D.realHodgeFunction_eq]
  apply MvPolynomial.map_injective (geometricIntegers p).subtype Subtype.val_injective
  rw [MvPolynomial.map_map, cmPrimeEmbedding_comp, ← MvPolynomial.map_map,
    map_determinant_complex, hc]
  simp only [map_prod, map_pow, orderFactor_pencil]

/-- Evaluation of the determinant condition over a geometric residue field. -/
theorem eval_determinant_reduction (f : PrimeLocalRingOfIntegers K p →+* k)
    (hf : ∀ x : 𝓞 K, f (algebraMap (𝓞 K) _ x) = r (cmResidueEmbedding θ C.distinguishedEmbedding x))
    (z : Fin Dat.rank → k) :
    MvPolynomial.eval z (MvPolynomial.map f Dat.determinant) =
      ∏ i : K →+* ℂ, (∑ t, z t • orderReduction B r H (Dat.basis t) i).det ^ C.hodgeFunction i := by
  have he : f = (r.comp (residue _)).comp (cmPrimeEmbedding (θ := θ) r C.distinguishedEmbedding) := by
    apply IsLocalization.ringHom_ext S
    ext x
    simp only [RingHom.comp_apply, cmPrimeEmbedding, IsLocalization.lift_eq]
    exact hf x
  rw [he, ← MvPolynomial.map_map, map_determinant_integral B r H]
  simp only [map_prod, map_pow, pencil_map, pencil_eval]
  rfl

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
