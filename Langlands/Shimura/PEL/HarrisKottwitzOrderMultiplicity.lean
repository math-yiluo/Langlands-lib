import Langlands.Shimura.PEL.HarrisKottwitzOrderDeterminant
import Langlands.Shimura.PEL.HarrisKottwitzOrderSplit
import Langlands.Shimura.PEL.HarrisKottwitzTangentPair
import Langlands.Shimura.PEL.HarrisKottwitzCornerMultiplicity
import Langlands.Shimura.Unitary.KottwitzHarrisComparison

/-! # Geometric multiplicities from the tangent determinant condition -/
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
variable [Algebra (PrimeLocalIntegers p) k] (hu : IsUnramifiedAt (rationalPrimePlace p) K)
  {X T : Type} [AddCommGroup X] [Module k X] [Module.Finite k X]
  [AddCommGroup T] [Module k T]
local notation "V" => ((K →+* ℂ) → Matrix (Fin n) (Fin n) k)

/-- The basis of the product of matrix rings obtained by reducing the order basis. -/
def orderReductionBasis (hu : IsUnramifiedAt (rationalPrimePlace p) K) :
    Module.Basis (Fin Dat.rank) k V :=
  (Dat.basis.baseChange k).map (orderSplit B r H hu).toLinearEquiv

theorem orderReductionBasis_apply (t : Fin Dat.rank) :
    orderReductionBasis B r H hu t = orderReduction B r H (Dat.basis t) := by
  apply (orderSplit B r H hu).symm.injective
  rw [orderSplit_symm_reduction, orderReductionBasis, Module.Basis.map_apply,
    Module.Basis.baseChange_apply]
  exact (orderSplit B r H hu).symm_apply_apply _

include B r H in
include hu in
theorem exists_orderReduction_sum (x : V) :
    ∃ z : Fin Dat.rank → k, ∑ t, z t • orderReduction B r H (Dat.basis t) = x := by
  refine ⟨(orderReductionBasis B r H hu).repr x, ?_⟩
  simpa only [orderReductionBasis_apply] using (orderReductionBasis B r H hu).sum_repr x

variable (b : Dat.order →+* Module.End k T)

/-- Determinant of the action of an arbitrary element of the split order. -/
theorem det_splitAction (w : (K →+* ℂ) → ℕ)
    (hb : ∀ z : Fin Dat.rank → k, LinearMap.det (∑ t, z t • b (Dat.basis t)) =
      ∏ i : K →+* ℂ, (∑ t, z t • orderReduction B r H (Dat.basis t) i).det ^ w i)
    (x : V) : LinearMap.det (splitAction B r H hu b x) = ∏ i, (x i).det ^ w i := by
  obtain ⟨z, rfl⟩ := exists_orderReduction_sum B r H hu x
  simp only [map_sum, map_smul, splitAction_reduction, hb, Finset.sum_apply, Pi.smul_apply]

variable [CharP k p] (f : PrimeLocalRingOfIntegers K p →+* k)
    (hf : ∀ x : 𝓞 K, f (algebraMap (𝓞 K) _ x) = r (cmResidueEmbedding θ C.distinguishedEmbedding x))
    (hb : ∀ z : Fin Dat.rank → k, LinearMap.det (∑ t, z t • b (Dat.basis t)) =
      MvPolynomial.eval z (MvPolynomial.map f Dat.determinant))

include hf hb in
include hu in
theorem det_tangent (a : I → Dat.order) (z : I → k) :
    LinearMap.det (∑ t, z t • b (a t)) =
      ∏ i : K →+* ℂ, (∑ t, z t • orderReduction B r H (a t) i).det ^ C.hodgeFunction i := by
  have h := det_splitAction B r H hu b C.hodgeFunction (fun z =>
    (hb z).trans (eval_determinant_reduction B r H f hf z))
    (∑ t, z t • orderReduction B r H (a t))
  simpa only [map_sum, map_smul, splitAction_reduction, Finset.sum_apply, Pi.smul_apply] using h

variable [Module.Finite k T]

include hf hb in
theorem tangent_corner [Infinite k] (s : K →+* ℂ) (i : Fin n) :
    Module.finrank k (LinearMap.range (splitAction B r H hu b (splitUnit k s i i))) =
      C.hodgeFunction s :=
  finrank_corner_of_det _ _ (det_splitAction B r H hu b C.hodgeFunction (fun z =>
    (hb z).trans (eval_determinant_reduction B r H f hf z))) s i

omit [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] in
omit [Algebra (PrimeLocalIntegers p) k] [CharP k p] in
private theorem conjugate_prod (d : (K →+* ℂ) → k) :
    (∏ i, d i ^ C.hodgeFunction i) * (∏ i, d (ComplexEmbedding.conjugate i) ^ C.hodgeFunction i) =
      ∏ i, d i ^ n := by
  have hi : Function.Involutive (ComplexEmbedding.conjugate (K := K)) := by
    intro i
    ext x
    exact star_star (i x)
  have he : (∏ i, d (ComplexEmbedding.conjugate i) ^ C.hodgeFunction i) =
      ∏ i, d i ^ C.hodgeFunction (ComplexEmbedding.conjugate i) := by
    apply Fintype.prod_equiv hi.toPerm
    intro i
    change _ = d (ComplexEmbedding.conjugate i) ^ C.hodgeFunction (ComplexEmbedding.conjugate
      (ComplexEmbedding.conjugate i))
    rw [hi i]
  rw [he, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_add, KottwitzDual.harrisCharts_hodgeFunction_add_conjugate hΦ C i]

variable (P : TangentPair k X T) (a : Dat.order →+* Module.End k X)
  (hi : ∀ m t, a m (P.incl t) = P.incl (b m t))
  (ha : ∀ m x t, P.pairing (a m x) (P.incl t) = P.pairing x (P.incl (b (Dat.orderInvolution m) t)))

include hf hb hi ha in
theorem det_ambient (x : V) :
    LinearMap.det (splitAction B r H hu a x) = ∏ i, (x i).det ^ n := by
  apply det_splitAction B r H hu a (fun _ => n) _ x
  intro z
  rw [P.det_sum _ (b ∘ Dat.basis) (b ∘ Dat.orderInvolution ∘ Dat.basis)
    (fun t => hi (Dat.basis t)) (fun t => ha (Dat.basis t)) z]
  have h := det_tangent B r H hu b f hf hb (Dat.orderInvolution ∘ Dat.basis) z
  simp only [Function.comp_apply, orderReduction_involution_det] at h
  simp only [Function.comp_apply]
  rw [h, det_tangent B r H hu b f hf hb Dat.basis]
  exact conjugate_prod (C := C) fun i => (∑ t, z t • orderReduction B r H (Dat.basis t) i).det

include hf hb hi ha hu B H in
theorem generator_of_tangent [Infinite k] :
    ∃ v : X, Submodule.span k (Set.range fun m => a m v) = ⊤ := by
  let : NeZero n := ⟨(Nat.zero_lt_of_lt D.rank_gt_one).ne'⟩
  exact orderGenerator_of_rank B r H hu a fun s => finrank_corner_of_det _ (fun _ => n)
    (det_ambient B r H hu b f hf hb P a hi ha) s 0

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
