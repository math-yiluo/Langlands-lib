import Langlands.Shimura.PEL.HarrisKottwitzVirtualReturnedOrder

/-! # The full tensor norm from the two quadratic components -/
noncomputable section
open NumberField Langlands.CentralSimple
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
open Langlands.Algebra.SeparableTensor
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Shimura.PEL.KottwitzPointCount

section Tensor
variable {J M F L : Type} [Field J] [CharZero J] [Field M] [CharZero M]
    [Field F] [CharZero F] [Field L] [NumberField L] [Algebra L M]
    [FiniteDimensional L M] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]

local notation "c" => (IsCMField.complexConj L).toRingEquiv.toRingHom

/-- Product of the component norms for an embedding of the quadratic field
and its conjugate, with a specified rational structure on the larger field. -/
def componentPair (alg : Algebra ℚ M) (ι : J →+* F) (α : L →+* F) : J ⊗[ℚ] M →* F :=
  componentNormOver alg ι α * componentNormOver alg ι (α.comp c)

private theorem norm_components_closed [IsAlgClosed F] (ι : J →+* F) (α : L →+* F)
    (x : J ⊗[ℚ] M) :
    ι (Algebra.norm J x) = componentNorm ι α x * componentNorm ι (α.comp c) x := by
  classical
  let : FiniteDimensional ℚ M := Module.Finite.trans L M
  have hQ : ι (Algebra.norm J x) = ∏ s : M →ₐ[ℚ] F, tensorValue ι s.toRingHom x := by
    let e := AlgEquiv.ofBijective (embeddingEvaluation ℚ M F)
      (embeddingEvaluationStatement ℚ M F (fun _ => IsAlgClosed.splits _))
    refine (norm_baseChange_naturality (Module.finBasis ℚ M) ι.toRatAlgHom x).symm.trans ?_
    rw [← Algebra.norm_eq_of_algEquiv e, Langlands.Algebra.norm_pi]
    refine Finset.prod_congr rfl fun s _ => ?_
    induction x using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, Pi.add_apply, hy, hz]
    | tmul a m => rw [Algebra.TensorProduct.map_tmul]; rfl
  rw [hQ, componentNorm_eq_prod, componentNorm_eq_prod]
  let S := letI := α.toAlgebra; M →ₐ[L] F
  let T := letI := (α.comp c).toAlgebra; M →ₐ[L] F
  let : Fintype S := letI := α.toAlgebra; inferInstanceAs (Fintype (M →ₐ[L] F))
  let : Fintype T := letI := (α.comp c).toAlgebra; inferInstanceAs (Fintype (M →ₐ[L] F))
  let f : S ⊕ T → (M →ₐ[ℚ] F) := Sum.elim
    (fun s : S => letI := α.toAlgebra; s.toRingHom.toRatAlgHom)
    (fun s : T => letI := (α.comp c).toAlgebra; s.toRingHom.toRatAlgHom)
  have hd (s : S) (t : T) : f (.inl s) ≠ f (.inr t) := by
    intro he
    apply IsCMField.complexConj_ne_one L
    ext a
    apply α.injective
    have hs : f (.inl s) (algebraMap L M a) = α a := by
      let := α.toAlgebra
      exact s.commutes a
    have ht : f (.inr t) (algebraMap L M a) = α (c a) := by
      let := (α.comp c).toAlgebra
      exact t.commutes a
    exact ht.symm.trans ((DFunLike.congr_fun he (algebraMap L M a)).symm.trans hs)
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    constructor
    · rintro (s | s) (t | t) h
      · let := α.toAlgebra
        exact congrArg Sum.inl (AlgHom.ext fun m => DFunLike.congr_fun h m)
      · exact (hd s t h).elim
      · exact (hd t s h.symm).elim
      · let := (α.comp c).toAlgebra
        exact congrArg Sum.inr (AlgHom.ext fun m => DFunLike.congr_fun h m)
    · have hs : Fintype.card S = Module.finrank L M := by
        let := α.toAlgebra
        exact AlgHom.card_of_splits L M F (fun _ => IsAlgClosed.splits _)
      have ht : Fintype.card T = Module.finrank L M := by
        let := (α.comp c).toAlgebra
        exact AlgHom.card_of_splits L M F (fun _ => IsAlgClosed.splits _)
      rw [Fintype.card_sum, hs, ht, AlgHom.card_of_splits ℚ M F (fun _ => IsAlgClosed.splits _),
        ← Module.finrank_mul_finrank ℚ L M, Algebra.IsQuadraticExtension.finrank_eq_two ℚ L,
        two_mul]
  rw [← (Equiv.ofBijective f hf).prod_comp, Fintype.prod_sum_type]
  rfl

/-- The product on the two components is the ordinary norm after scalar extension. -/
theorem norm_componentPair (alg : Algebra ℚ M) (ι : J →+* F) (α : L →+* F)
    (x : J ⊗[ℚ] M) : ι (Algebra.norm J x) = componentPair alg ι α x := by
  have he : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  let β := algebraMap F (AlgebraicClosure F)
  change _ = componentNorm ι α x * componentNorm ι (α.comp c) x
  apply β.injective
  rw [map_mul, componentNorm_map, componentNorm_map]
  exact norm_components_closed (β.comp ι) (β.comp α) x

end Tensor

open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CentralSimpleUnitaryData

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [Algebra L K]
open scoped TensorProduct
open KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified CentralSimple
namespace WittQuadratic
variable [IsCMField L] [Algebra.IsQuadraticExtension ℚ L] {τ : L →+* ℂ}
    {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {r : ℕ} {U : FrobeniusExtension.{0} p r}
    {C : WittClosure p k} {θ : ℂ →+* PadicAlgCl p} (Q : WittQuadratic C θ τ)
local notation "J" => U.field.Carrier
local notation "F" => FractionRing (WittVector p k)
local notation "R" => D.rationalInvolution
private local instance (X : PadicField.{0} p) : CharZero X.Carrier :=
  Algebra.charZero_of_charZero (Padic p) X.Carrier
private local instance : CharZero F := charZero_of_injective_ringHom
  (DieudonneModule.padicToWittFraction p k).injective

variable (D U) (i : VirtualWitt.PeriodicEmbedding p k U.frobenius r)
variable (t : KottwitzTriple D p U.field.Carrier)
  [Module.Finite ℚ A] (hm : t.HasMatchingNorm (U.frobenius.restrictScalars ℚ) r
    (U.embedding.restrictScalars ℚ)) (hD : D.IsDivision) (hreg : IsRegularRational D t.rational)
local notation "M" => D.similitudeSubfield t.rational
local notation "j" => VirtualForms.inclusion D t.rational J

include hreg in
/-- For the product with its adjoint, the two components have equal norm. -/
theorem pair_norm_order (a : VirtualWitt.ReturnedFactors U t hm) :
    wittOrder p k (i.embedding (Algebra.norm J a.pair.val)) =
      2 * Q.fieldOrder D U i t hD a.pair.val := by
  let alg : Algebra ℚ (M) := inferInstance
  let := D.finite
  let := D.similitudeSubfieldField t.rational hD
  let : CharZero (M) := Algebra.charZero_of_charZero K _
  let : Algebra L M := Algebra.compHom (M) (algebraMap L K)
  let : IsScalarTower L K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : FiniteDimensional L M := Module.Finite.trans K M
  let d := (IsCMField.complexConj L).toRingEquiv
  have hd (y : L) : cmConjugation E K (algebraMap L K y) = algebraMap L K (d y) := by
    let s := Classical.arbitrary (K →+* ℂ)
    apply s.injective
    rw [embedding_cmConjugation]
    exact (IsCMField.complexEmbedding_complexConj L (s.comp (algebraMap L K)) y).symm
  have hs (α : L →+* F) : componentNormOver alg i.embedding α a.pair.val =
      sectionNorm D i.embedding α (j a.pair.val) :=
    (sectionNorm_subfield_over (D := D) alg i.embedding α (M).val
      (regular_field_degree D U t hD hreg) a.pair.val).symm
  have hf : (R).baseChange J (j a.pair.val) = j a.pair.val := by
    rw [a.pair_eq, AlgebraInvolution.apply_mul, AlgebraInvolution.involutive]
  have he := sectionNorm_involution D i.embedding Q.embedding d hd (j a.pair.val)
  rw [hf] at he
  rw [norm_componentPair alg i.embedding Q.embedding, componentPair, MonoidHom.mul_apply,
    hs, hs, ← he, ← pow_two, wittOrder_pow, Q.fieldOrder_eq D U i t hD hreg]
  rfl

end WittQuadratic
end Langlands.Shimura.PEL.KottwitzPointCount
