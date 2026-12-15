import Langlands.Shimura.PEL.HarrisKottwitzVirtualSectionDeterminant
import Langlands.Shimura.PEL.HarrisKottwitzVirtualComponentNorm
import Langlands.Shimura.PEL.HarrisFormNorms
import Langlands.Algebra.ReducedNormFiniteChart

/-! # Section norms of elements in the Harris algebra -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [Algebra L K]
    {J F : Type} [Field J] [CharZero J] [Field F] [CharZero F]

open scoped TensorProduct
open KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified CentralSimple

local notation "RJ" => K ⊗[E] (E ⊗[ℚ] J)

variable (D) in
/-- Norm from the algebra to the chosen component, through the relative reduced norm. -/
def sectionNorm (ι : J →+* F) (α : L →+* F) : J ⊗[ℚ] A →* F :=
  (componentNorm ι α).comp
    ((harrisCenterScalarEquiv (E := E) (F := K) J).toMonoidHom.comp
      (harrisRelativeNorm D J).toMonoidHom)

variable (D) in
theorem sectionNorm_involution (ι : J →+* F) (α : L →+* F) (d : L ≃+* L)
    (hd : ∀ a, cmConjugation E K (algebraMap L K a) = algebraMap L K (d a))
    (x : J ⊗[ℚ] A) :
    sectionNorm D ι α (D.rationalInvolution.baseChange J x) =
      sectionNorm D ι (α.comp d.toRingHom) x := by
  change componentNorm ι α (harrisCenterScalarEquiv (E := E) J
    (harrisRelativeNorm D J (D.rationalInvolution.baseChange J x))) = _
  rw [harrisRelativeNorm_involution, harrisCenterScalarEquiv_conj]
  exact componentNorm_right ι α ((cmConjugation E K).restrictScalars ℚ) d hd _

variable [IsCMField L] [Algebra.IsQuadraticExtension ℚ L] (τ₀ : L →+* ℂ)
local notation "Φ" => harrisCMSection E (algebraMap L K) τ₀

variable (E) in
theorem componentNorm_harris [IsAlgClosed F] (ι : J →+* F) (θ : ℂ →+* F) (x : J ⊗[ℚ] K) :
    componentNorm ι (θ.comp τ₀) x = ∏ τ, tensorValue ι (θ.comp (Φ τ)) x := by
  let := (θ.comp τ₀).toAlgebra
  let f : (E →+* ℝ) → (K →ₐ[L] F) := fun τ =>
    ⟨θ.comp (Φ τ), fun a => congrArg θ (DFunLike.congr_fun
      (harrisCMSection_comp (E := E) (algebraMap L K) τ₀ τ) a)⟩
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    constructor
    · intro s t h
      ext a
      apply Complex.ofReal_injective
      have hs := isCMSection_harrisCMSection E (algebraMap L K) τ₀
      change (Complex.ofRealHom.comp s) a = (Complex.ofRealHom.comp t) a
      rw [← hs, ← hs]
      exact θ.injective (DFunLike.congr_fun h (algebraMap E K a))
    · rw [AlgHom.card_of_splits L K F (fun _ => IsAlgClosed.splits _),
        Fintype.card_congr (TotallyReal.realComplexEmbeddings E), NumberField.Embeddings.card]
      have h := (Module.finrank_mul_finrank ℚ E K).trans (Module.finrank_mul_finrank ℚ L K).symm
      rw [Algebra.IsQuadraticExtension.finrank_eq_two E K, Algebra.IsQuadraticExtension.finrank_eq_two ℚ L] at h
      omega
  rw [componentNorm_eq_prod]
  exact (Fintype.prod_bijective f hf _ _ fun _ => rfl).symm

variable {p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} (B : GeometricChart c θ)

local notation "Ω" => PadicAlgCl p

private theorem relativeNorm_coordinate (ι : J →+* Ω) (i : K →+* ℂ) (x : J ⊗[ℚ] A) :
    tensorValue ι (θ.comp i) (harrisCenterScalarEquiv (E := E) J (harrisRelativeNorm D J x)) =
      (B.coordinates (AlgebraInvolution.changeCoefficients ι.toRatAlgHom x) i).det := by
  let := D.finite
  let := D.simple
  let := D.central
  let w := harrisPlace p θ i
  let := (θ.comp i).toAlgebra
  let := (B.placeEmbedding i).toAlgebra
  let : IsScalarTower K (w.1.adicCompletion K) Ω :=
    IsScalarTower.of_algebraMap_eq fun k => (B.restricts i k).symm
  let ψ : RJ →ₐ[K] Ω :=
    { ((tensorValue ι (θ.comp i)).comp (harrisCenterScalarEquiv (E := E) (F := K) J).toAlgHom).toRingHom with
      commutes' := fun k => by
        change tensorValue ι (θ.comp i) (harrisCenterScalarEquiv (E := E) J
          (k ⊗ₜ[E] ((1 : E) ⊗ₜ[ℚ] (1 : J)))) = _
        rw [harrisCenterScalarEquiv_tmul, one_smul]
        change ι 1 * θ (i k) = θ (i k)
        rw [map_one, one_mul] }
  let y := UnitaryPoints.tensorEquiv E K A (E ⊗[ℚ] J)
    (harrisFixedFieldScalarEquiv (E := E) J x)
  change ψ (reducedNorm K A RJ y) = _
  rw [← reducedNorm_naturality, reducedNorm_eq_det_fintype K A (c.charts w)]
  apply congrArg Matrix.det
  unfold y
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul r a =>
    have hψ : ψ ((1 : K) ⊗ₜ[E] ((1 : E) ⊗ₜ[ℚ] r)) = ι r := by
      change tensorValue ι (θ.comp i) (harrisCenterScalarEquiv (E := E) J
        ((1 : K) ⊗ₜ[E] ((1 : E) ⊗ₜ[ℚ] r))) = _
      rw [harrisCenterScalarEquiv_tmul, one_smul]
      change ι r * θ (i 1) = ι r
      rw [map_one, map_one, mul_one]
    have h := B.extendsChart ((1 : BaseField p) ⊗ₜ[ℚ] a) i
    rw [AlgebraInvolution.changeCoefficients_tmul, map_one] at h
    change _ = (c.charts w (PlaceTensor.placeTensorEquiv (K := K) (rationalPrimePlace p) A
      ((1 : BaseField p) ⊗ₜ[ℚ] a) w)).map (B.placeEmbedding i) at h
    rw [PlaceTensor.placeTensorEquiv_tmul, map_one] at h
    simp only [harrisFixedFieldScalarEquiv, UnitaryPoints.tensorEquiv_tmul,
      Algebra.TensorProduct.map_tmul, hψ, AlgHom.id_apply, ReducedNorm.splittingMap_tmul,
      AlgebraInvolution.changeCoefficients_tmul]
    rw [show ι.toRatAlgHom r ⊗ₜ[ℚ] a = ι r • ((1 : Ω) ⊗ₜ[ℚ] a) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl,
      map_smul, Pi.smul_apply, h]
    rfl

variable {r : ℕ} (U : FrobeniusExtension.{0} p r)
private local instance (X : PadicField.{0} p) : CharZero X.Carrier :=
  Algebra.charZero_of_charZero (Padic p) X.Carrier

/-- Geometric interpretation of the section norm at the selected embedding. -/
theorem sectionNorm_eq_sectionDeterminant (δ : D.rationalInvolution.Points U.field.Carrier) :
    sectionNorm D U.embedding.toRingHom (θ.comp τ₀) δ.1.1 =
      sectionDeterminant U B Φ δ := by
  change componentNorm U.embedding.toRingHom (θ.comp τ₀) (harrisCenterScalarEquiv
    (E := E) U.field.Carrier (harrisRelativeNorm D _ δ.1.1)) = _
  rw [componentNorm_harris E]
  exact Finset.prod_congr rfl fun τ _ => relativeNorm_coordinate B _ (Φ τ) _

omit [IsScalarTower ℚ K A] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L] in
variable (D) in
theorem sectionNorm_map {G : Type} [Field G] [CharZero G] (ι : J →+* F) (α : L →+* F)
    (β : F →+* G) (x : J ⊗[ℚ] A) :
    β (sectionNorm D ι α x) = sectionNorm D (β.comp ι) (β.comp α) x :=
  componentNorm_map ι α β (harrisCenterScalarEquiv (E := E) J (harrisRelativeNorm D J x))

omit [IsScalarTower ℚ K A] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L] in
variable (D) in
theorem sectionNorm_left {I : Type} [Field I] [CharZero I] (ι : J →+* F) (α : L →+* F)
    (φ : I →+* J) (x : I ⊗[ℚ] A) :
    sectionNorm D ι α (AlgebraInvolution.changeCoefficients φ.toRatAlgHom x) =
      sectionNorm D (ι.comp φ) α x := by
  let := D.finite
  let := D.simple
  let := D.central
  let f := Algebra.TensorProduct.map (AlgHom.id E E) φ.toRatAlgHom
  let g := Algebra.TensorProduct.map (AlgHom.id K K) f
  have h : harrisRelativeNorm D J (AlgebraInvolution.changeCoefficients φ.toRatAlgHom x) =
      g (harrisRelativeNorm D I x) := by
    change Landherr.relNorm E K A (E ⊗[ℚ] J) (UnitaryPoints.tensorEquiv ℚ E A J
      (Algebra.TensorProduct.map φ.toRatAlgHom (AlgHom.id ℚ A) x)) = _
    rw [UnitaryPoints.tensorEquiv_naturality, Landherr.relNorm_naturality]
    rfl
  have hg (z : K ⊗[E] (E ⊗[ℚ] I)) :
      harrisCenterScalarEquiv (E := E) J (g z) = Algebra.TensorProduct.map φ.toRatAlgHom
        (AlgHom.id ℚ K) (harrisCenterScalarEquiv (E := E) I z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul k t =>
      induction t using TensorProduct.inductionOn with
      | tmul e r => rfl
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  change componentNorm ι α (harrisCenterScalarEquiv (E := E) J (harrisRelativeNorm D J
    (AlgebraInvolution.changeCoefficients φ.toRatAlgHom x))) = _
  rw [h, hg, componentNorm_left]
  rfl

end Langlands.Shimura.PEL.KottwitzPointCount
