import Langlands.Shimura.PEL.HarrisTaylorCMGeneratorDeterminant
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalDeterminantComparison

/-! # Kottwitz's determinant condition under a change of basis of the order -/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open Langlands.AbelianScheme Langlands.PrimeLocalIntegers
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.HodgeDeterminant

universe u v w w' t

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    {ι : Type w} [Fintype ι] {ι' : Type w'} [Fintype ι']
    {κ : Type t} [Fintype κ] [DecidableEq κ]

/-- **Linear substitution.** The determinant polynomial of the family of linear combinations
`f'_k = ∑_j m_{kj} f_j` is obtained from that of `f` by the substitution
`X_j ↦ ∑_k m_{kj} X_k`. -/
theorem polynomial_linearCombination (b : Module.Basis κ R M) (f : ι → Module.End R M)
    (m : ι' → ι → R) :
    polynomial b (fun k => ∑ j, m k j • f j) =
      bind₁ (fun j => ∑ k, C (m k j) * X k) (polynomial b f) :=
  polynomial_sum_smul_family b f m

/-- Changing the coefficients of a linear form. -/
theorem map_linearForm {S : Type*} [CommRing S] (g : R →+* S) (c : ι' → R) :
    MvPolynomial.map g (∑ k, C (c k) * X k) = ∑ k, C (g (c k)) * (X k : MvPolynomial ι' S) := by
  refine (map_sum (MvPolynomial.map g).toAddMonoidHom _ _).trans
    (Finset.sum_congr rfl fun k _ => ?_)
  change MvPolynomial.map g (C (c k) * X k) = _
  rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X]

end Langlands.Shimura.HodgeDeterminant

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Φ : (E →+* ℝ) → (K →+* ℂ)}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    {ι ι' : Type} [Fintype ι] [Fintype ι']

omit [IsScalarTower ℚ K A] in
/-- Kottwitz's complex determinant polynomial of rational linear combinations
`a'_k = ∑_j q_{kj} a_j` is the substitution `X_j ↦ ∑_k q_{kj} X_k` of that of `a`. -/
theorem kottwitzHodgeDeterminant_linearCombination (a : ι → A) (q : ι' → ι → ℚ) :
    D.kottwitzHodgeDeterminant C (fun k => ∑ j, q k j • a j) =
      bind₁ (fun j => ∑ k, MvPolynomial.C (q k j : ℂ) * X k)
        (D.kottwitzHodgeDeterminant C a) := by
  apply MvPolynomial.funext
  intro x
  change eval x _ = eval₂Hom (RingHom.id ℂ) x _
  rw [eval₂Hom_bind₁]
  change eval x _ = eval (fun j => eval x (∑ k, MvPolynomial.C (q k j : ℂ) * X k)) _
  rw [eval_kottwitzHodgeDeterminant, eval_kottwitzHodgeDeterminant]
  congr 2
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    TensorProduct.tmul_sum, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, mul_comm, mul_smul,
    Rat.cast_smul_eq_qsmul]

section Reflex

variable (hΦ : IsCMSection E K Φ)

/-- The reflex determinant polynomial of rational linear combinations `a'_k = ∑_j q_{kj} a_j`
is the substitution `X_j ↦ ∑_k q_{kj} X_k` of that of `a`. -/
theorem kottwitzReflexDeterminant_linearCombination (a : ι → A) (q : ι' → ι → ℚ) :
    D.kottwitzReflexDeterminant C hΦ (fun k => ∑ j, q k j • a j) =
      bind₁ (fun j => ∑ k, MvPolynomial.C (q k j : D.kottwitzCocharacterReflexField C) * X k)
        (D.kottwitzReflexDeterminant C hΦ a) := by
  symm
  apply kottwitzReflexDeterminant_unique
  rw [MvPolynomial.map_bind₁, map_kottwitzReflexDeterminant,
    kottwitzHodgeDeterminant_linearCombination]
  congr 1
  refine congrArg bind₁ (funext fun j => ?_)
  rw [HodgeDeterminant.map_linearForm]
  exact Finset.sum_congr rfl fun k _ => by rw [map_ratCast]

/-- The base-changed reflex determinant polynomial of rational linear combinations is the
corresponding linear substitution of that of the original family. -/
theorem kottwitzReflexDeterminantBaseChange_linearCombination {R : Type*} [CommRing R]
    (a : ι → A) (q : ι' → ι → ℚ) (f : D.kottwitzCocharacterReflexField C →+* R) :
    D.kottwitzReflexDeterminantBaseChange C hΦ (fun k => ∑ j, q k j • a j) f =
      bind₁ (fun j => ∑ k, MvPolynomial.C (f (q k j)) * X k)
        (D.kottwitzReflexDeterminantBaseChange C hΦ a f) := by
  unfold kottwitzReflexDeterminantBaseChange
  rw [kottwitzReflexDeterminant_linearCombination, MvPolynomial.map_bind₁]
  congr 1
  refine congrArg bind₁ (funext fun j => ?_)
  exact HodgeDeterminant.map_linearForm _ _

end Reflex

end Langlands.Shimura.CentralSimpleUnitaryData

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

open NumberField

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    {ι ι' : Type} [Fintype ι] [Fintype ι']

/-- The linear substitution `X_j ↦ ∑_k m_{kj} X_k` with `ℤ_(p)`-coefficients, over
`𝒪_K ⊗ ℤ_(p)`. -/
def substitution (m : ι' → ι → PrimeLocalIntegers p) :
    MvPolynomial ι (PrimeLocalRingOfIntegers K p) →ₐ[PrimeLocalRingOfIntegers K p]
      MvPolynomial ι' (PrimeLocalRingOfIntegers K p) :=
  bind₁ fun j => ∑ k, MvPolynomial.C
    (algebraMap (PrimeLocalIntegers p) (PrimeLocalRingOfIntegers K p) (m k j)) * X k

omit [IsTotallyComplex K] in
/-- On `ℤ_(p)`, the inclusion `𝒪_K ⊗ ℤ_(p) → K` is the inclusion through `ℚ`. -/
theorem primeLocalRingOfIntegersToField_algebraMap (r : PrimeLocalIntegers p) :
    primeLocalRingOfIntegersToField K p
        (algebraMap (PrimeLocalIntegers p) (PrimeLocalRingOfIntegers K p) r) =
      (toRat p r : K) :=
  congrArg (fun g : PrimeLocalIntegers p →+* K => g r)
    (ringHom_ext ((primeLocalRingOfIntegersToField K p).comp
      (algebraMap (PrimeLocalIntegers p) (PrimeLocalRingOfIntegers K p)))
      ((Rat.castHom K).comp (toRat p)))

/-- If a polynomial over `𝒪_K ⊗ ℤ_(p)` maps to the reflex determinant of a family `b` of the
order, then its substitution by `m` maps to the reflex determinant of the family
`b'_k = ∑_j m_{kj} b_j`. -/
theorem map_substitution {b : ι → Dat.order} {b' : ι' → Dat.order}
    (m : ι' → ι → PrimeLocalIntegers p) (hm : ∀ k, b' k = ∑ j, m k j • b j)
    {f : MvPolynomial ι (PrimeLocalRingOfIntegers K p)}
    (hf : MvPolynomial.map (primeLocalRingOfIntegersToField K p) f =
      D.kottwitzReflexDeterminantBaseChange C (isCMSection_harrisCMSection E j τ₀)
        (fun i => (b i : A)) (D.harrisReflexToCM C).toRingHom) :
    MvPolynomial.map (primeLocalRingOfIntegersToField K p) (substitution m f) =
      D.kottwitzReflexDeterminantBaseChange C (isCMSection_harrisCMSection E j τ₀)
        (fun k => (b' k : A)) (D.harrisReflexToCM C).toRingHom := by
  have hb : (fun k => (b' k : A)) = fun k => ∑ i, toRat p (m k i) • (b i : A) := by
    funext k
    rw [hm k]
    simp [Dat.coe_smul]
  rw [hb, kottwitzReflexDeterminantBaseChange_linearCombination, ← hf, substitution,
    MvPolynomial.map_bind₁]
  congr 1
  refine congrArg bind₁ (funext fun i => ?_)
  rw [HodgeDeterminant.map_linearForm]
  exact Finset.sum_congr rfl fun k _ => by
    rw [primeLocalRingOfIntegersToField_algebraMap, map_ratCast (D.harrisReflexToCM C).toRingHom]

variable {S : Scheme.{0}} (s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)))
    (B : AbelianScheme S) (i : Dat.order →ₐ[PrimeLocalIntegers p] EndP p B)

omit [NumberField K] [IsTotallyComplex K] in
/-- The `ℤ_(p)`-scalars of a scheme over `𝒪_K ⊗ ℤ_(p)`, restricted to an open, are the images
of the scalars under the sections of the structure morphism. -/
theorem restrictScalar_baseScalars (W : S.Opens) (r : PrimeLocalIntegers p) :
    Scheme.Modules.restrictScalar W (baseScalars s r) =
      (secHom s W).hom (algebraMap (PrimeLocalIntegers p) (PrimeLocalRingOfIntegers K p) r) := by
  have htop : secHom s ⊤ = (Scheme.ΓSpecIso _).inv ≫ s.appTop := by
    unfold secHom
    exact congrArg ((Scheme.ΓSpecIso _).inv ≫ ·)
      (Scheme.Hom.appLE_eq_app s (U := ⊤))
  unfold baseScalars Scheme.Modules.scalarsFromBase
  rw [← htop]
  change (secHom s ⊤ ≫ S.presheaf.map (homOfLE (le_top (a := W))).op).hom _ =
    (secHom s W).hom _
  rw [secHom_map]

/-- The action of the order on sections of `Lie(B)` is semilinear for `ℤ_(p)`-scalars. -/
theorem liePSectionOrderAction_smul {U : S.Opens} (V : Over U) (r : PrimeLocalIntegers p)
    (x : Dat.order) :
    liePSectionOrderAction p (baseScalars s) B i.toRingHom V (r • x) =
      (secHom s V.left).hom (algebraMap (PrimeLocalIntegers p) (PrimeLocalRingOfIntegers K p) r) •
        liePSectionOrderAction p (baseScalars s) B i.toRingHom V x := by
  ext z
  rw [LinearMap.smul_apply, liePSectionOrderAction_apply, liePSectionOrderAction_apply]
  change (lieMapP p (baseScalars s) (i (r • x)).asHom).app V.left z = _
  rw [map_smul]
  change (lieMapP p (baseScalars s) (r • (i x).asHom)).app V.left z = _
  rw [lieMapP_smul, Scheme.Modules.global_smul_app, restrictScalar_baseScalars]
  rfl

/-- The determinant polynomial of `Lie(B)` in the family `b'_k = ∑_j m_{kj} b_j` of the order is
the linear substitution of that in the family `b`, on every chart and every smaller open. -/
theorem liePSectionDeterminant_linearCombination {b : ι → Dat.order} {b' : ι' → Dat.order}
    (m : ι' → ι → PrimeLocalIntegers p) (hm : ∀ k, b' k = ∑ j, m k j • b j)
    {U : S.Opens} {I : Type} [Fintype I]
    (e : SheafOfModules.free (R := S.ringCatSheaf.over U) I ≅ B.Lie.over U) (V : Over U) :
    liePSectionDeterminant p (baseScalars s) B i.toRingHom e b' V =
      bind₁ (fun j => ∑ k, MvPolynomial.C ((secHom s V.left).hom
          (algebraMap (PrimeLocalIntegers p) (PrimeLocalRingOfIntegers K p) (m k j))) * X k)
        (liePSectionDeterminant p (baseScalars s) B i.toRingHom e b V) := by
  classical
  let c := Scheme.Modules.localSectionBasis e V
  have hact : (fun k => liePSectionOrderAction p (baseScalars s) B i.toRingHom V (b' k)) =
      fun k => ∑ j, (secHom s V.left).hom
        (algebraMap (PrimeLocalIntegers p) (PrimeLocalRingOfIntegers K p) (m k j)) •
          liePSectionOrderAction p (baseScalars s) B i.toRingHom V (b j) := by
    funext k
    rw [hm k]
    exact (map_sum (liePSectionOrderAction p (baseScalars s) B i.toRingHom V).toAddMonoidHom
      _ _).trans (Finset.sum_congr rfl fun j _ => liePSectionOrderAction_smul Dat s B i V (m k j) (b j))
  rw [liePSectionDeterminant_eq_basis p (baseScalars s) B i.toRingHom e _ V c,
    liePSectionDeterminant_eq_basis p (baseScalars s) B i.toRingHom e _ V c, hact,
    HodgeDeterminant.polynomial_linearCombination]

/-- Kottwitz's determinant condition on `Lie(B)` relative to a finite family `b` of the order and
a polynomial `f` over `𝒪_K ⊗ ℤ_(p)`: on every finite free chart of the Lie module and every
smaller open, `det(∑_k X_k i(b_k) ; Lie B)` is `f` mapped to the sections. -/
def DeterminantConditionWith (b : ι → Dat.order)
    (f : MvPolynomial ι (PrimeLocalRingOfIntegers K p)) : Prop :=
  ∀ (U : S.Opens) (I : Type) [Fintype I]
    (e : SheafOfModules.free (R := S.ringCatSheaf.over U) I ≅ B.Lie.over U) (V : Over U),
    liePSectionDeterminant p (baseScalars s) B i.toRingHom e b V =
      MvPolynomial.map (secHom s V.left).hom f

/-- The published determinant condition is the condition relative to the datum's basis and
determinant polynomial. -/
theorem determinantCondition_iff_with :
    Dat.DeterminantCondition s B i ↔
      DeterminantConditionWith Dat s B i (fun k => Dat.basis k) Dat.determinant :=
  Iff.rfl

variable {Dat s B i}

/-- The determinant condition relative to `b` and `f` gives the condition relative to the family
`b'_k = ∑_j m_{kj} b_j` and the substituted polynomial. -/
theorem DeterminantConditionWith.linearCombination {b : ι → Dat.order} {b' : ι' → Dat.order}
    (m : ι' → ι → PrimeLocalIntegers p) (hm : ∀ k, b' k = ∑ j, m k j • b j)
    {f : MvPolynomial ι (PrimeLocalRingOfIntegers K p)}
    (h : DeterminantConditionWith Dat s B i b f) :
    DeterminantConditionWith Dat s B i b' (substitution m f) := by
  intro U I _ e V
  rw [liePSectionDeterminant_linearCombination Dat s B i m hm e V, h U I e V, substitution,
    MvPolynomial.map_bind₁]
  congr 1
  refine congrArg bind₁ (funext fun k => ?_)
  exact (HodgeDeterminant.map_linearForm _ _).symm

variable (Dat s B i)

/-- **Change of basis in Kottwitz's determinant condition.** For any basis `b'` of the order and
any polynomial `f'` over `𝒪_K ⊗ ℤ_(p)` mapping to the reflex determinant of `b'`, the published
determinant condition is equivalent to the condition relative to `b'` and `f'`. -/
theorem determinantCondition_iff_of_basis (b' : Module.Basis ι' (PrimeLocalIntegers p) Dat.order)
    (f' : MvPolynomial ι' (PrimeLocalRingOfIntegers K p))
    (hf' : MvPolynomial.map (primeLocalRingOfIntegersToField K p) f' =
      D.kottwitzReflexDeterminantBaseChange C (isCMSection_harrisCMSection E j τ₀)
        (fun k => (b' k : A)) (D.harrisReflexToCM C).toRingHom) :
    Dat.DeterminantCondition s B i ↔ DeterminantConditionWith Dat s B i (fun k => b' k) f' := by
  have hm : ∀ k, b' k = ∑ j, Dat.basis.repr (b' k) j • Dat.basis j :=
    fun k => (Dat.basis.sum_repr (b' k)).symm
  have hm' : ∀ k, Dat.basis k = ∑ j, b'.repr (Dat.basis k) j • b' j :=
    fun k => (b'.sum_repr (Dat.basis k)).symm
  have hf : substitution (fun k j => Dat.basis.repr (b' k) j) Dat.determinant = f' := by
    apply MvPolynomial.map_injective _ (primeLocalRingOfIntegersToField_injective K p)
    rw [hf', map_substitution Dat _ hm Dat.determinant_map]
  have hf₀ : substitution (fun k j => b'.repr (Dat.basis k) j) f' = Dat.determinant :=
    (Dat.determinant_eq_iff _).2 (map_substitution Dat _ hm' hf')
  rw [determinantCondition_iff_with]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← hf]
    exact h.linearCombination _ hm
  · rw [← hf₀]
    exact h.linearCombination _ hm'

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
