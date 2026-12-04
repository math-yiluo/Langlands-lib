import Langlands.Shimura.Unitary.KottwitzSplitChartExtension
import Langlands.Shimura.Unitary.KottwitzGeometricDescent
import Langlands.BaseChange.CyclicNormLemma
import Langlands.BaseChange.CyclicAlgebraBaseChange
import Langlands.Shimura.Unitary.KottwitzSplitChartRegularParts

/-!
# Uniqueness of the twisted class in a regular norm fibre at a split chart

At a prime `p` where every place of `E` above `p` splits in `K`, the extension group of a test
datum is `Π_{w upper} GL_n(K_w ⊗[ℚ_p] L) × Lˣ`, and the Frobenius twist acts entrywise on each
factor. Each `K_w ⊗[ℚ_p] L` is a cyclic `K_w`-algebra, so the norm lemma of Henniart–Lemaire
(`cyclicNormLemma`) applies factor by factor. The module proves that at a regular semisimple
`gamma` any two elements whose norms are stably conjugate to `gamma` are twisted conjugate
(`normFibreIsTwistedClassAt_of_split`). See the paired Markdown.
-/

noncomputable section

open NumberField IsDedekindDomain
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

local instance extensionAlgebraInst (D : TestDatum.{u, v, w, uU} c θ nfun j) :
    Algebra (BaseField p) D.extension.field.Carrier :=
  D.extensionAlgebra

local instance extensionScalarTowerInst (D : TestDatum.{u, v, w, uU} c θ nfun j) :
    IsScalarTower ℚ (BaseField p) D.extension.field.Carrier :=
  D.extensionScalarTower

namespace TestDatum

variable (D : TestDatum.{u, v, w, uU} c θ nfun j)

/-- Arithmetic Frobenius as an automorphism over the chart's base field. -/
def extensionFrobeniusEquiv :
    D.extension.field.Carrier ≃ₐ[BaseField p] D.extension.field.Carrier :=
  { D.extension.frobenius.toRingEquiv with
    commutes' := fun s => D.extension.frobenius.commutes (baseFieldEquiv p s) }

@[simp] theorem extensionFrobeniusEquiv_apply (x : D.extension.field.Carrier) :
    D.extensionFrobeniusEquiv x = D.extension.frobenius x :=
  rfl

theorem algebraMap_baseField_comp :
    (algebraMap (BaseField p) D.extension.field.Carrier).comp
        (baseFieldEquiv p).symm.toRingEquiv.toRingHom =
      (RingEquiv.refl D.extension.field.Carrier).toRingHom.comp
        (algebraMap ℚ_[p] D.extension.field.Carrier) := by
  ext x
  change D.extension.baseMap ((baseFieldEquiv p).symm x) = algebraMap ℚ_[p] _ x
  simp [FrobeniusExtension.baseMap]

/-- The extension is a cyclic algebra over the chart's base field, of the degree of the
Frobenius power. -/
theorem isCyclicAlgebra_extensionFrobeniusEquiv :
    IsCyclicAlgebra D.extensionFrobeniusEquiv (localDegree p θ nfun * j) := by
  obtain ⟨hfin, hrank, hred, hord, hfix⟩ := D.extension.cyclic
  have hc := D.algebraMap_baseField_comp
  refine ⟨Module.Finite.of_equiv_equiv (baseFieldEquiv p).symm.toRingEquiv
      (RingEquiv.refl _) hc, ?_, hred, ?_, ?_⟩
  · exact (Algebra.finrank_eq_of_equiv_equiv (baseFieldEquiv p).symm.toRingEquiv
      (RingEquiv.refl _) hc).symm.trans hrank
  · let f₁ : (D.extension.field.Carrier ≃ₐ[BaseField p] D.extension.field.Carrier) →*
        (D.extension.field.Carrier ≃+* D.extension.field.Carrier) :=
      { toFun := AlgEquiv.toRingEquiv, map_one' := rfl, map_mul' := fun _ _ => rfl }
    let f₂ : (D.extension.field.Carrier ≃ₐ[ℚ_[p]] D.extension.field.Carrier) →*
        (D.extension.field.Carrier ≃+* D.extension.field.Carrier) :=
      { toFun := AlgEquiv.toRingEquiv, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have h1 := orderOf_injective f₁ AlgEquiv.toRingEquiv_injective D.extensionFrobeniusEquiv
    have h2 := orderOf_injective f₂ AlgEquiv.toRingEquiv_injective D.extension.frobenius
    have h3 : f₁ D.extensionFrobeniusEquiv = f₂ D.extension.frobenius := rfl
    rw [← h1, h3, h2]
    exact hord
  · intro x hx
    obtain ⟨y, hy⟩ := hfix x hx
    refine ⟨(baseFieldEquiv p).symm y, ?_⟩
    rw [← hy]
    exact RingHom.congr_fun hc y

/-- The ordered norm, seen through a homomorphism that intertwines the Frobenius twist
with an entrywise action, is the cyclic norm. -/
theorem map_norm_of_twist {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (τ : R ≃ₐ[k] R) {m : ℕ} (Ψ : D.ExtensionPoints →* GeneralLinear m R)
    (hΨ : ∀ δ, Ψ (D.twist δ) = entrywiseAut τ m (Ψ δ)) (δ : D.ExtensionPoints) :
    Ψ (D.norm δ) = cyclicNorm τ (localDegree p θ nfun * j) (Ψ δ) := by
  have hit : ∀ i : ℕ, Ψ (D.twist^[i] δ) = entrywiseAut (τ ^ i) m (Ψ δ) := by
    intro i
    induction i with
    | zero => rw [Function.iterate_zero, id, pow_zero, entrywiseAut_one_apply]
    | succ i ih =>
      rw [Function.iterate_succ_apply', hΨ, ih, ← entrywiseAut_mul_apply, ← pow_succ']
  unfold TestDatum.norm cyclicNorm
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  exact hit i

/-- The Frobenius twist is coefficient change along Frobenius over the chart's base field. -/
theorem twist_eq_pointsMap (δ : D.ExtensionPoints) :
    D.twist δ = σ.rationalInvolution.pointsMap (D.extensionFrobenius.restrictScalars ℚ) δ := by
  have h : D.extensionFrobenius.restrictScalars ℚ =
      D.extension.frobenius.toAlgHom.restrictScalars ℚ :=
    AlgHom.ext fun _ => rfl
  rw [h]
  rfl

/-- The multiplier as a `1 × 1` matrix. -/
def multiplierFactor : D.ExtensionPoints →* GeneralLinear 1 D.extension.field.Carrier :=
  (Units.map (Matrix.scalar (Fin 1) :
      D.extension.field.Carrier →+* Matrix (Fin 1) (Fin 1) D.extension.field.Carrier).toMonoidHom).comp
    (AlgebraInvolution.Points.multiplier σ.rationalInvolution D.extension.field.Carrier)

theorem multiplierFactor_twist (δ : D.ExtensionPoints) :
    D.multiplierFactor (D.twist δ) = entrywiseAut D.extension.frobenius 1 (D.multiplierFactor δ) := by
  apply Units.ext
  ext k l
  have hkl : k = l := Subsingleton.elim k l
  subst hkl
  simp [multiplierFactor, TestDatum.twist]

theorem det_multiplierFactor (δ : D.ExtensionPoints) :
    Matrix.GeneralLinearGroup.det (D.multiplierFactor δ) =
      AlgebraInvolution.Points.multiplier σ.rationalInvolution D.extension.field.Carrier δ := by
  apply Units.ext
  simp [multiplierFactor, Matrix.GeneralLinearGroup.val_det_apply]

end TestDatum

section Factors

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (hsplit : IsSplitAbovePrime E K p)

/-- The component of an extension point at an upper place `w`, in `GL_n(K_w ⊗[ℚ_p] L)`. -/
def upperFactor (w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w}) :
    D.ExtensionPoints →*
      GeneralLinear n (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :=
  (Units.map (Pi.evalMonoidHom
      (fun w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w} =>
        Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier))
      w)).comp
    ((MonoidHom.fst _ _).comp (extensionPointsEquiv c D.extension.field.Carrier hsplit).toMonoidHom)

theorem upperFactor_val
    (w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w})
    (δ : D.ExtensionPoints) :
    (upperFactor D hsplit w δ : Matrix (Fin n) (Fin n) _) =
      extensionChart c D.extension.field.Carrier (δ.1.1 : D.extension.field.Carrier ⊗[ℚ] A) w.1 :=
  rfl

/-- Frobenius acting on the right tensor factor of `K_w ⊗[ℚ_p] L`. -/
abbrev factorFrobenius (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) ≃ₐ[w.1.adicCompletion K]
      (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :=
  tensorFactorAut (w.1.adicCompletion K) D.extensionFrobeniusEquiv

theorem map_extensionFrobenius_eq (w : FinitePlacesAbove K (rationalPrimePlace p))
    (z : w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :
    Algebra.TensorProduct.map (AlgHom.id (BaseField p) (w.1.adicCompletion K))
        D.extensionFrobenius z = factorFrobenius D w z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem upperFactor_twist
    (w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w})
    (δ : D.ExtensionPoints) :
    upperFactor D hsplit w (D.twist δ) =
      entrywiseAut (factorFrobenius D w.1) n (upperFactor D hsplit w δ) := by
  apply Units.ext
  ext k l
  rw [entrywiseAut_apply_apply]
  change (extensionPointsEquiv c D.extension.field.Carrier hsplit (D.twist δ)).1.val w k l = _
  rw [D.twist_eq_pointsMap, extensionPointsEquiv_pointsMap_fst, Matrix.map_apply,
    map_extensionFrobenius_eq]
  rfl

/-- Two extension points with the same upper components and multiplier are equal. -/
theorem ext_of_upperFactor {δ δ' : D.ExtensionPoints}
    (h : ∀ w, upperFactor D hsplit w δ = upperFactor D hsplit w δ')
    (hm : δ.1.2 = δ'.1.2) : δ = δ' := by
  apply (extensionPointsEquiv c D.extension.field.Carrier hsplit).injective
  apply Prod.ext
  · apply Units.ext
    funext w
    exact congrArg Units.val (h w)
  · exact hm

end Factors

section Determinant

/-- The determinant of an entrywise image is the image of the determinant. -/
theorem det_entrywiseAut {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (τ : R ≃ₐ[k] R) {m : ℕ} (g : GeneralLinear m R) :
    Matrix.GeneralLinearGroup.det (entrywiseAut τ m g) =
      Units.map (τ : R →+* R).toMonoidHom (Matrix.GeneralLinearGroup.det g) := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, Units.coe_map, Matrix.GeneralLinearGroup.val_det_apply]
  exact (RingHom.map_det (τ : R →+* R) g.val).symm

/-- Conjugation does not change the characteristic polynomial after a change of
coefficients. -/
theorem charpoly_map_conj {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
    (g N : GeneralLinear m R) :
    (((g⁻¹ * N * g : GeneralLinear m R) : Matrix (Fin m) (Fin m) R).map f).charpoly =
      ((N : Matrix (Fin m) (Fin m) R).map f).charpoly := by
  refine Eq.trans ?_ (Matrix.charpoly_units_conj' (Matrix.GeneralLinearGroup.map f g)
    ((N : Matrix (Fin m) (Fin m) R).map f))
  congr 1
  change ((Matrix.GeneralLinearGroup.map f (g⁻¹ * N * g) : GeneralLinear m S) :
    Matrix (Fin m) (Fin m) S) = _
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.coe_units_inv]
  rfl

end Determinant

/-- The Frobenius on the right factor of `K_w ⊗[ℚ_p] L` makes it a cyclic `K_w`-algebra. -/
theorem isCyclicAlgebra_factorFrobenius (D : TestDatum.{u, v, w, uU} c θ nfun j)
    (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    IsCyclicAlgebra (factorFrobenius D w) (localDegree p θ nfun * j) := by
  have : CharZero (BaseField p) := algebraRat.charZero (R := BaseField p)
  exact cyclicAlgebraBaseChange (BaseField p) D.extension.field.Carrier (w.1.adicCompletion K)
    D.extensionFrobeniusEquiv _ D.isCyclicAlgebra_extensionFrobeniusEquiv

section Geometric

variable (C : GeometricChart c θ) (D : TestDatum.{u, v, w, uU} c θ nfun j)

/-- The chart's base field acts on the closure through `baseEmbedding`. -/
local instance geometricBaseAlgebra : Algebra (BaseField p) (PadicAlgCl p) :=
  (baseEmbedding p).toRingHom.toAlgebra

/-- The place embedding `ι_i : K_w → ℚ̄_p` as a homomorphism over the chart's base field. -/
def placeAlgHom (hn : 0 < n) (i : K →+* ℂ) :
    (harrisPlace p θ i).1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p :=
  { C.placeEmbedding i with commutes' := GeometricChart.placeEmbedding_completionMap C hn i }

/-- The embedding of the unramified extension as a homomorphism over the chart's base
field. -/
def extensionAlgHom : D.extension.field.Carrier →ₐ[BaseField p] PadicAlgCl p :=
  { D.extension.embedding.toRingHom with
    commutes' := fun s => D.extension.embedding.commutes (baseFieldEquiv p s) }

/-- The homomorphism `K_w ⊗[ℚ_p] L → ℚ̄_p`, `k ⊗ l ↦ ι_i(k) · e(l)`, where `w` is the place
selected by `i` and `e` the embedding of the unramified extension. -/
def placeTensorEmbedding (hn : 0 < n) (i : K →+* ℂ) :
    (harrisPlace p θ i).1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier →+*
      PadicAlgCl p :=
  (Algebra.TensorProduct.lift (placeAlgHom C hn i) (extensionAlgHom D)
    fun _ _ => Commute.all _ _).toRingHom

theorem placeTensorEmbedding_tmul (hn : 0 < n) (i : K →+* ℂ)
    (k : (harrisPlace p θ i).1.adicCompletion K) (l : D.extension.field.Carrier) :
    placeTensorEmbedding C D hn i (k ⊗ₜ l) = C.placeEmbedding i k * D.extension.embedding l :=
  rfl

theorem placeTensorEmbedding_algebraMap (hn : 0 < n) (i : K →+* ℂ)
    (k : (harrisPlace p θ i).1.adicCompletion K) :
    placeTensorEmbedding C D hn i
        (algebraMap _ ((harrisPlace p θ i).1.adicCompletion K ⊗[BaseField p]
          D.extension.field.Carrier) k) = C.placeEmbedding i k := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    placeTensorEmbedding_tmul, map_one, mul_one]

/-- The chart over the unramified extension, followed by `ι_i ⊗ e`, is the geometric chart
at `i`. -/
theorem extensionChart_map_placeTensorEmbedding (hn : 0 < n) (i : K →+* ℂ)
    (x : D.extension.field.Carrier ⊗[ℚ] A) :
    (extensionChart c D.extension.field.Carrier x (harrisPlace p θ i)).map
        (placeTensorEmbedding C D hn i) =
      C.coordinatesOver (D.extension.embedding.restrictScalars ℚ) x i := by
  induction x using TensorProduct.inductionOn with
  | tmul l a =>
    have h1 : C.coordinatesOver (D.extension.embedding.restrictScalars ℚ)
        ((1 : D.extension.field.Carrier) ⊗ₜ[ℚ] a) =
          C.coordinates (AlgebraInvolution.changeCoefficients (baseEmbedding p)
            ((1 : BaseField p) ⊗ₜ[ℚ] a)) := by
      change C.coordinates (AlgebraInvolution.changeCoefficients _ _) = _
      rw [AlgebraInvolution.changeCoefficients_tmul, AlgebraInvolution.changeCoefficients_tmul,
        map_one, map_one]
    have hx : l ⊗ₜ[ℚ] a = l • ((1 : D.extension.field.Carrier) ⊗ₜ[ℚ] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    ext k m
    rw [Matrix.map_apply, extensionChart_tmul, placeTensorEmbedding_tmul, hx,
      GeometricChart.coordinatesOver_smul, h1, Pi.smul_apply, C.extendsChart, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, mul_comm]
    rfl
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply]
    rw [Matrix.map_add _ (map_add _), hx, hy]

/-- If the norm of `δ` is geometrically conjugate to `gamma` and `γ₀ ∈ GL_n(K_w)` is
associated with the `w`-component of `δ`, then `γ₀` and the `w`-component of `gamma` have the
same characteristic polynomial. -/
theorem charpoly_eq_of_isNormAssociated (hn : 0 < n) (hsplit : IsSplitAbovePrime E K p)
    {gamma : LocalPoints σ (rationalPrimePlace p)} {δ : D.ExtensionPoints}
    (hδ : D.IsNormOf gamma δ)
    (w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w})
    {γ₀ : GeneralLinear n (w.1.1.adicCompletion K)}
    (h : IsNormAssociated (factorFrobenius D w.1) (localDegree p θ nfun * j)
      (upperFactor D hsplit w δ) γ₀) :
    (γ₀ : Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K)).charpoly =
      (chartEquiv c.charts (gamma.1.1 : BaseField p ⊗[ℚ] A) w.1).charpoly := by
  obtain ⟨w0, hw⟩ := w
  obtain ⟨i, rfl⟩ := KottwitzDual.harrisPlace_surjective p θ w0
  apply Polynomial.map_injective _ (D.geometric.placeEmbedding i).injective
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, ← pointMatrices_baseGeometricPoints D.geometric gamma i]
  obtain ⟨g, hg⟩ := hδ
  rw [← charpoly_pointMatrices_of_conj D.geometric g _ _ hg i]
  obtain ⟨g₀, hg₀⟩ := h
  have hγ : (γ₀ : Matrix (Fin n) (Fin n) _).map (D.geometric.placeEmbedding i) =
      ((Langlands.BaseChange.baseChange _ ((harrisPlace p θ i).1.adicCompletion K ⊗[BaseField p]
          D.extension.field.Carrier) n γ₀ : GeneralLinear n _) :
        Matrix (Fin n) (Fin n) _).map (placeTensorEmbedding D.geometric D hn i) := by
    ext k m
    rw [Matrix.map_apply, Matrix.map_apply, baseChange_apply_apply,
      placeTensorEmbedding_algebraMap]
  rw [hγ, ← hg₀, charpoly_map_conj,
    ← D.map_norm_of_twist _ (upperFactor D hsplit _) (upperFactor_twist D hsplit _) δ,
    upperFactor_val, extensionChart_map_placeTensorEmbedding]
  congr 1
  simp only [pointMatrices, AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply]
  rfl

end Geometric

section Main

omit [IsScalarTower E K A] in
/-- Two elements whose norms are stably conjugate to the same base point have the same
multiplier norm. -/
theorem multiplier_norm_eq_of_isNormOf (D : TestDatum.{u, v, w, uU} c θ nfun j)
    {gamma : LocalPoints σ (rationalPrimePlace p)} {δ : D.ExtensionPoints}
    (hδ : D.IsNormOf gamma δ) :
    D.extension.embedding ((D.norm δ).1.2 : D.extension.field.Carrier) =
      baseEmbedding p (gamma.1.2 : BaseField p) := by
  obtain ⟨g, hg⟩ := hδ
  have h2 : g.1.2⁻¹ * (D.extensionGeometricPoints (D.norm δ)).1.2 * g.1.2 =
      (baseGeometricPoints gamma).1.2 :=
    congrArg (fun z : GeometricPoints σ p => z.1.2) hg
  rw [mul_comm g.1.2⁻¹, mul_assoc, inv_mul_cancel, mul_one] at h2
  exact congrArg Units.val h2

/-- **Part 2 at a split prime.** At a regular semisimple element `gamma` of the group of a
split chart, any two elements of the extension group whose norms are stably conjugate to
`gamma` are Frobenius twisted conjugate. -/
theorem normFibreIsTwistedClassAt_of_split (hsplit : IsSplitAbovePrime E K p)
    (D : TestDatum.{u, v, w, uU} c θ nfun j) (gamma : LocalPoints σ (rationalPrimePlace p))
    (hreg : IsRegularSemisimple D.geometric gamma) : NormFibreIsTwistedClassAt D gamma := by
  intro δ δ' hδ hδ'
  classical
  have hfactor : ∀ w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w},
      ∃ x : GeneralLinear n (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier),
        x⁻¹ * upperFactor D hsplit w δ * entrywiseAut (factorFrobenius D w.1) n x =
          upperFactor D hsplit w δ' := by
    intro w
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have : IsEmpty (Fin n) := by
        rw [hn]
        infer_instance
      exact ⟨1, Units.ext (Matrix.ext fun k => isEmptyElim k)⟩
    have hT := isCyclicAlgebra_factorFrobenius D w.1
    obtain ⟨h1, -, h3⟩ := cyclicNormLemma (w.1.1.adicCompletion K)
      (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) (factorFrobenius D w.1)
      _ n hT
    obtain ⟨γ₀, hγ₀⟩ := h1 (upperFactor D hsplit w δ)
    obtain ⟨γ₀', hγ₀'⟩ := h1 (upperFactor D hsplit w δ')
    have e₀ := charpoly_eq_of_isNormAssociated D hn hsplit hδ w hγ₀
    have e₀' := charpoly_eq_of_isNormAssociated D hn hsplit hδ' w hγ₀'
    obtain ⟨z, hz⟩ := Langlands.TraceFormula.exists_units_conj_of_charpoly_separable
      (A := (γ₀ : Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K)))
      (B := (γ₀' : Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K)))
      (by rw [e₀, e₀']) (by rw [e₀]; exact separable_chart_of_isRegularSemisimple D.geometric hreg w.1)
    have hzz : z⁻¹ * γ₀ * z = γ₀' := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, mul_assoc, hz, ← mul_assoc, Units.inv_mul, one_mul]
    obtain ⟨g₁, hg₁⟩ := hγ₀
    obtain ⟨g₂, hg₂⟩ := hγ₀'
    refine h3 _ _ ⟨g₁ * Langlands.BaseChange.baseChange _ _ n z * g₂⁻¹, ?_⟩
    have e1 : cyclicNorm (factorFrobenius D w.1) (localDegree p θ nfun * j)
        (upperFactor D hsplit w δ) =
          g₁ * Langlands.BaseChange.baseChange _ _ n γ₀ * g₁⁻¹ := by
      rw [← hg₁]
      group
    have e2 : cyclicNorm (factorFrobenius D w.1) (localDegree p θ nfun * j)
        (upperFactor D hsplit w δ') =
          g₂ * Langlands.BaseChange.baseChange _ _ n γ₀' * g₂⁻¹ := by
      rw [← hg₂]
      group
    rw [e1, e2, ← hzz, map_mul, map_mul, map_inv]
    group
  choose x hx using hfactor
  have hnorm : D.multiplierFactor (D.norm δ) = D.multiplierFactor (D.norm δ') := by
    have hm : (D.norm δ).1.2 = (D.norm δ').1.2 :=
      Units.ext (D.extension.embedding.injective ((multiplier_norm_eq_of_isNormOf D hδ).trans
        (multiplier_norm_eq_of_isNormOf D hδ').symm))
    unfold TestDatum.multiplierFactor
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
    exact congrArg _ hm
  obtain ⟨-, -, h3⟩ := cyclicNormLemma ℚ_[p] D.extension.field.Carrier D.extension.frobenius
    (localDegree p θ nfun * j) 1 D.extension.cyclic
  obtain ⟨xμ, hxμ⟩ := h3 (D.multiplierFactor δ) (D.multiplierFactor δ') ⟨1, by
    rw [inv_one, one_mul, mul_one,
      ← D.map_norm_of_twist _ _ D.multiplierFactor_twist δ,
      ← D.map_norm_of_twist _ _ D.multiplierFactor_twist δ', hnorm]⟩
  let d := Matrix.GeneralLinearGroup.det xμ
  have hd := congrArg Matrix.GeneralLinearGroup.det hxμ
  rw [map_mul, map_mul, map_inv, D.det_multiplierFactor, D.det_multiplierFactor,
    det_entrywiseAut] at hd
  let u : (UpperExtensionMatrices E K n p D.extension.field.Carrier)ˣ :=
    { val := fun w => (x w : Matrix (Fin n) (Fin n) _)
      inv := fun w => ((x w)⁻¹ : GeneralLinear n _)
      val_inv := by
        funext w
        exact Units.mul_inv (x w)
      inv_val := by
        funext w
        exact Units.inv_mul (x w) }
  let y := (extensionPointsEquiv c D.extension.field.Carrier hsplit).symm (u, d)
  have hyw : ∀ w, upperFactor D hsplit w y = x w := by
    intro w
    apply Units.ext
    change ((extensionPointsEquiv c D.extension.field.Carrier hsplit y).1.val) w = _
    rw [MulEquiv.apply_symm_apply]
  have hy2 : y.1.2 = d := by
    have := extensionPointsEquiv_snd c D.extension.field.Carrier hsplit y
    rw [MulEquiv.apply_symm_apply] at this
    exact this.symm
  refine ⟨y, Subgroup.mem_top _, ?_⟩
  apply ext_of_upperFactor D hsplit
  · intro w
    rw [map_mul, map_mul, map_inv, upperFactor_twist, hyw]
    exact hx w
  · change y.1.2⁻¹ * δ.1.2 * (D.twist y).1.2 = δ'.1.2
    have ht : (D.twist y).1.2 =
        Units.map (D.extension.frobenius : D.extension.field.Carrier →+*
          D.extension.field.Carrier).toMonoidHom y.1.2 :=
      Units.ext rfl
    rw [ht, hy2]
    exact hd

end Main

end Langlands.Shimura.KottwitzLocal
