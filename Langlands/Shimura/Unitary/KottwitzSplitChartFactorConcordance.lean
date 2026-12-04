import Langlands.Shimura.Unitary.KottwitzSplitChartNormFibre
import Langlands.BaseChange.CyclicAlgebraFieldCoordinates
import Langlands.BaseChange.CyclicProductSphericalReduction
import Langlands.BaseChange.FundamentalLemma
import Langlands.ClassFieldTheory.Local.FiniteArtinSystemExistenceProof

/-!
# The fundamental lemma on one factor of a split chart

At a place `w` of `K` above `p`, the factor `K_w ⊗[ℚ_p] L` of the extension group of a test
datum is a cyclic `K_w`-algebra for the Frobenius of `L`. Its image in `ℚ̄_p` under
`k ⊗ l ↦ e(k) · e_L(l)` is an unramified field `L'_w`, and the twisted coordinates of
`CyclicAlgebraFieldCoordinates` identify `K_w ⊗ L` with copies of `L'_w`. The fundamental
lemma for `L'_w / K_w` then gives the concordance of tensors of spherical functions on this
factor. See the paired Markdown.
-/

noncomputable section

open NumberField IsDedekindDomain
open scoped TensorProduct WithZero Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange

section UnramifiedFields

open Langlands.Weil.Local

variable {p : ℕ} [Fact p.Prime]

/-- A `ℚ_p`-embedding of a `p`-adic field into `ℚ̄_p` computes the canonical norm. -/
theorem norm_padicAlgHom_eq (S : PadicField.{uU} p) (e : S.Carrier →ₐ[ℚ_[p]] PadicAlgCl p)
    (x : S.Carrier) : ‖e x‖ = S.canonicalNorm x := by
  rw [← PadicAlgCl.spectralNorm_eq]
  unfold PadicField.canonicalNorm spectralNorm
  rw [minpoly.algHom_eq e e.injective]

/-- `ℚ_p` itself is unramified. -/
theorem rational_canonical_ramificationIndex :
    (PadicField.rational p).canonicalTopologicalData.ramificationIndex = 1 := by
  have h := (PadicField.rational p).canonicalTopologicalData.ramificationIndex_mul_residueDegree
  change _ = Module.finrank (Padic p) (Padic p) at h
  rw [Module.finrank_self] at h
  exact Nat.eq_one_of_dvd_one ⟨_, h.symm⟩

/-- The image of a `p`-adic field in `ℚ̄_p`, as a finite intermediate field. -/
def padicImageIntermediateField (S : PadicField.{uU} p) (e : S.Carrier →ₐ[ℚ_[p]] PadicAlgCl p) :
    LocalClassField.FiniteIntermediateExtension ℚ_[p] :=
  ⟨e.fieldRange, e.equivFieldRange.toLinearEquiv.finiteDimensional⟩

/-- Absolute inertia of `ℚ_p` fixes the image in `ℚ̄_p` of an unramified `p`-adic field. -/
theorem inertia_fixes_image_of_unramified (S : PadicField.{uU} p)
    (e : S.Carrier →ₐ[ℚ_[p]] PadicAlgCl p)
    (hS : S.canonicalTopologicalData.ramificationIndex = 1)
    (γ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (hγ : γ ∈ (PadicField.rational p).absoluteInertia
      (PadicField.rational p).canonicalTopologicalData)
    (x : S.Carrier) : γ (e x) = e x := by
  let F := PadicField.rational p
  let M := padicImageIntermediateField S e
  let M' := M.asPadicField (p := p)
  let : Algebra ℚ_[p] M'.Carrier := M'.algebra
  let equiv : S.Carrier ≃ₐ[ℚ_[p]] M'.Carrier :=
    { toRingEquiv := e.equivFieldRange.toRingEquiv
      commutes' := fun y => by
        apply Subtype.ext
        change e (algebraMap ℚ_[p] S.Carrier y) = (algebraMap ℚ_[p] (PadicAlgCl p)) y
        exact e.commutes y }
  have hram : M'.canonicalTopologicalData.ramificationIndex =
      S.canonicalTopologicalData.ramificationIndex := by
    unfold PadicField.TopologicalData.ramificationIndex
    rw [← map_natCast equiv, PadicField.CanonicalTransport.ord_map S M' equiv]
  have hI : F.absoluteInertia F.canonicalTopologicalData ≤ M.field.fixingSubgroup :=
    (PadicField.absoluteInertia_le_fixingSubgroup_iff F M).mpr
      ((PadicField.absoluteInertia_le_extensionGaloisMap_range_iff_ramificationIndex_eq
        F M' (intermediateEmbedding F M)).mpr
          (by rw [hram, hS, rational_canonical_ramificationIndex]))
  exact (IntermediateField.mem_fixingSubgroup_iff M.field γ).mp (hI hγ) _
    (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)

/-- A finite intermediate field of `ℚ̄_p / ℚ_p` fixed pointwise by the absolute inertia of
`ℚ_p` is unramified. -/
theorem ramificationIndex_eq_one_of_inertia_le
    (M : LocalClassField.FiniteIntermediateExtension ℚ_[p])
    (h : (PadicField.rational p).absoluteInertia (PadicField.rational p).canonicalTopologicalData ≤
      M.field.fixingSubgroup) :
    (M.asPadicField (p := p)).canonicalTopologicalData.ramificationIndex = 1 := by
  let F := PadicField.rational p
  let M' := M.asPadicField (p := p)
  let : Algebra ℚ_[p] M'.Carrier := M'.algebra
  have h' := (PadicField.absoluteInertia_le_extensionGaloisMap_range_iff_ramificationIndex_eq
    F M' (intermediateEmbedding F M)).mp ((PadicField.absoluteInertia_le_fixingSubgroup_iff F M).mp h)
  rw [← h']
  exact rational_canonical_ramificationIndex

end UnramifiedFields

section PlaceField

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable {p : ℕ} [Fact p.Prime]

/-- The completion `K_w` at a place above `p`, as a finite extension of `ℚ_p` through the
chart's base field. -/
def splitPlaceField (w : FinitePlacesAbove K (rationalPrimePlace p)) : PadicField.{v} p := by
  let B := BaseField p
  let L := w.1.adicCompletion K
  let g : ℚ_[p] →+* B := (baseFieldEquiv p).symm.toRingEquiv.toRingHom
  let f : B →+* L := FiniteExtension.completionMap (rationalPrimePlace p) w.1
  let : Algebra ℚ_[p] B := g.toAlgebra
  let : Algebra ℚ_[p] L := (f.comp g).toAlgebra
  let : IsScalarTower ℚ_[p] B L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Module.Finite ℚ_[p] B := Module.Finite.of_surjective (Algebra.linearMap ℚ_[p] B)
    (baseFieldEquiv p).symm.surjective
  let : Module.Finite B L := FiniteExtension.local_finite (rationalPrimePlace p) w.1
  let : Module.Finite ℚ_[p] L := Module.Finite.trans B L
  exact PadicField.ofField L

/-- The chart's base field acts on the closure through `baseEmbedding`. -/
@[reducible] def splitGeometricBaseAlgebra : Algebra (BaseField p) (PadicAlgCl p) :=
  (baseEmbedding p).toRingHom.toAlgebra

attribute [local instance] splitGeometricBaseAlgebra

variable (w : FinitePlacesAbove K (rationalPrimePlace p))

/-- A homomorphism `K_w → ℚ̄_p` over the chart's base field, as a `ℚ_p`-algebra
homomorphism from `splitPlaceField w`. -/
def splitPlaceAlgHom (e : w.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p) :
    (splitPlaceField w).Carrier →ₐ[ℚ_[p]] PadicAlgCl p where
  toRingHom := e.toRingHom
  commutes' s := by
    have h := e.commutes ((baseFieldEquiv p).symm s)
    change e (FiniteExtension.completionMap (rationalPrimePlace p) w.1
      ((baseFieldEquiv p).symm s)) = _
    refine h.trans ?_
    change algebraMap ℚ_[p] (PadicAlgCl p) (baseFieldEquiv p ((baseFieldEquiv p).symm s)) = _
    rw [AlgEquiv.apply_symm_apply]

theorem splitPlaceAlgHom_apply (e : w.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p)
    (k : w.1.adicCompletion K) : splitPlaceAlgHom w e k = e k :=
  rfl

private theorem rationalPrimePlace_valuation_natCast :
    (Valued.v (p : BaseField p) : ℤᵐ⁰) = WithZero.exp (-1 : ℤ) := by
  have hp0 : (p : 𝓞 ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hspan : (rationalPrimePlace p).asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
    change (Ideal.span {(p : ℤ)}).map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm = _
    simp only [Ideal.map_span, Set.image_singleton, map_natCast]
  simpa only [map_natCast] using
    (show (Valued.v (algebraMap ℚ (BaseField p) (algebraMap (𝓞 ℚ) ℚ (p : 𝓞 ℚ))) : ℤᵐ⁰) =
        WithZero.exp (-1 : ℤ) from by
      rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self,
        RingHom.id_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
        HeightOneSpectrum.valuation_of_algebraMap]
      exact (rationalPrimePlace p).intValuation_singleton hp0 hspan)

/-- At an unramified place, `K_w` is unramified over `ℚ_p`, given an embedding in `ℚ̄_p`
detecting the integers. -/
theorem splitPlaceField_ramificationIndex (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    (e : w.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p)
    (he : ∀ x, e x ∈ geometricIntegers p ↔ x ∈ w.1.adicCompletionIntegers K) :
    (splitPlaceField w).canonicalTopologicalData.ramificationIndex = 1 := by
  let F := splitPlaceField w
  let T := F.canonicalTopologicalData
  let v : Valuation (w.1.adicCompletion K) ℤᵐ⁰ := Valued.v
  have hI (x : F.Carrier) : F.canonicalValuation x ≤ 1 ↔ v x ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, F.canonicalValuation_coe,
      ← norm_padicAlgHom_eq F (splitPlaceAlgHom w e), ← mem_geometricIntegers_iff_norm_le_one]
    exact (he x).trans (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K w.1)
  have hv : F.canonicalValuation.IsEquiv v :=
    Valuation.isEquiv_iff_val_le_one.mpr (fun {x} => hI x)
  have hdisc : T.discreteValuation = v := by
    refine discreteValuation_eq_of_vle T v (fun x y => ?_) (w.1.valuedAdicCompletion_surjective K)
    rw [F.canonicalTopologicalData_vle, ← F.canonicalValuation_coe, ← F.canonicalValuation_coe,
      NNReal.coe_le_coe]
    exact hv.le_iff_le
  change (-WithZero.log (T.discreteValuation (p : F.Carrier))).toNat = 1
  rw [hdisc]
  change (-WithZero.log (Valued.v (p : w.1.adicCompletion K) : ℤᵐ⁰)).toNat = 1
  rw [← map_natCast (FiniteExtension.completionMap (rationalPrimePlace p) w.1) p,
    FiniteExtension.valuation_completionMap, hunr w, pow_one,
    rationalPrimePlace_valuation_natCast]
  simp

end PlaceField

section Factor

open MeasureTheory Langlands.Unramified

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] extensionAlgebraInst extensionScalarTowerInst splitGeometricBaseAlgebra

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (w : FinitePlacesAbove K (rationalPrimePlace p))
  (e : w.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p)

/-- The homomorphism `K_w ⊗[ℚ_p] L → ℚ̄_p`, `k ⊗ l ↦ e(k) · e_L(l)`. -/
def factorTensorEmbedding :
    w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier →ₐ[BaseField p]
      PadicAlgCl p :=
  Algebra.TensorProduct.lift e (extensionAlgHom D) fun _ _ => Commute.all _ _

theorem factorTensorEmbedding_tmul (k : w.1.adicCompletion K) (l : D.extension.field.Carrier) :
    factorTensorEmbedding D w e (k ⊗ₜ l) = e k * D.extension.embedding l :=
  rfl

/-- The compositum in `ℚ̄_p` of the images of `K_w` and of the unramified extension. -/
def factorCompositum : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  (splitPlaceAlgHom w e).fieldRange ⊔ D.extension.embedding.fieldRange

theorem finiteDimensional_splitPlaceRange :
    FiniteDimensional ℚ_[p] (splitPlaceAlgHom w e).fieldRange :=
  (splitPlaceAlgHom w e).equivFieldRange.toLinearEquiv.finiteDimensional

theorem finiteDimensional_factorCompositum :
    FiniteDimensional ℚ_[p] (factorCompositum D w e) := by
  have := finiteDimensional_splitPlaceRange w e
  have : FiniteDimensional ℚ_[p] D.extension.embedding.fieldRange :=
    D.extension.embedding.equivFieldRange.toLinearEquiv.finiteDimensional
  exact IntermediateField.finiteDimensional_sup _ _

/-- The compositum as a `p`-adic field. -/
def factorField : PadicField.{0} p :=
  letI := finiteDimensional_factorCompositum D w e
  PadicField.ofField (factorCompositum D w e)

/-- Elements of the factor field are elements of `ℚ̄_p`. -/
def factorFieldVal : (factorField D w e).Carrier →ₐ[ℚ_[p]] PadicAlgCl p :=
  (factorCompositum D w e).val

theorem factorFieldVal_injective : Function.Injective (factorFieldVal D w e) :=
  Subtype.val_injective

theorem splitPlaceAlgHom_mem (k : w.1.adicCompletion K) :
    splitPlaceAlgHom w e k ∈ factorCompositum D w e :=
  (le_sup_left : (splitPlaceAlgHom w e).fieldRange ≤ factorCompositum D w e)
    (AlgHom.mem_fieldRange.mpr ⟨k, rfl⟩)

theorem extensionEmbedding_mem (l : D.extension.field.Carrier) :
    D.extension.embedding l ∈ factorCompositum D w e :=
  (le_sup_right : D.extension.embedding.fieldRange ≤ factorCompositum D w e)
    (AlgHom.mem_fieldRange.mpr ⟨l, rfl⟩)

theorem factorTensorEmbedding_mem
    (x : w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :
    factorTensorEmbedding D w e x ∈ factorCompositum D w e := by
  induction x using TensorProduct.inductionOn with
  | tmul k l =>
    rw [factorTensorEmbedding_tmul]
    exact mul_mem (splitPlaceAlgHom_mem D w e k) (extensionEmbedding_mem D w e l)
  | add x y hx hy =>
    rw [map_add]
    exact add_mem hx hy

/-- `K_w` acts on the factor field through `e`. -/
@[reducible] def factorFieldAlgebra :
    Algebra (splitPlaceField w).Carrier (factorField D w e).Carrier :=
  (RingHom.codRestrict (splitPlaceAlgHom w e).toRingHom (factorCompositum D w e)
    (splitPlaceAlgHom_mem D w e)).toAlgebra

attribute [local instance] factorFieldAlgebra

theorem factorFieldVal_algebraMap (k : (splitPlaceField w).Carrier) :
    factorFieldVal D w e (algebraMap (splitPlaceField w).Carrier (factorField D w e).Carrier k) =
      splitPlaceAlgHom w e k :=
  rfl

theorem factorField_isScalarTower :
    IsScalarTower ℚ_[p] (splitPlaceField w).Carrier (factorField D w e).Carrier :=
  IsScalarTower.of_algebraMap_eq fun r => factorFieldVal_injective D w e (by
    rw [factorFieldVal_algebraMap, AlgHom.commutes, AlgHom.commutes])

attribute [local instance] factorField_isScalarTower

/-- The tensor product `K_w ⊗[ℚ_p] L` as an algebra over `splitPlaceField w`. -/
@[reducible] def factorAlgebra :
    Algebra (splitPlaceField w).Carrier
      (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :=
  (Algebra.TensorProduct.leftAlgebra :
    Algebra (w.1.adicCompletion K) (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier))

attribute [local instance] factorAlgebra

/-- Frobenius on the right factor, over `splitPlaceField w`. -/
def factorFrobeniusOver :
    (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) ≃ₐ[(splitPlaceField w).Carrier]
      (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :=
  factorFrobenius D w

theorem factorFrobeniusOver_apply
    (x : w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :
    factorFrobeniusOver D w x = factorFrobenius D w x :=
  rfl

theorem isCyclicAlgebra_factorFrobeniusOver :
    IsCyclicAlgebra (factorFrobeniusOver D w) (localDegree p θ nfun * j) :=
  isCyclicAlgebra_factorFrobenius D w

/-- The surjection of `K_w ⊗[ℚ_p] L` onto the factor field, `k ⊗ l ↦ e(k) · e_L(l)`. -/
def factorProjection :
    (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) →ₐ[(splitPlaceField w).Carrier]
      (factorField D w e).Carrier where
  toRingHom := RingHom.codRestrict (factorTensorEmbedding D w e).toRingHom
    (factorCompositum D w e) (factorTensorEmbedding_mem D w e)
  commutes' k := by
    apply factorFieldVal_injective D w e
    change e k * D.extension.embedding 1 = e k
    rw [map_one, mul_one]

theorem factorFieldVal_factorProjection
    (x : w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :
    factorFieldVal D w e (factorProjection D w e x) = factorTensorEmbedding D w e x :=
  rfl

theorem factorProjection_surjective : Function.Surjective (factorProjection D w e) := by
  let S : Subalgebra ℚ_[p] (PadicAlgCl p) :=
    { carrier := Set.range (factorTensorEmbedding D w e)
      mul_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x * y, map_mul _ x y⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, map_add _ x y⟩
      algebraMap_mem' := fun r => ⟨algebraMap (BaseField p) _ ((baseFieldEquiv p).symm r), by
        rw [AlgHom.commutes]
        change algebraMap ℚ_[p] (PadicAlgCl p) (baseFieldEquiv p ((baseFieldEquiv p).symm r)) = _
        rw [AlgEquiv.apply_symm_apply]⟩ }
  have h1 : (splitPlaceAlgHom w e).fieldRange.toSubalgebra ≤ S := by
    rintro _ ⟨k, rfl⟩
    let k' : w.1.adicCompletion K := k
    refine ⟨k' ⊗ₜ 1, ?_⟩
    rw [factorTensorEmbedding_tmul D w e k' 1, map_one, mul_one]
    rfl
  have h2 : D.extension.embedding.fieldRange.toSubalgebra ≤ S := by
    rintro _ ⟨l, rfl⟩
    refine ⟨1 ⊗ₜ l, ?_⟩
    rw [factorTensorEmbedding_tmul, map_one, one_mul]
    rfl
  have := finiteDimensional_splitPlaceRange w e
  intro y
  let y' : factorCompositum D w e := y
  have hy : (y' : PadicAlgCl p) ∈
      ((splitPlaceAlgHom w e).fieldRange ⊔ D.extension.embedding.fieldRange).toSubalgebra := y'.2
  rw [IntermediateField.sup_toSubalgebra_of_left] at hy
  obtain ⟨x, hx⟩ := (sup_le h1 h2 : _ ≤ S) hy
  exact ⟨x, factorFieldVal_injective D w e hx⟩

/-- The factor field is unramified over `ℚ_p`. -/
theorem factorField_ramificationIndex (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    (he : ∀ x, e x ∈ geometricIntegers p ↔ x ∈ w.1.adicCompletionIntegers K) :
    (factorField D w e).canonicalTopologicalData.ramificationIndex = 1 := by
  let Mf : LocalClassField.FiniteIntermediateExtension ℚ_[p] :=
    ⟨factorCompositum D w e, finiteDimensional_factorCompositum D w e⟩
  have hI : (PadicField.rational p).absoluteInertia
      (PadicField.rational p).canonicalTopologicalData ≤ Mf.field.fixingSubgroup := by
    intro γ hγ
    let γ' : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p := γ
    change γ' ∈ ((splitPlaceAlgHom w e).fieldRange ⊔ D.extension.embedding.fieldRange).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_sup]
    refine ⟨(IntermediateField.mem_fixingSubgroup_iff _ γ').mpr ?_,
      (IntermediateField.mem_fixingSubgroup_iff _ γ').mpr ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact inertia_fixes_image_of_unramified (splitPlaceField w) (splitPlaceAlgHom w e)
        (splitPlaceField_ramificationIndex w hunr e he) γ hγ x
    · rintro _ ⟨x, rfl⟩
      exact inertia_fixes_image_of_unramified D.extension.field D.extension.embedding
        ((Langlands.LocalClassField.FiniteArtinSystemExistence.ramificationIndex_eq_canonical
          _ D.extension.localData).symm.trans
          D.extension.unramified) γ hγ x
  have h1 := ramificationIndex_eq_one_of_inertia_le Mf hI
  let M' := Mf.asPadicField (p := p)
  let : Algebra ℚ_[p] M'.Carrier := M'.algebra
  let equiv : (factorField D w e).Carrier ≃ₐ[ℚ_[p]] M'.Carrier :=
    { toRingEquiv := RingEquiv.refl _
      commutes' := fun _ => rfl }
  rw [← h1]
  unfold PadicField.TopologicalData.ramificationIndex
  rw [← map_natCast equiv, PadicField.CanonicalTransport.ord_map (factorField D w e) M' equiv]

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

attribute [local instance] productGeneralLinearMeasurable productGeneralLinearBorel

/-- The module topology on `K_w ⊗[ℚ_p] L` over `splitPlaceField w` with its canonical
topology. -/
@[reducible] def factorTopology :
    TopologicalSpace (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :=
  moduleTopology (splitPlaceField w).Carrier _

attribute [local instance] factorTopology

theorem factor_isModuleTopology :
    IsModuleTopology (splitPlaceField w).Carrier
      (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :=
  ⟨rfl⟩

attribute [local instance] factor_isModuleTopology

theorem factor_moduleFinite :
    Module.Finite (splitPlaceField w).Carrier
      (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :=
  (isCyclicAlgebra_factorFrobeniusOver D w).1

theorem factor_isTopologicalRing :
    IsTopologicalRing (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) := by
  have := factor_moduleFinite D w
  exact IsModuleTopology.isTopologicalRing (splitPlaceField w).Carrier _

attribute [local instance] factor_isTopologicalRing

/-- The fundamental lemma on the factor `K_w ⊗[ℚ_p] L` at a place `w` of `K` above `p`. The
twisted coordinates `c x i = ι(σ^i x)` of `CyclicAlgebraFieldCoordinates`, for the surjection
`ι` onto the factor field `L'_w`, identify `K_w ⊗ L` with `L'_w^{m+1}`; for every unramified
base change homomorphism `b` of degree `d` from `L'_w` to `K_w` and every tuple `ψ` of
spherical functions on `GL_{r+1}(L'_w)`, the tensor `⊗ ψ_i` concords with
`b(ψ_0 ⋯ ψ_m)`. -/
theorem exists_factorCoordinates_concordance (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    (he : ∀ x, e x ∈ geometricIntegers p ↔ x ∈ w.1.adicCompletionIntegers K) :
    ∃ (m d : ℕ)
      (cc : (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) ≃ₐ[(splitPlaceField w).Carrier]
        (Fin (m + 1) → (factorField D w e).Carrier))
      (τ : (factorField D w e).Carrier ≃ₐ[(splitPlaceField w).Carrier] (factorField D w e).Carrier),
      (m + 1) * d = localDegree p θ nfun * j ∧ IsCyclicAlgebra τ d ∧
      (∀ x (i : Fin (m + 1)),
        cc x i = factorProjection D w e ((factorFrobeniusOver D w ^ (i : ℕ)) x)) ∧
      (∀ x (i : Fin m), cc (factorFrobeniusOver D w x) i.castSucc = cc x i.succ) ∧
      (∀ x, cc (factorFrobeniusOver D w x) (Fin.last m) = τ (cc x 0)) ∧
      ∃ (hc : Continuous cc) (hc' : Continuous cc.symm),
        ∀ (r : ℕ) (b : SphericalHeckeAlgebra (factorField D w e) r →ₐ[ℂ]
            SphericalHeckeAlgebra (splitPlaceField w) r),
          IsUnramifiedBaseChangeHom (splitPlaceField w) (factorField D w e) d r b →
          ∀ ψ : Fin (m + 1) → SphericalHeckeAlgebra (factorField D w e) r,
            let κ := cyclicProductGLCoordinates (n := r + 1) cc hc hc'
            AreConcordant (factorFrobeniusOver D w) (localDegree p θ nfun * j)
              (sphericalHaar (splitPlaceField w) r)
              (Measure.map κ.symm
                (Measure.pi fun _ : Fin (m + 1) => sphericalHaar (factorField D w e) r))
              (fun x => ∏ i, ψ i (κ x i)) ⇑(b (List.ofFn ψ).prod) := by
  obtain ⟨m, d, cc, τ, hmd, hτ, hcoord, hshift, hwrap⟩ :=
    exists_cyclicCoordinates (isCyclicAlgebra_factorFrobeniusOver D w)
      (factorProjection_surjective D w e)
  have : IsModuleTopology (splitPlaceField w).Carrier (factorField D w e).Carrier :=
    PadicField.padicTowerModuleTopology p _ _
  have : ContinuousAdd (Fin (m + 1) → (factorField D w e).Carrier) :=
    IsModuleTopology.toContinuousAdd (splitPlaceField w).Carrier _
  have : ContinuousSMul (splitPlaceField w).Carrier (Fin (m + 1) → (factorField D w e).Carrier) :=
    IsModuleTopology.toContinuousSMul (splitPlaceField w).Carrier _
  have : ContinuousAdd (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :=
    IsModuleTopology.toContinuousAdd (splitPlaceField w).Carrier _
  have : ContinuousSMul (splitPlaceField w).Carrier
      (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :=
    IsModuleTopology.toContinuousSMul (splitPlaceField w).Carrier _
  have hc : Continuous cc := IsModuleTopology.continuous_of_linearMap cc.toLinearMap
  have hc' : Continuous cc.symm := IsModuleTopology.continuous_of_linearMap cc.symm.toLinearMap
  refine ⟨m, d, cc, τ, hmd, hτ, hcoord, hshift, hwrap, hc, hc', ?_⟩
  intro r b hb ψ
  have hσ : IsCyclicAlgebra (factorFrobeniusOver D w) ((m + 1) * d) := by
    rw [hmd]
    exact isCyclicAlgebra_factorFrobeniusOver D w
  have hram : (factorField D w e).canonicalTopologicalData.ramificationIndex =
      (splitPlaceField w).canonicalTopologicalData.ramificationIndex := by
    rw [factorField_ramificationIndex D w e hunr he, splitPlaceField_ramificationIndex w hunr e he]
  have h := cyclicProductSphericalReduction.{v, max v uU, 0} fundamentalLemma.{v, 0} p
    (splitPlaceField w) (factorField D w e)
    (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) (factorFrobeniusOver D w) τ
    m d r hσ hτ hram cc hc hc' hshift hwrap b hb ψ
  rw [hmd] at h
  exact h

end Factor

end Langlands.Shimura.KottwitzLocal
