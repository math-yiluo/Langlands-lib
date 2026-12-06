import Langlands.Shimura.Unitary.KottwitzIwasawaDescent
import Langlands.Shimura.Unitary.KottwitzSplitChartFactorConcordance

/-! # The unramified fields of the labelled geometric coordinates -/

noncomputable section

open NumberField IsDedekindDomain Langlands Langlands.Global.AdelicFunctoriality
open scoped Classical TensorProduct NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual GeometricChart

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}

local notation "Ω" => PadicAlgCl p
local notation "Γ" => (Ω ≃ₐ[ℚ_[p]] Ω)
local notation "π" => galoisCMEmbeddingPerm (θ := θ)
local notation "ι" => (K →+* ℂ)
local notation "bar" => ComplexEmbedding.conjugate

variable {S : Type uS} [Field S] [Algebra ℚ_[p] S]

attribute [local instance] splitGeometricBaseAlgebra

/-- The compositum of the coefficient field and the completion selected by a label. -/
def iwasawaLabelField (C : GeometricChart c θ) (hn : 0 < n) (e : S →ₐ[ℚ_[p]] Ω)
    (i : ι) : IntermediateField ℚ_[p] Ω :=
  e.fieldRange ⊔ (splitPlaceAlgHom (harrisPlace p θ i) (placeAlgHom C hn i)).fieldRange

theorem mem_iwasawaLabelField_coeff (C : GeometricChart c θ) (hn : 0 < n)
    (e : S →ₐ[ℚ_[p]] Ω) (i : ι) (s : S) :
    e s ∈ iwasawaLabelField C hn e i :=
  (show e.fieldRange ≤ iwasawaLabelField C hn e i from le_sup_left)
    (AlgHom.mem_fieldRange.mpr ⟨s, rfl⟩)

theorem mem_iwasawaLabelField_place (C : GeometricChart c θ) (hn : 0 < n)
    (e : S →ₐ[ℚ_[p]] Ω) (i : ι) (x : (harrisPlace p θ i).1.adicCompletion K) :
    C.placeEmbedding i x ∈ iwasawaLabelField C hn e i :=
  (show (splitPlaceAlgHom (harrisPlace p θ i) (placeAlgHom C hn i)).fieldRange ≤
      iwasawaLabelField C hn e i from le_sup_right)
    (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)

theorem iwasawaLabelField_finite (C : GeometricChart c θ) (hn : 0 < n)
    (e : S →ₐ[ℚ_[p]] Ω) [FiniteDimensional ℚ_[p] S] (i : ι) :
    FiniteDimensional ℚ_[p] (iwasawaLabelField C hn e i) := by
  have : FiniteDimensional ℚ_[p] e.fieldRange := e.equivFieldRange.toLinearEquiv.finiteDimensional
  have := finiteDimensional_splitPlaceRange (harrisPlace p θ i) (placeAlgHom C hn i)
  exact IntermediateField.finiteDimensional_sup _ _

private theorem fixes_placeEmbedding_of_fixes_label (C : GeometricChart c θ) (hn : 0 < n)
    (γ : Γ) (i : ι) (hi : π γ i = i)
    (x : (harrisPlace p θ i).1.adicCompletion K) : γ (C.placeEmbedding i x) = C.placeEmbedding i x := by
  let w := harrisPlace p θ i
  have hbase (s : BaseField p) :
      γ (C.placeEmbedding i (FiniteExtension.completionMap (rationalPrimePlace p) w.1 s)) =
        C.placeEmbedding i (FiniteExtension.completionMap (rationalPrimePlace p) w.1 s) := by
    rw [C.placeEmbedding_completionMap hn]
    exact γ.commutes (baseFieldEquiv p s)
  have hK (k : K) :
      γ (C.placeEmbedding i (algebraMap K _ k)) = C.placeEmbedding i (algebraMap K _ k) := by
    rw [C.restricts, ← theta_galoisCMEmbeddingPerm_apply, hi]
  obtain ⟨t, ht⟩ := finiteTensorMap_surjective (L := K) (rationalPrimePlace p) (Pi.single w x)
  have hx : finiteTensorMap (rationalPrimePlace p) t w = x := by rw [ht, Pi.single_eq_same]
  rw [← hx]
  clear ht hx
  induction t using TensorProduct.inductionOn with
  | tmul s k =>
    have hKw (k : K) :
        γ (C.placeEmbedding i (algebraMap K (w.1.adicCompletion K) k)) =
          C.placeEmbedding i (algebraMap K (w.1.adicCompletion K) k) := hK k
    simp only [finiteTensorMap_tmul, map_mul, hbase, hKw]
  | add y z hy hz => simp only [map_add, Pi.add_apply, hy, hz]

/-- Fixing the labelled field is equivalent to fixing the coefficients and that label. -/
theorem mem_iwasawaLabelField_fixingSubgroup_iff (C : GeometricChart c θ) (hn : 0 < n)
    (e : S →ₐ[ℚ_[p]] Ω) (i : ι) (γ : Γ) :
    γ ∈ (iwasawaLabelField C hn e i).fixingSubgroup ↔
      (∀ s, γ (e s) = e s) ∧ π γ i = i := by
  constructor
  · intro h
    have hfix := (IntermediateField.mem_fixingSubgroup_iff _ _).mp h
    refine ⟨fun s => hfix _ (mem_iwasawaLabelField_coeff C hn e i s), ?_⟩
    ext k
    apply θ.injective
    change θ (π γ i k) = θ (i k)
    rw [theta_galoisCMEmbeddingPerm_apply, ← C.restricts]
    exact hfix _ (mem_iwasawaLabelField_place C hn e i _)
  · rintro ⟨he, hi⟩
    unfold iwasawaLabelField
    rw [IntermediateField.fixingSubgroup_sup]
    refine ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).mpr ?_,
      (IntermediateField.mem_fixingSubgroup_iff _ _).mpr ?_⟩
    · rintro _ ⟨s, rfl⟩
      exact he s
    · rintro _ ⟨x, rfl⟩
      exact fixes_placeEmbedding_of_fixes_label C hn γ i hi x

include E in
omit [NumberField E] in
theorem galoisCMEmbeddingPerm_conjugate (γ : Γ) (i : ι) :
    π γ (bar i) = bar (π γ i) := by
  ext k
  apply θ.injective
  change θ (π γ (bar i) k) = θ (bar (π γ i) k)
  rw [theta_galoisCMEmbeddingPerm_apply, conjugate_apply (E := E), conjugate_apply (E := E),
    theta_galoisCMEmbeddingPerm_apply]

private theorem iwasawaLabelField_stable_of_conjugate (C : GeometricChart c θ) (hn : 0 < n)
    (e : S →ₐ[ℚ_[p]] Ω) (i : ι) (γ : Γ)
    (he : ∀ s : S, γ (e s) = e s) (hi : π γ i = bar i) {x : Ω}
    (hx : x ∈ iwasawaLabelField C hn e i) :
    γ x ∈ iwasawaLabelField C hn e i := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (iwasawaLabelField C hn e i),
    IntermediateField.mem_fixedField_iff]
  intro δ hδ
  obtain ⟨hδe, hδi⟩ := (mem_iwasawaLabelField_fixingSubgroup_iff C hn e i δ).mp hδ
  have h : γ⁻¹ * δ * γ ∈ (iwasawaLabelField C hn e i).fixingSubgroup := by
    apply (mem_iwasawaLabelField_fixingSubgroup_iff C hn e i _).mpr
    constructor
    · intro s
      simp only [AlgEquiv.mul_apply, he, hδe]
      change γ.symm (e s) = e s
      exact (congrArg γ.symm (he s)).symm.trans (γ.symm_apply_apply (e s))
    · rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hi,
        galoisCMEmbeddingPerm_conjugate (E := E), hδi, ← hi, map_inv]
      exact Equiv.symm_apply_apply (π γ) i
  have hfix := (IntermediateField.mem_fixingSubgroup_iff _ _).mp h x hx
  change γ.symm (δ (γ x)) = x at hfix
  exact γ.symm.injective (hfix.trans (γ.symm_apply_apply x).symm)

/-- On a label whose conjugate belongs to its coefficient-field orbit, a
transport to the conjugate label restricts to an involution of the labelled field. -/
def iwasawaLabelConjugation (C : GeometricChart c θ) (hn : 0 < n) (e : S →ₐ[ℚ_[p]] Ω)
    (i : ι) (γ : Γ) (he : ∀ s : S, γ (e s) = e s) (hi : π γ i = bar i) :
    iwasawaLabelField C hn e i →+* iwasawaLabelField C hn e i := by
  let F := iwasawaLabelField C hn e i
  exact (γ.toRingHom.comp F.val.toRingHom).codRestrict F.toSubring fun x =>
    iwasawaLabelField_stable_of_conjugate C hn e i γ he hi x.property

theorem iwasawaLabelConjugation_apply (C : GeometricChart c θ) (hn : 0 < n)
    (e : S →ₐ[ℚ_[p]] Ω) (i : ι) (γ : Γ) (he : ∀ s : S, γ (e s) = e s)
    (hi : π γ i = bar i) (x : iwasawaLabelField C hn e i) :
    ((iwasawaLabelConjugation C hn e i γ he hi x : iwasawaLabelField C hn e i) : Ω) =
      γ x := rfl

theorem iwasawaLabelConjugation_involutive (C : GeometricChart c θ) (hn : 0 < n)
    (e : S →ₐ[ℚ_[p]] Ω) (i : ι) (γ : Γ) (he : ∀ s : S, γ (e s) = e s)
    (hi : π γ i = bar i) : Function.Involutive (iwasawaLabelConjugation C hn e i γ he hi) := by
  have h : γ * γ ∈ (iwasawaLabelField C hn e i).fixingSubgroup := by
    apply (mem_iwasawaLabelField_fixingSubgroup_iff C hn e i _).mpr
    refine ⟨fun s => by rw [AlgEquiv.mul_apply, he, he], ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, hi, galoisCMEmbeddingPerm_conjugate (E := E), hi]
    exact ComplexEmbedding.involutive_conjugate K i
  intro x
  apply Subtype.ext
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp h x x.property

section Coordinates

variable [Algebra ℚ S] [IsScalarTower ℚ ℚ_[p] S]

theorem coordinatesOver_mem_iwasawaLabelField (C : GeometricChart c θ) (hn : 0 < n)
    (e : S →ₐ[ℚ_[p]] Ω) (x : S ⊗[ℚ] A) (i : ι) (a b : Fin n) :
    C.coordinatesOver (e.restrictScalars ℚ) x i a b ∈ iwasawaLabelField C hn e i := by
  induction x using TensorProduct.inductionOn with
  | tmul s x =>
    have hbase : C.coordinatesOver (e.restrictScalars ℚ) ((1 : S) ⊗ₜ[ℚ] x) i a b =
        C.placeEmbedding i (chartEquiv c.charts ((1 : BaseField p) ⊗ₜ[ℚ] x)
          (harrisPlace p θ i) a b) := by
      have h := congrArg (fun M => M a b) (C.extendsChart ((1 : BaseField p) ⊗ₜ[ℚ] x) i)
      simp only [AlgebraInvolution.changeCoefficients_tmul, map_one, Matrix.map_apply] at h
      change C.coordinates (AlgebraInvolution.changeCoefficients (e.restrictScalars ℚ) _) i a b = _
      rw [AlgebraInvolution.changeCoefficients_tmul, map_one]
      exact h
    rw [show s ⊗ₜ[ℚ] x = s • ((1 : S) ⊗ₜ[ℚ] x) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    rw [coordinatesOver_smul, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, hbase]
    exact (iwasawaLabelField C hn e i).mul_mem (mem_iwasawaLabelField_coeff C hn e i s)
      (mem_iwasawaLabelField_place C hn e i _)
  | add x y hx hy =>
    rw [map_add, Pi.add_apply, Matrix.add_apply]
    exact (iwasawaLabelField C hn e i).add_mem hx hy

end Coordinates

section Orders

open Langlands.Weil.Local

/-- At an unramified prime, absolute inertia fixes the labelled compositum. -/
theorem inertia_le_iwasawaLabelField_fixingSubgroup
    (C : GeometricChart c θ) (hn : 0 < n) (e : S →ₐ[ℚ_[p]] Ω)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    (he : ∀ (γ : Γ), γ ∈ (PadicField.rational p).absoluteInertia
        (PadicField.rational p).canonicalTopologicalData → ∀ s, γ (e s) = e s)
    (i : ι) :
    (PadicField.rational p).absoluteInertia (PadicField.rational p).canonicalTopologicalData ≤
      (iwasawaLabelField C hn e i).fixingSubgroup := by
  intro γ hγ
  change (γ : Γ) ∈ (iwasawaLabelField C hn e i).fixingSubgroup
  unfold iwasawaLabelField
  rw [IntermediateField.fixingSubgroup_sup]
  refine ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).mpr ?_,
    (IntermediateField.mem_fixingSubgroup_iff _ _).mpr ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact he γ hγ s
  · rintro _ ⟨x, rfl⟩
    exact inertia_fixes_image_of_unramified _ _
      (splitPlaceField_ramificationIndex _ hunr (placeAlgHom C hn i) (C.integers i)) γ hγ x

private theorem exists_prime_zpow_norm (D : PadicField.{uS} p)
    (f : D.Carrier →ₐ[ℚ_[p]] Ω)
    (hD : D.canonicalTopologicalData.ramificationIndex = 1) {x : D.Carrier} (hx : x ≠ 0) :
    ∃ a : ℤ, ‖f x‖ = ‖(p : Ω)‖ ^ a := by
  let : CharZero D.Carrier := Algebra.charZero_of_charZero (Padic p) D.Carrier
  let T := D.canonicalTopologicalData
  refine ⟨T.ord x, ?_⟩
  let y : D.Carrier := (p : D.Carrier) ^ T.ord x
  have hy : y ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hord : T.ord y = T.ord x := by
    change T.ord ((p : D.Carrier) ^ T.ord x) = _
    rw [T.ord_zpow, ← T.ramificationIndex_cast, show T.ramificationIndex = 1 from hD]
    simp
  have hAbs : T.normalizedAbs x = T.normalizedAbs y := by
    rw [T.normalizedAbs_of_ne_zero hx, T.normalizedAbs_of_ne_zero hy, hord]
  simp only [T.normalizedAbs_eq_canonicalNorm_pow_ef, ← norm_padicAlgHom_eq D f] at hAbs
  have hnorm := (pow_left_inj₀ (norm_nonneg (f x)) (norm_nonneg (f y))
    (Nat.mul_ne_zero T.ramificationIndex_pos.ne' T.residueDegree_pos.ne')).mp hAbs
  simpa only [y, map_zpow₀, map_natCast, norm_zpow] using hnorm

/-- Nonzero elements of a labelled compositum have norms that are integral
powers of the norm of the rational prime. -/
theorem exists_prime_zpow_norm_of_mem_iwasawaLabelField
    (C : GeometricChart c θ) (hn : 0 < n) (e : S →ₐ[ℚ_[p]] Ω) [FiniteDimensional ℚ_[p] S]
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    (he : ∀ (γ : Γ), γ ∈ (PadicField.rational p).absoluteInertia
        (PadicField.rational p).canonicalTopologicalData → ∀ s, γ (e s) = e s)
    (i : ι) {x : Ω} (hx : x ∈ iwasawaLabelField C hn e i) (hx₀ : x ≠ 0) :
    ∃ a : ℤ, ‖x‖ = ‖(p : Ω)‖ ^ a := by
  let M : LocalClassField.FiniteIntermediateExtension ℚ_[p] :=
    ⟨iwasawaLabelField C hn e i, iwasawaLabelField_finite C hn e i⟩
  have h := ramificationIndex_eq_one_of_inertia_le M
    (inertia_le_iwasawaLabelField_fixingSubgroup C hn e hunr he i)
  let D := M.asPadicField (p := p)
  let inclusion : D.Carrier →+* Ω := M.field.val.toRingHom
  let : Algebra ℚ_[p] D.Carrier := D.algebra
  let f : D.Carrier →ₐ[ℚ_[p]] Ω :=
    { toRingHom := inclusion
      commutes' := fun _ => rfl }
  exact exists_prime_zpow_norm D f h
    (x := ⟨x, hx⟩) (fun hz => hx₀ (congrArg Subtype.val hz))

end Orders

end Langlands.Shimura.KottwitzLocal
