import Langlands.Shimura.Unitary.PlaceTensorDecomposition
import Langlands.Global.AdelicFunctoriality.Norm
import Langlands.GaloisCohomology.Local.Arithmetic.Powers
import Langlands.Global.CompletionPadic
import Langlands.Global.Arithmetic.SUnitIdelePowerQuotient

/-! # Finitely many square classes after completing a number field extension

For an extension of number fields `K / E`, the squares have finite index in the units of
`K ⊗_E E_u` for every finite place `u` of `E`, and in the units of `K ⊗_{E,τ} ℝ` for every real
embedding `τ : E → ℝ`. Both algebras are products of completions of `K`, and the squares have
finite index in the units of each completion. -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct
open NumberField IsDedekindDomain
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.InfiniteExtension

namespace Langlands.Shimura.HarrisClozel

section Generic

/-- Finiteness of the quotient by `n`-th powers is invariant under isomorphism. -/
theorem finite_quotient_pow_of_mulEquiv {M N : Type*} [CommGroup M] [CommGroup N] (e : M ≃* N)
    (n : ℕ) [Finite (N ⧸ (powMonoidHom (α := N) n).range)] :
    Finite (M ⧸ (powMonoidHom (α := M) n).range) := by
  have he : (powMonoidHom (α := M) n).range.map e.toMonoidHom = (powMonoidHom (α := N) n).range := by
    ext y
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨e a, (map_pow e a n).symm⟩
    · rintro ⟨a, rfl⟩
      refine ⟨(e.symm a) ^ n, ⟨e.symm a, rfl⟩, ?_⟩
      change e ((e.symm a) ^ n) = a ^ n
      rw [map_pow, MulEquiv.apply_symm_apply]
  exact Finite.of_equiv _ (QuotientGroup.congr _ _ e he).symm.toEquiv

/-- In a finite product of commutative groups, the `n`-th powers have finite index if they do in
every factor. -/
theorem finite_quotient_pow_pi {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, CommGroup (M i)]
    (n : ℕ) [∀ i, Finite (M i ⧸ (powMonoidHom (α := M i) n).range)] :
    Finite ((∀ i, M i) ⧸ (powMonoidHom (α := ∀ i, M i) n).range) := by
  classical
  let f : (∀ i, M i) →* ∀ i, M i ⧸ (powMonoidHom (α := M i) n).range :=
    MonoidHom.pi fun i => (QuotientGroup.mk' _).comp (Pi.evalMonoidHom M i)
  have hker : f.ker ≤ (powMonoidHom (α := ∀ i, M i) n).range := by
    intro x hx
    have h : ∀ i, ∃ y : M i, y ^ n = x i := fun i => by
      have hi := congrFun hx i
      change (QuotientGroup.mk (x i) : M i ⧸ _) = 1 at hi
      rw [QuotientGroup.eq_one_iff] at hi
      obtain ⟨y, hy⟩ := hi
      exact ⟨y, hy⟩
    choose y hy using h
    exact ⟨y, funext hy⟩
  have hle : (powMonoidHom (α := ∀ i, M i) n).range ≤ f.ker := by
    rintro _ ⟨y, rfl⟩
    rw [MonoidHom.mem_ker]
    funext i
    change (QuotientGroup.mk ((y ^ n) i) : M i ⧸ _) = 1
    rw [QuotientGroup.eq_one_iff]
    exact ⟨y i, rfl⟩
  refine Finite.of_injective (QuotientGroup.lift _ f hle) fun a b hab => ?_
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  rw [QuotientGroup.lift_mk, QuotientGroup.lift_mk] at hab
  rw [QuotientGroup.eq]
  apply hker
  rw [MonoidHom.mem_ker, _root_.map_mul, _root_.map_inv, hab, inv_mul_cancel]

/-- Finiteness of the quotient of the units by `n`-th powers is invariant under ring
isomorphism. -/
theorem finite_quotient_pow_units_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (n : ℕ) [Finite (Sˣ ⧸ (powMonoidHom (α := Sˣ) n).range)] :
    Finite (Rˣ ⧸ (powMonoidHom (α := Rˣ) n).range) :=
  finite_quotient_pow_of_mulEquiv (Units.mapEquiv e.toMulEquiv) n

/-- In a finite product of commutative rings, the `n`-th powers of units have finite index if
they do in every factor. -/
theorem finite_quotient_pow_units_pi {ι : Type*} [Finite ι] {R : ι → Type*}
    [∀ i, CommRing (R i)] (n : ℕ) [∀ i, Finite ((R i)ˣ ⧸ (powMonoidHom (α := (R i)ˣ) n).range)] :
    Finite ((∀ i, R i)ˣ ⧸ (powMonoidHom (α := (∀ i, R i)ˣ) n).range) := by
  have := finite_quotient_pow_pi (M := fun i => (R i)ˣ) n
  exact finite_quotient_pow_of_mulEquiv MulEquiv.piUnits n

end Generic

section Places

variable {E K : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]

/-- At a finite place `w` of a number field `K`, the squares have finite index in `K_wˣ`. -/
theorem finite_quotient_sq_adicCompletion (w : HeightOneSpectrum (𝓞 K)) :
    Finite ((w.adicCompletion K)ˣ ⧸ (powMonoidHom (α := (w.adicCompletion K)ˣ) 2).range) := by
  let _ : ValuativeRel (w.adicCompletion K) :=
    (Global.CompletionPadic.topologicalData w).valuativeRel
  let _ : IsNonarchimedeanLocalField (w.adicCompletion K) :=
    (Global.CompletionPadic.topologicalData w).localField
  have : CharZero (w.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  exact GaloisCohomology.Local.finite_quotient_range_powMonoidHom (K := w.adicCompletion K)
    (Nat.cast_ne_zero.mpr two_ne_zero)

omit [NumberField K] in
/-- At an infinite place `w` of a number field `K`, the squares have finite index in `K_wˣ`. -/
theorem finite_quotient_sq_completion (w : InfinitePlace K) :
    Finite (w.Completionˣ ⧸ (powMonoidHom (α := w.Completionˣ) 2).range) := by
  have := Global.Arithmetic.SUnitIdelePowerQuotient.infinite_power_finiteIndex w 2 two_ne_zero
  exact Subgroup.finite_quotient_of_finiteIndex

/-- **Finite places.** For a finite place `u` of `E`, the squares have finite index in the units
of `K ⊗_E E_u`. -/
theorem finite_quotient_sq_tensor_adicCompletion (u : HeightOneSpectrum (𝓞 E)) :
    Finite ((K ⊗[E] u.adicCompletion E)ˣ ⧸
      (powMonoidHom (α := (K ⊗[E] u.adicCompletion E)ˣ) 2).range) := by
  have : ∀ w : Global.AdelicFunctoriality.FinitePlacesAbove K u,
      Finite ((w.1.adicCompletion K)ˣ ⧸ (powMonoidHom (α := (w.1.adicCompletion K)ˣ) 2).range) :=
    fun w => finite_quotient_sq_adicCompletion w.1
  have := finite_quotient_pow_units_pi
    (R := fun w : Global.AdelicFunctoriality.FinitePlacesAbove K u => w.1.adicCompletion K) 2
  exact finite_quotient_pow_units_of_ringEquiv (PlaceTensor.fieldTensorEquiv (K := K) u).toRingEquiv 2

omit [NumberField E] in
/-- The complex embedding `E → ℝ → ℂ` of a real embedding `τ` is real. -/
theorem isReal_ofRealHom_comp (τ : E →+* ℝ) :
    ComplexEmbedding.IsReal (Complex.ofRealHom.comp τ) :=
  ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun x => by
    rw [ComplexEmbedding.conjugate_coe_eq]
    exact Complex.conj_ofReal (τ x))

omit [NumberField E] in
/-- The infinite place of a real embedding `τ` is real. -/
theorem isReal_mk_ofRealHom_comp (τ : E →+* ℝ) :
    (InfinitePlace.mk (Complex.ofRealHom.comp τ)).IsReal := by
  rw [InfinitePlace.isReal_iff, InfinitePlace.embedding_mk_eq_of_isReal (isReal_ofRealHom_comp τ)]
  exact isReal_ofRealHom_comp τ

omit [NumberField E] in
/-- `ℝ`, an `E`-algebra through a real embedding `τ`, is the completion of `E` at the place
of `τ`. -/
def realPlaceCompletionAlgEquiv (τ : E →+* ℝ) :
    letI : Algebra E ℝ := τ.toAlgebra
    ℝ ≃ₐ[E] (InfinitePlace.mk (Complex.ofRealHom.comp τ)).Completion :=
  letI : Algebra E ℝ := τ.toAlgebra
  AlgEquiv.ofRingEquiv
    (f := (InfinitePlace.Completion.ringEquivRealOfIsReal (isReal_mk_ofRealHom_comp τ)).symm)
    fun x => by
      rw [RingEquiv.symm_apply_eq, InfinitePlace.Completion.ringEquivRealOfIsReal_apply,
        InfinitePlace.Completion.algebraMap_apply,
        InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe]
      apply Complex.ofReal_injective
      rw [InfinitePlace.embedding_of_isReal_apply,
        InfinitePlace.embedding_mk_eq_of_isReal (isReal_ofRealHom_comp τ)]
      rfl

/-- **Real places.** For a real embedding `τ` of `E`, the squares have finite index in the
units of `K ⊗_{E,τ} ℝ`. -/
theorem finite_quotient_sq_tensor_real (τ : E →+* ℝ) :
    letI : Algebra E ℝ := τ.toAlgebra
    Finite ((K ⊗[E] ℝ)ˣ ⧸ (powMonoidHom (α := (K ⊗[E] ℝ)ˣ) 2).range) := by
  let _ : Algebra E ℝ := τ.toAlgebra
  let p := InfinitePlace.mk (Complex.ofRealHom.comp τ)
  have : ∀ q : Global.AdelicFunctoriality.InfinitePlacesAbove K p,
      Finite ((q.1.Completion)ˣ ⧸ (powMonoidHom (α := (q.1.Completion)ˣ) 2).range) :=
    fun q => finite_quotient_sq_completion q.1
  have := finite_quotient_pow_units_pi
    (R := fun q : Global.AdelicFunctoriality.InfinitePlacesAbove K p => q.1.Completion) 2
  let e : K ⊗[E] ℝ ≃+* (∀ q : Global.AdelicFunctoriality.InfinitePlacesAbove K p,
      q.1.Completion) :=
    ((Algebra.TensorProduct.congr AlgEquiv.refl (realPlaceCompletionAlgEquiv τ)).trans
      (Algebra.TensorProduct.comm E K p.Completion)).toRingEquiv.trans
      (Global.AdelicFunctoriality.infiniteTensorEquiv (L := K) p).toRingEquiv
  exact finite_quotient_pow_units_of_ringEquiv e 2

end Places

end Langlands.Shimura.HarrisClozel
