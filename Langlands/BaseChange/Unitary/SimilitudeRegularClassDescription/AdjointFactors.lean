import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription.Commutant
import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription.FieldFactors
import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof

/-! # The adjoint on the field factors of `M[γ]`

At a regular semisimple similitude `γ` the algebra `M[γ]` is commutative, finite over the
coefficient product `M`, and reduced, because in each coefficient field the commutant of the
matrix of `γ` is the étale algebra of its characteristic polynomial. The adjoint preserves
`M[γ]` since it carries `γ` to a scalar multiple of `γ⁻¹`, and it acts on `M` by the coefficient
conjugation. At a residue field of `M[γ]` fixed by the adjoint the coefficient field is a
quadratic factor of `M`, whose conjugation is not the identity, so the induced automorphism is
quadratic. This gives the field-factor norm formulas for the adjoint. -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura
open scoped BigOperators Matrix IsMulCommutative

namespace Langlands.BaseChange.Unitary

universe u v r

namespace UnramifiedUnitaryDatum

variable {n : ℕ} (U : UnramifiedUnitaryDatum.{u, v} n)

/-- The involution on coefficient scalar matrices is the coefficient conjugation. -/
theorem involution_scalar (m : U.Coefficients) :
    U.involution (U.matrixCoordinates (Matrix.scalar (Fin n) m)) =
      U.matrixCoordinates (Matrix.scalar (Fin n) (U.coefficientConjugation m)) := by
  funext w
  rw [U.involution_apply]
  have hdiag : U.conjugateTranspose (U.matrixCoordinates (Matrix.scalar (Fin n) m)) w =
      Matrix.scalar (Fin n) (U.coefficientConjugation m w) := by
    ext i j
    rw [U.conjugateTranspose_apply]
    change U.c w (Matrix.scalar (Fin n) m j i (U.bar w)) =
      Matrix.scalar (Fin n) (U.c w (m (U.bar w))) i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, hij, Ne.symm hij]
  have hcomp : U.matrixCoordinates (Matrix.scalar (Fin n) (U.coefficientConjugation m)) w =
      Matrix.scalar (Fin n) (U.coefficientConjugation m w) := by
    ext i j
    change Matrix.scalar (Fin n) (U.coefficientConjugation m) i j w = _
    by_cases hij : i = j
    · subst hij
      simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, hij]
  rw [hdiag, hcomp, ← (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq, mul_assoc,
    Units.mul_inv, mul_one]

/-- At an index fixed by the involution the coefficient conjugation is not the identity. -/
theorem exists_fixedConj_ne (w : U.W) (h : U.bar w = w) : ∃ b : U.B w, U.fixedConj w h b ≠ b := by
  by_contra hall
  push Not at hall
  have h2 : Module.finrank (fixedField (U.fixedConj w h)) (U.B w) = 2 := (U.unramified w h).1
  have hle : Module.finrank (fixedField (U.fixedConj w h)) (U.B w) ≤ 1 := by
    refine finrank_le_one (1 : U.B w) fun x => ⟨⟨x, hall x⟩, ?_⟩
    change x * 1 = x
    rw [mul_one]
  omega

/-- Over a prime ideal stable under an automorphism that acts on the coefficients by
the conjugation, the automorphism moves some element modulo the ideal. -/
theorem exists_sub_not_mem_of_coefficients {A : Type*} [CommRing A]
    (φ : U.Coefficients →+* A) (σ : A ≃+* A)
    (hσφ : ∀ m, σ (φ m) = φ (U.coefficientConjugation m))
    (P : Ideal A) [P.IsPrime] (hP : P.comap σ = P) :
    ∃ a : A, σ a - a ∉ P := by
  classical
  have : Fintype U.W := Fintype.ofFinite U.W
  let e (w : U.W) : U.Coefficients := Pi.single w 1
  have hsum : ∑ w, e w = 1 := Finset.univ_sum_single 1
  have hmul (v w : U.W) (hvw : v ≠ w) : e v * e w = 0 := by
    funext x
    by_cases hx : x = v
    · subst hx
      simp [e, hvw]
    · simp [e, hx]
  obtain ⟨w, hw⟩ : ∃ w, φ (e w) ∉ P := by
    by_contra hall
    push Not at hall
    apply (inferInstance : P.IsPrime).ne_top
    rw [Ideal.eq_top_iff_one, ← map_one φ, ← hsum, map_sum]
    exact Ideal.sum_mem _ fun w _ => hall w
  have hother (v : U.W) (hv : v ≠ w) : φ (e v) ∈ P := by
    have h0 : φ (e v) * φ (e w) ∈ P := by
      rw [← map_mul, hmul v w hv, map_zero]
      exact P.zero_mem
    rcases (inferInstance : P.IsPrime).mem_or_mem h0 with h | h
    · exact h
    · exact absurd h hw
  have hconj : U.coefficientConjugation (e w) = e (U.bar w) := by
    funext v
    change U.c v (Pi.single w (1 : U.B w) (U.bar v)) = Pi.single (U.bar w) (1 : U.B (U.bar w)) v
    by_cases hv : v = U.bar w
    · subst hv
      have hb : U.bar (U.bar w) = w := U.bar_involutive w
      have key : ∀ (x : U.W) (hx : x = w),
          U.c (U.bar w) (Pi.single w (1 : U.B w) (U.bar (U.bar w))) = 1 := by
        intro x hx
        rw [show (Pi.single w (1 : U.B w) (U.bar (U.bar w))) = 1 by
          have : ∀ (y : U.W) (hy : y = w), (Pi.single w (1 : U.B w) y) = 1 := by
            intro y hy
            subst hy
            simp
          exact this _ hb, map_one]
      rw [key w rfl]
      simp
    · have hne : U.bar v ≠ w := by
        intro hbv
        apply hv
        rw [← hbv, U.bar_involutive v]
      rw [Pi.single_eq_of_ne hne, map_zero, Pi.single_eq_of_ne hv]
  have hfix : U.bar w = w := by
    by_contra hne
    have h1 : σ (φ (e w)) ∈ P := by
      rw [hσφ, hconj]
      exact hother _ hne
    apply hw
    rw [← hP]
    exact h1
  obtain ⟨b, hb⟩ := U.exists_fixedConj_ne w hfix
  let m : U.Coefficients := Pi.single w b
  let d : U.Coefficients := U.coefficientConjugation m - m
  have hdw : d w ≠ 0 := by
    have hsingle : ∀ (y : U.W) (hy : y = w),
        (Pi.single w b : U.Coefficients) y = RingEquiv.cast (R := U.B) hy.symm b := by
      intro y hy
      subst hy
      simp
    change U.c w (Pi.single w b (U.bar w)) - Pi.single w b w ≠ 0
    rw [hsingle _ hfix, Pi.single_eq_same, sub_ne_zero]
    exact hb
  let d' : U.Coefficients := Pi.single w (d w)⁻¹
  have hdd : d * d' = e w := by
    funext x
    by_cases hx : x = w
    · subst hx
      simp [d', e, mul_inv_cancel₀ hdw]
    · simp [d', e, Pi.single_eq_of_ne hx]
  refine ⟨φ m, fun hmem => hw ?_⟩
  have hd : φ d ∈ P := by
    change φ (U.coefficientConjugation m - m) ∈ P
    rw [map_sub, ← hσφ]
    exact hmem
  rw [← hdd, map_mul]
  exact P.mul_mem_right _ hd

end UnramifiedUnitaryDatum

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n)

instance regularAlgebra_isMulCommutative (γ : C.G) : IsMulCommutative (C.regularAlgebra γ) :=
  Algebra.isMulCommutative_adjoin_singleton C.M _

instance regularAlgebra_finite (γ : C.G) : Module.Finite C.M (C.regularAlgebra γ) :=
  Module.IsNoetherian.finite C.M (Subalgebra.toSubmodule (C.regularAlgebra γ))

instance regularAlgebra_isArtinianRing (γ : C.G) : IsArtinianRing (C.regularAlgebra γ) :=
  IsArtinianRing.of_finite C.M _

/-- At a regular semisimple element `M[γ]` is reduced. -/
theorem regularAlgebra_isReduced {γ : C.G} (hγ : C.IsRegularSemisimple γ) :
    IsReduced (C.regularAlgebra γ) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := hx
  apply Subtype.ext
  have hxk : x.val ^ k = 0 := by
    have := congrArg Subtype.val hk
    simpa using this
  have hcomm : Commute x.val (C.linearMatrix γ).val := (C.mem_regularAlgebra_iff hγ _).1 x.2
  apply C.matrix_ext_component
  intro w
  obtain ⟨hetale, _, hinj, hrange⟩ :=
    regularMatrixCentralizerAlgebra (C.unitary.B w) n ((C.matrixUnit γ).val w) (hγ w)
  have hcw : Commute (C.componentMatrix x.val w) ((C.matrixUnit γ).val w) := by
    rw [← C.componentMatrix_linearMatrix]
    exact C.commute_iff_component.1 hcomm w
  obtain ⟨y, hy⟩ := (hrange _).2 hcw
  have : IsReduced (AdjoinRoot ((C.matrixUnit γ).val w).charpoly) :=
    Algebra.FormallyUnramified.isReduced_of_field (C.unitary.B w) _
  have hyk : y ^ k = 0 := by
    apply hinj
    rw [map_pow, hy, ← C.componentMatrix_pow, hxk, map_zero]
    ext i j
    rfl
  have hy0 : y = 0 := IsReduced.eq_zero y ⟨k, hyk⟩
  rw [← hy, hy0, map_zero]
  ext i j
  rfl

/-- The adjoint commutes with the matrix of `γ` whenever its argument does, since it
carries `γ` to a scalar multiple of `γ⁻¹`. -/
theorem commute_adjoint_of_commute {γ : C.G} {x : C.unitary.R}
    (hx : Commute x (C.matrixUnit γ).val) : Commute (C.adjoint x) (C.matrixUnit γ).val := by
  set g := (C.matrixUnit γ).val with hg
  have hsim : g * C.adjoint g = algebraMap S C.unitary.R (C.multiplier γ) :=
    (C.adjoint.mem_similitudes_iff γ.val).1 γ.property
  have hag : Commute (C.adjoint x) (C.adjoint g) := by
    have := congrArg C.adjoint hx.eq
    rw [C.adjoint.apply_mul, C.adjoint.apply_mul] at this
    exact this.symm
  have hunit : C.adjoint g * C.adjoint ((C.matrixUnit γ)⁻¹).val = 1 := by
    rw [← C.adjoint.apply_mul, Units.inv_mul, C.adjoint.apply_one]
  have hscal : Commute (C.adjoint x) (algebraMap S C.unitary.R (C.multiplier γ)) :=
    (Algebra.commutes _ _).symm
  have key : C.adjoint x * g * C.adjoint g = g * C.adjoint x * C.adjoint g := by
    rw [mul_assoc, hsim, hscal.eq, ← hsim, mul_assoc, mul_assoc, hag.eq]
  have := congrArg (· * C.adjoint ((C.matrixUnit γ)⁻¹).val) key
  simp only [mul_assoc, hunit, mul_one] at this
  exact this

theorem adjoint_mem_regularAlgebra {γ : C.G} (hγ : C.IsRegularSemisimple γ)
    (X : C.regularAlgebra γ) :
    C.unitary.matrixCoordinates.symm (C.adjoint (C.unitary.matrixCoordinates X.val)) ∈
      C.regularAlgebra γ := by
  have hX : C.InRegularAlgebra γ (C.unitary.matrixCoordinates X.val) := by
    change C.unitary.matrixCoordinates.symm (C.unitary.matrixCoordinates X.val) ∈ _
    rw [RingEquiv.symm_apply_apply]
    exact X.2
  exact (C.inRegularAlgebra_iff hγ _).2
    (C.commute_adjoint_of_commute ((C.inRegularAlgebra_iff hγ _).1 hX))

/-- The adjoint restricted to `M[γ]`, a ring automorphism since `M[γ]` is commutative. -/
def regularAdjoint {γ : C.G} (hγ : C.IsRegularSemisimple γ) :
    C.regularAlgebra γ ≃+* C.regularAlgebra γ where
  toFun X := ⟨_, C.adjoint_mem_regularAlgebra hγ X⟩
  invFun X := ⟨_, C.adjoint_mem_regularAlgebra hγ X⟩
  left_inv X := Subtype.ext (by
    change C.unitary.matrixCoordinates.symm (C.adjoint (C.unitary.matrixCoordinates
      (C.unitary.matrixCoordinates.symm (C.adjoint (C.unitary.matrixCoordinates X.val))))) = _
    rw [RingEquiv.apply_symm_apply, C.adjoint.involutive, RingEquiv.symm_apply_apply])
  right_inv X := Subtype.ext (by
    change C.unitary.matrixCoordinates.symm (C.adjoint (C.unitary.matrixCoordinates
      (C.unitary.matrixCoordinates.symm (C.adjoint (C.unitary.matrixCoordinates X.val))))) = _
    rw [RingEquiv.apply_symm_apply, C.adjoint.involutive, RingEquiv.symm_apply_apply])
  map_mul' X Y := by
    rw [mul_comm (⟨_, C.adjoint_mem_regularAlgebra hγ X⟩ : C.regularAlgebra γ)]
    apply Subtype.ext
    change C.unitary.matrixCoordinates.symm (C.adjoint (C.unitary.matrixCoordinates
      (X.val * Y.val))) = C.unitary.matrixCoordinates.symm (C.adjoint
        (C.unitary.matrixCoordinates Y.val)) * C.unitary.matrixCoordinates.symm (C.adjoint
          (C.unitary.matrixCoordinates X.val))
    rw [map_mul, C.adjoint.apply_mul, map_mul]
  map_add' X Y := by
    apply Subtype.ext
    change C.unitary.matrixCoordinates.symm (C.adjoint (C.unitary.matrixCoordinates
      (X.val + Y.val))) = C.unitary.matrixCoordinates.symm (C.adjoint
        (C.unitary.matrixCoordinates X.val)) + C.unitary.matrixCoordinates.symm (C.adjoint
          (C.unitary.matrixCoordinates Y.val))
    rw [map_add, C.adjoint.apply_add, map_add]

theorem regularAdjoint_val {γ : C.G} (hγ : C.IsRegularSemisimple γ) (X : C.regularAlgebra γ) :
    C.unitary.matrixCoordinates (C.regularAdjoint hγ X).val =
      C.adjoint (C.unitary.matrixCoordinates X.val) :=
  RingEquiv.apply_symm_apply _ _

theorem regularAdjoint_involutive {γ : C.G} (hγ : C.IsRegularSemisimple γ)
    (X : C.regularAlgebra γ) : C.regularAdjoint hγ (C.regularAdjoint hγ X) = X :=
  (C.regularAdjoint hγ).symm_apply_apply X

theorem regularAdjoint_algebraMap {γ : C.G} (hγ : C.IsRegularSemisimple γ) (m : C.M) :
    C.regularAdjoint hγ (algebraMap C.M (C.regularAlgebra γ) m) =
      algebraMap C.M (C.regularAlgebra γ) (C.unitary.coefficientConjugation m) := by
  apply Subtype.ext
  change C.unitary.matrixCoordinates.symm (C.unitary.involution
      (C.unitary.matrixCoordinates (Matrix.scalar (Fin n) m))) =
    Matrix.scalar (Fin n) (C.unitary.coefficientConjugation m)
  rw [C.unitary.involution_scalar, RingEquiv.symm_apply_apply]

theorem regularAlgebra_residue_charZero {γ : C.G} (P : Ideal (C.regularAlgebra γ)) [P.IsMaximal] :
    CharZero (C.regularAlgebra γ ⧸ P) := by
  refine charZero_of_inj_zero fun k hk => ?_
  by_contra hne
  have hunitM : IsUnit (k : C.M) := by
    rw [Pi.isUnit_iff]
    intro w
    exact isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hne)
  have hunit : IsUnit (Ideal.Quotient.mk P (algebraMap C.M (C.regularAlgebra γ) (k : C.M))) :=
    (hunitM.map _).map _
  rw [map_natCast, map_natCast, hk] at hunit
  have : Nontrivial (C.regularAlgebra γ ⧸ P) :=
    Ideal.Quotient.nontrivial_iff.2 (Ideal.IsMaximal.ne_top inferInstance)
  exact not_isUnit_zero hunit

/-- The adjoint satisfies the field-factor norm formulas in the residue-field coordinates
of `M[γ]`. -/
theorem adjointNormsOnFactors_ofArtinian {γ : C.G} (hγ : C.IsRegularSemisimple γ)
    [IsReduced (C.regularAlgebra γ)] :
    C.AdjointNormsOnFactors γ (RegularFieldFactors.ofArtinian (C.regularAlgebra γ)) := by
  let σ := C.regularAdjoint hγ
  have hσ : ∀ x, σ (σ x) = x := C.regularAdjoint_involutive hγ
  refine ⟨RegularFieldFactors.factorAction σ, RegularFieldFactors.factorIndex_involutive σ hσ,
    ?_, ?_, ?_, ?_⟩
  · intro x
    rw [RegularFieldFactors.factorAction_symm_apply]
    exact (C.regularAdjoint_val hγ x).symm
  · intro x
    have hfun : (fun i => (RegularFieldFactors.factorAction σ).apply
        ((RegularFieldFactors.ofArtinian (C.regularAlgebra γ)).coordinates x) i *
          (RegularFieldFactors.ofArtinian (C.regularAlgebra γ)).coordinates x i) =
        (RegularFieldFactors.ofArtinian (C.regularAlgebra γ)).coordinates (σ x * x) := by
      rw [map_mul, ← RegularFieldFactors.factorAction_apply_coordinates]
      rfl
    rw [hfun, RingEquiv.symm_apply_apply, Subalgebra.coe_mul, map_mul]
    rw [C.regularAdjoint_val hγ x]
  · intro i h
    have : CharZero ((RegularFieldFactors.ofArtinian (C.regularAlgebra γ)).fieldAt i) :=
      C.regularAlgebra_residue_charZero _
    refine RegularFieldFactors.fixedFactor_quadratic σ hσ i h ?_
    have hP : ((RegularFieldFactors.maximalEnum (C.regularAlgebra γ) i).asIdeal).comap σ =
        (RegularFieldFactors.maximalEnum (C.regularAlgebra γ) i).asIdeal := by
      rw [← RegularFieldFactors.maximalEnum_factorIndex]
      exact congrArg (fun j => (RegularFieldFactors.maximalEnum (C.regularAlgebra γ) j).asIdeal) h
    exact C.unitary.exists_sub_not_mem_of_coefficients
      (algebraMap C.M (C.regularAlgebra γ)) σ (C.regularAdjoint_algebraMap hγ) _ hP
  · intro i hne y
    exact RegularFieldFactors.exchangedFactor_norm σ hσ i hne y

/-- Clause (c) of the regular class description in a similitude model. -/
theorem exists_adjointNormsOnFactors {γ : C.G} (hγ : C.IsRegularSemisimple γ) :
    ∃ E, C.AdjointNormsOnFactors γ E := by
  have := C.regularAlgebra_isReduced hγ
  exact ⟨_, C.adjointNormsOnFactors_ofArtinian hγ⟩

end SimilitudeModel

end Langlands.BaseChange.Unitary
