import Langlands.Shimura.Unitary.KottwitzSatakeCartanFixedField
import Langlands.Shimura.Unitary.KottwitzSatakeCartanDatum
import Langlands.Shimura.Unitary.KottwitzSplitChartExtensionLevel

/-! # Cartan diagonalization over the embedded extension field -/

noncomputable section

open NumberField Matrix
open scoped Classical

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified GeometricChart AntidiagonalCartan

variable {p n : ℕ} [Fact p.Prime]
variable {K : Type v} [Field K] [NumberField K] [IsTotallyComplex K]
variable {S : Type uS} [Field S] [Algebra ℚ_[p] S]

local notation "F" => PadicAlgCl p
local notation "bar" => ComplexEmbedding.conjugate
local notation "integralGL" => Langlands.GeneralLinearGroup.integralSubgroup (Fin n)

variable {θ : ℂ →+* PadicAlgCl p} {e : S →ₐ[ℚ_[p]] PadicAlgCl p}

local notation "perm" => galoisCMEmbeddingPerm (K := K) (θ := θ)

private def inLabelOrbit (θ : ℂ →+* F) (e : S →ₐ[ℚ_[p]] F) (i j : K →+* ℂ) : Prop :=
  ∃ γ ∈ e.fieldRange.fixingSubgroup, galoisCMEmbeddingPerm (θ := θ) γ i = j

local notation "orbit" => inLabelOrbit θ e

private theorem inLabelOrbit_perm_iff {γ : F ≃ₐ[ℚ_[p]] F}
    (hγ : γ ∈ e.fieldRange.fixingSubgroup) (i j : K →+* ℂ) :
    orbit i (perm γ j) ↔ orbit i j := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨γ⁻¹ * δ, mul_mem (inv_mem hγ) hδ, ?_⟩
    rw [map_mul, map_inv]
    change (perm γ).symm (perm δ i) = j
    rw [h, Equiv.symm_apply_apply]
  · rintro ⟨δ, hδ, h⟩
    refine ⟨γ * δ, mul_mem hγ hδ, ?_⟩
    rw [map_mul]
    change perm γ (perm δ i) = perm γ j
    rw [h]

private def transportLabel {i j : K →+* ℂ} (h : orbit i j) (U : GL (Fin n) F) : GL (Fin n) F :=
  GeneralLinearGroup.map (Classical.choose h).toRingHom U

private theorem transportLabel_eq {i j : K →+* ℂ} {U : GL (Fin n) F}
    (hU : IsCompatibleAtLabel θ e i U) (h : orbit i j) {γ : F ≃ₐ[ℚ_[p]] F}
    (hγ : γ ∈ e.fieldRange.fixingSubgroup) (hγj : perm γ i = j) :
    transportLabel h U = GeneralLinearGroup.map γ.toRingHom U :=
  map_gl_eq_of_same_label hU.1 (Classical.choose_spec h).1 hγ
    ((Classical.choose_spec h).2.trans hγj.symm)

private theorem transportLabel_perm {i j : K →+* ℂ} {U : GL (Fin n) F}
    (hU : IsCompatibleAtLabel θ e i U) {γ : F ≃ₐ[ℚ_[p]] F}
    (hγ : γ ∈ e.fieldRange.fixingSubgroup) (h : orbit i j) (h' : orbit i (perm γ j)) :
    transportLabel h' U = GeneralLinearGroup.map γ.toRingHom (transportLabel h U) := by
  obtain ⟨hδ, hδj⟩ := Classical.choose_spec h
  have hγδ : perm (γ * Classical.choose h) i = perm γ j := by
    rw [map_mul]
    change perm γ (perm (Classical.choose h) i) = perm γ j
    rw [hδj]
  rw [transportLabel_eq hU h' (mul_mem hγ hδ) hγδ]
  rfl

private theorem transportLabel_integral {i j : K →+* ℂ} (h : orbit i j)
    {U : GL (Fin n) F} (hU : U ∈ integralGL (geometricIntegers p)) :
    transportLabel h U ∈ integralGL (geometricIntegers p) := by
  refine ⟨fun a b => (algEquiv_mem_geometricIntegers_iff _ _).mpr (hU.1 a b), fun a b => ?_⟩
  change ((GeneralLinearGroup.map (Classical.choose h).toRingHom U)⁻¹).val a b ∈ geometricIntegers p
  rw [← map_inv]
  exact (algEquiv_mem_geometricIntegers_iff _ _).mpr (hU.2 a b)

private def orbitDiagonalizer (i : K →+* ℂ) (U : GL (Fin n) F) (j : K →+* ℂ) : GL (Fin n) F :=
  if h : orbit i j then transportLabel h U
  else if h' : orbit i (bar j) then antidiagonalInverseTranspose (transportLabel h' U)
  else 1

private theorem orbitDiagonalizer_at {i : K →+* ℂ} {U : GL (Fin n) F}
    (hU : IsCompatibleAtLabel θ e i U) : orbitDiagonalizer (θ := θ) (e := e) i U i = U := by
  have hi : perm (1 : F ≃ₐ[ℚ_[p]] F) i = i := by rw [map_one]; rfl
  have h : orbit i i := ⟨1, one_mem _, hi⟩
  rw [orbitDiagonalizer, dite_eq_left h, transportLabel_eq hU h (one_mem _) hi]
  rfl

private theorem orbitDiagonalizer_off {i j : K →+* ℂ} (U : GL (Fin n) F)
    (h : ¬ orbit i j) (h' : ¬ orbit i (bar j)) : orbitDiagonalizer (θ := θ) (e := e) i U j = 1 := by
  rw [orbitDiagonalizer, dite_eq_right h, dite_eq_right h']

private theorem orbitDiagonalizer_integral {i : K →+* ℂ} {U : GL (Fin n) F}
    (hU : U ∈ integralGL (geometricIntegers p)) (j : K →+* ℂ) :
    orbitDiagonalizer (θ := θ) (e := e) i U j ∈ integralGL (geometricIntegers p) := by
  by_cases hj : orbit i j
  · rw [orbitDiagonalizer, dite_eq_left hj]
    exact transportLabel_integral hj hU
  by_cases hc : orbit i (bar j)
  · rw [orbitDiagonalizer, dite_eq_right hj, dite_eq_left hc]
    exact antidiagonalInverseTranspose_mem_integralSubgroup _ (transportLabel_integral hc hU)
  rw [orbitDiagonalizer_off U hj hc]
  exact one_mem _

variable {E : Type u} [Field E] [IsTotallyReal E] [Algebra E K]
variable [Algebra.IsQuadraticExtension E K]

include E in
private theorem orbitDiagonalizer_equivariant {i : K →+* ℂ} {U : GL (Fin n) F}
    (hU : IsCompatibleAtLabel θ e i U) :
    IsGaloisEquivariant θ e (fun j => (orbitDiagonalizer (θ := θ) (e := e) i U j).val) := by
  intro γ hγ j
  have hj := inLabelOrbit_perm_iff (θ := θ) hγ i j
  have hc : orbit i (bar (perm γ j)) ↔ orbit i (bar j) := by
    rw [← galoisCMEmbeddingPerm_conjugate (E := E)]
    exact inLabelOrbit_perm_iff (θ := θ) hγ i (bar j)
  change (orbitDiagonalizer i U (perm γ j)).val = ((orbitDiagonalizer i U j).val).map γ.toRingHom
  have he : orbitDiagonalizer (θ := θ) (e := e) i U (perm γ j) =
      GeneralLinearGroup.map γ.toRingHom (orbitDiagonalizer (θ := θ) (e := e) i U j) := by
    by_cases h : orbit i j
    · rw [orbitDiagonalizer, dite_eq_left (hj.mpr h), orbitDiagonalizer, dite_eq_left h]
      exact transportLabel_perm hU hγ h (hj.mpr h)
    by_cases h' : orbit i (bar j)
    · rw [orbitDiagonalizer, dite_eq_right (mt hj.mp h), dite_eq_left (hc.mpr h'),
        orbitDiagonalizer, dite_eq_right h, dite_eq_left h', ← antidiagonalInverseTranspose_map]
      congr 1
      refine transportLabel_eq hU (hc.mpr h') (mul_mem hγ (Classical.choose_spec h').1) ?_
      rw [map_mul]
      change perm γ (perm (Classical.choose h') i) = bar (perm γ j)
      rw [(Classical.choose_spec h').2, galoisCMEmbeddingPerm_conjugate (E := E)]
    rw [orbitDiagonalizer_off _ (mt hj.mp h) (mt hc.mp h'), orbitDiagonalizer_off _ h h', map_one]
  exact congrArg Units.val he

include E in
private theorem transportLabel_conjugate {i j : K →+* ℂ} {U : GL (Fin n) F}
    (hU : IsCompatibleAtLabel θ e i U) (h : orbit i j) (hc : orbit i (bar j)) :
    transportLabel hc U = antidiagonalInverseTranspose (transportLabel h U) := by
  let γ := Classical.choose h
  let δ := Classical.choose hc
  obtain ⟨hγ, hγj⟩ := Classical.choose_spec h
  obtain ⟨hδ, hδj⟩ := Classical.choose_spec hc
  have hl : perm (γ⁻¹ * δ) i = bar i := by
    rw [map_mul, map_inv]
    change (perm γ).symm (perm δ i) = bar i
    apply (perm γ).injective
    rw [Equiv.apply_symm_apply, galoisCMEmbeddingPerm_conjugate (E := E), hγj, hδj]
  have he := hU.2 (γ⁻¹ * δ) (mul_mem (inv_mem hγ) hδ) hl
  rw [transportLabel, transportLabel, antidiagonalInverseTranspose_map, ← he]
  apply GeneralLinearGroup.ext
  intro a b
  change δ (U a b) = γ (γ.symm (δ (U a b)))
  rw [AlgEquiv.apply_symm_apply]

include E in
private theorem orbitDiagonalizer_conjugate {i : K →+* ℂ} {U : GL (Fin n) F}
    (hU : IsCompatibleAtLabel θ e i U) (j : K →+* ℂ) :
    orbitDiagonalizer (θ := θ) (e := e) i U (bar j) =
      antidiagonalInverseTranspose (orbitDiagonalizer (θ := θ) (e := e) i U j) := by
  have hcc : bar (bar j) = j := ComplexEmbedding.involutive_conjugate K j
  by_cases h : orbit i j <;> by_cases hc : orbit i (bar j)
  · rw [orbitDiagonalizer, dite_eq_left hc, orbitDiagonalizer, dite_eq_left h]
    exact transportLabel_conjugate (E := E) hU h hc
  · rw [orbitDiagonalizer, dite_eq_right hc, dite_eq_left (hcc.symm ▸ h), orbitDiagonalizer, dite_eq_left h]
    congr 1
    exact transportLabel_eq hU _ (Classical.choose_spec h).1
      ((Classical.choose_spec h).2.trans hcc.symm)
  · rw [orbitDiagonalizer, dite_eq_left hc, orbitDiagonalizer, dite_eq_right h, dite_eq_left hc,
      antidiagonalInverseTranspose_involutive]
  · rw [orbitDiagonalizer_off _ hc (hcc.symm ▸ h), orbitDiagonalizer_off _ h hc, map_one]

variable {A : Type w} [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [NumberField E] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {c : UnramifiedChart σ (rationalPrimePlace p) n}
variable {C : GeometricChart c θ} [Algebra ℚ S] [IsScalarTower ℚ ℚ_[p] S]

local notation "G" => σ.rationalInvolution.Points S
local notation "eQ" => e.restrictScalars ℚ
local notation "J" => integralLevel C eQ

private theorem orbitDiagonalizer_descends [Module.Finite ℚ A] (hn : 0 < n)
    {i : K →+* ℂ} {U : GL (Fin n) F} (hU : IsCompatibleAtLabel θ e i U)
    (hInt : U ∈ integralGL (geometricIntegers p)) :
    ∃ l ∈ J, pointMatrices C eQ l = fun j => (orbitDiagonalizer (θ := θ) (e := e) i U j).val := by
  let M := orbitDiagonalizer (θ := θ) (e := e) i U
  refine exists_integralPoint_of_isGaloisEquivariant hn M
    (orbitDiagonalizer_equivariant (E := E) hU) ?_ (fun _ a b => ⟨?_, ?_⟩)
  · intro j
    rw [show M (bar j) = antidiagonalInverseTranspose (M j) from
      orbitDiagonalizer_conjugate (E := E) hU j]
    ext a b
    change (antidiagonalInverseTranspose (M j)).val b.rev a.rev = ((M j)⁻¹).val a b
    rw [antidiagonalInverseTranspose_apply, Fin.rev_rev, Fin.rev_rev]
  · exact (orbitDiagonalizer_integral (θ := θ) (e := e) hInt _).1 a b
  · exact (orbitDiagonalizer_integral (θ := θ) (e := e) hInt _).2 a b

set_option maxHeartbeats 600000 in
private theorem exists_diagonal_at_label [Module.Finite ℚ A] (hn : 0 < n) (g : G) (i : K →+* ℂ) :
    ∃ l ∈ J, ∃ r ∈ J, (pointMatrices C eQ (l * g * r) i).IsDiag ∧
      ∀ j, ¬ orbit i j → ¬ orbit i (bar j) →
        pointMatrices C eQ l j = 1 ∧ pointMatrices C eQ r j = 1 := by
  let M (j : K →+* ℂ) := pointMatrixUnit C eQ j g
  have hM : IsGaloisEquivariant θ e (fun j => (M j).val) :=
    C.coordinatesOver_isGaloisEquivariant hn g.1.1.val
  obtain ⟨U, hU, V, hV, hUc, hVc, hD⟩ := exists_compatible_label_diagonalizers (E := E)
    M hM i _ (pointMatrices_mul_adjoint_conjugate (C := C) e hn g i)
  obtain ⟨l, hl, hle⟩ := orbitDiagonalizer_descends (C := C) hn hUc hU
  obtain ⟨r, hr, hre⟩ := orbitDiagonalizer_descends (C := C) hn hVc hV
  refine ⟨l, hl, r, hr, ?_, ?_⟩
  · rw [pointMatrices_mul, pointMatrices_mul, hle, hre]
    change ((orbitDiagonalizer i U i).val * (M i).val * (orbitDiagonalizer i V i).val).IsDiag
    rw [orbitDiagonalizer_at hUc, orbitDiagonalizer_at hVc]
    exact hD
  · intro j hj hc
    rw [hle, hre]
    change (orbitDiagonalizer i U j).val = 1 ∧ (orbitDiagonalizer i V j).val = 1
    rw [orbitDiagonalizer_off U hj hc, orbitDiagonalizer_off V hj hc]
    exact ⟨rfl, rfl⟩

private theorem pointMatrices_isDiag_of_orbit (hn : 0 < n) (g : G) {i j : K →+* ℂ}
    (h : orbit i j) (hj : (pointMatrices C eQ g j).IsDiag) : (pointMatrices C eQ g i).IsDiag := by
  obtain ⟨γ, hγ, he⟩ := h
  have hm := C.coordinatesOver_isGaloisEquivariant (e := e) hn g.1.1.val γ hγ i
  change pointMatrices C eQ g (perm γ i) = (pointMatrices C eQ g i).map γ.toRingHom at hm
  rw [he] at hm
  intro a b hab
  apply γ.injective
  rw [map_zero]
  exact (congrArg (fun X : Matrix (Fin n) (Fin n) F => X a b) hm).symm.trans (hj hab)

private theorem pointMatrices_isDiag_conjugate (hn : 0 < n) (g : G) {i : K →+* ℂ}
    (hi : (pointMatrices C eQ g i).IsDiag) : (pointMatrices C eQ g (bar i)).IsDiag := by
  let U := pointMatrixUnit C eQ i g
  let X := pointMatrices C eQ g (bar i)
  let μ : F := e (AlgebraInvolution.Points.multiplier σ.rationalInvolution S g : S)
  have hμ : U.val * adjoint Fin.revPerm (RingHom.id F) X = μ • 1 :=
    pointMatrices_mul_adjoint_conjugate (C := C) e hn g i
  have hh : (U⁻¹).val * (U.val * adjoint Fin.revPerm (RingHom.id F) X) = (U⁻¹).val * (μ • 1) :=
    congrArg (fun Y : Matrix (Fin n) (Fin n) F => (U⁻¹).val * Y) hμ
  have hInvMul : (U⁻¹).val * U.val = 1 := U.inv_val
  rw [← mul_assoc, hInvMul, one_mul, Matrix.mul_smul, mul_one] at hh
  have hi' : ((U⁻¹).val).IsDiag := by
    change U.val.IsDiag at hi
    rw [Matrix.coe_units_inv, ← hi.diagonal_diag, Matrix.inv_diagonal]
    exact Matrix.isDiag_diagonal _
  intro a b hab
  have hne : b.rev ≠ a.rev := fun h => hab (Fin.rev_injective h).symm
  have hentry := congrArg (fun Y : Matrix (Fin n) (Fin n) F => Y b.rev a.rev) hh
  change X a.rev.rev b.rev.rev = μ • (U⁻¹).val b.rev a.rev at hentry
  rw [Fin.rev_rev, Fin.rev_rev, hi' hne, smul_zero] at hentry
  exact hentry

set_option maxHeartbeats 600000 in
/-- Over the embedded field, every integral-level double coset has a representative
whose matrices at all geometric labels are diagonal. -/
theorem extension_hasGeometricDiagonalization [Module.Finite ℚ A] (hn : 0 < n) :
    HasGeometricDiagonalization C eQ := by
  intro g
  have hdiag (s : Finset (K →+* ℂ)) : ∃ l ∈ J, ∃ r ∈ J,
      ∀ j ∈ s, (pointMatrices C eQ (l * g * r) j).IsDiag := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, 1, one_mem _, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert i s _ ih =>
      obtain ⟨l, hl, r, hr, hs⟩ := ih
      let g' := l * g * r
      by_cases hi : (pointMatrices C eQ g' i).IsDiag
      · refine ⟨l, hl, r, hr, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact hs j hj
      obtain ⟨u, hu, v, hv, hi', hoff⟩ := exists_diagonal_at_label (C := C) (e := e) hn g' i
      refine ⟨u * l, mul_mem hu hl, r * v, mul_mem hr hv, fun j hj => ?_⟩
      have he : (u * l) * g * (r * v) = u * g' * v := by simp only [g', mul_assoc]
      rw [he]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi'
      · have hd := hs j hj
        have h₁ : ¬ orbit i j := fun hj' => hi (pointMatrices_isDiag_of_orbit hn g' hj' hd)
        have h₂ : ¬ orbit i (bar j) := fun hj' => hi (pointMatrices_isDiag_of_orbit hn g' hj'
          (pointMatrices_isDiag_conjugate hn g' hd))
        obtain ⟨hu', hv'⟩ := hoff j h₁ h₂
        rw [pointMatrices_mul, pointMatrices_mul, hu', hv', one_mul, mul_one]
        exact hd
  obtain ⟨l, hl, r, hr, h⟩ := hdiag Finset.univ
  exact ⟨l, hl, r, hr, fun j => h j (Finset.mem_univ j)⟩

section CartanDatum

open KottwitzDual SatakeAlgebra

private local instance (L : PadicField.{uS} p) : CharZero L.Carrier :=
  Algebra.charZero_of_charZero ℚ_[p] L.Carrier

attribute [local instance] extensionAlgebraInst extensionScalarTowerInst

/-- The Cartan datum at the integral level of a Frobenius extension. -/
def extensionCartanDatum [Module.Finite ℚ A] (hn : 0 < n)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
    {r : ℕ} (X : FrobeniusExtension.{uS} p r)
    (I : IwasawaExponents (σ := σ) (c := c) (θ := θ) (S := X.field.Carrier)
      hΦ C (X.embedding.restrictScalars ℚ) (integralLevel C (X.embedding.restrictScalars ℚ))) :
    CartanDatum I.iwasawaValuation :=
  extensionGeometricCartanDatum hn hunr X I
    (extension_hasGeometricDiagonalization (C := C) (e := X.embedding) hn)

end CartanDatum

end Langlands.Shimura.KottwitzLocal
