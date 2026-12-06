import Langlands.Shimura.Unitary.KottwitzIwasawaLabelFields
import Langlands.Shimura.Unitary.KottwitzIwasawaExponents
import Langlands.Shimura.Unitary.AntidiagonalIwasawa
import Langlands.Representation.Whittaker.Iwasawa
import Langlands.Group.GL.CartanProof
import Mathlib.GroupTheory.NoncommCoprod

/-! # Integral triangular reduction in a unitary similitude chart -/

noncomputable section

open NumberField IsDedekindDomain Langlands Langlands.Global.AdelicFunctoriality
open scoped Classical TensorProduct NumberField

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzLocal

private theorem exists_equivariant_choice {H X Y : Type*} [Group H]
    [MulAction H X] [MulAction H Y] (P : X → Y → Prop)
    (hP : ∀ (h : H) x y, P x y → P (h • x) (h • y))
    (hex : ∀ x, ∃ y, P x y ∧ ∀ h : H, h • x = x → h • y = y) :
    ∃ f : X → Y, (∀ x, P x (f x)) ∧ ∀ h : H, ∀ x, f (h • x) = h • f x := by
  let q := Quotient.mk (MulAction.orbitRel H X)
  have hr (x : X) : ∃ h : H, h • (q x).out = x :=
    MulAction.mem_orbit_iff.mp
      (Quotient.exact (Quotient.out_eq (q x)).symm)
  choose a ha using hr
  choose y hy hfix using hex
  refine ⟨fun x => a x • y (q x).out, fun x => ?_, fun h x => ?_⟩
  · have := hP (a x) (q x).out (y (q x).out) (hy _)
    rwa [ha] at this
  · have hq : q (h • x) = q x := Quotient.sound ⟨h, rfl⟩
    change a (h • x) • y (q (h • x)).out = h • (a x • y (q x).out)
    rw [hq]
    have ha' : a (h • x) • (q x).out = h • x := by simpa only [hq] using ha (h • x)
    have ht : ((a (h • x))⁻¹ * (h * a x)) • (q x).out = (q x).out := by
      rw [mul_smul, mul_smul, ha x]
      exact (congrArg (fun z : X => (a (h • x))⁻¹ • z) ha'.symm).trans (inv_smul_smul _ _)
    have ht' := congrArg (fun z : Y => a (h • x) • z) (hfix _ _ ht)
    simpa only [mul_smul, smul_inv_smul] using ht'.symm

private def involutionPermHom {X : Type*} (s : Equiv.Perm X) (hs : Function.Involutive s) :
    Multiplicative (ZMod 2) →* Equiv.Perm X where
  toFun a := if a.toAdd = 0 then 1 else s
  map_one' := ite_eq_left rfl
  map_mul' a b := by
    have hss : s * s = 1 := Equiv.ext hs
    have hcases (z : ZMod 2) : z = 0 ∨ z = 1 := by decide +revert
    change (if a.toAdd + b.toAdd = 0 then 1 else s) =
      (if a.toAdd = 0 then 1 else s) * (if b.toAdd = 0 then 1 else s)
    rcases hcases a.toAdd with ha | ha <;> rcases hcases b.toAdd with hb | hb <;>
      simp [ha, hb, hss, show (1 : ZMod 2) + 1 = 0 by decide]

private theorem exists_choice_commuting_with_involution {H X Y : Type*} [Group H]
    (ρX : H →* Equiv.Perm X) (ρY : H →* Equiv.Perm Y)
    (s : Equiv.Perm X) (t : Equiv.Perm Y)
    (hs : Function.Involutive s) (ht : Function.Involutive t)
    (hsComm : ∀ h x, ρX h (s x) = s (ρX h x))
    (htComm : ∀ h y, ρY h (t y) = t (ρY h y))
    (P : X → Y → Prop)
    (hP : ∀ h x y, P x y → P (ρX h x) (ρY h y))
    (hPt : ∀ x y, P x y → P (s x) (t y))
    (hex : ∀ x, ∃ y, P x y ∧
      (∀ h, ρX h x = x → ρY h y = y) ∧ (∀ h, ρX h x = s x → ρY h y = t y)) :
    ∃ f : X → Y, (∀ x, P x (f x)) ∧
      (∀ h x, f (ρX h x) = ρY h (f x)) ∧ (∀ x, f (s x) = t (f x)) := by
  let H' := H × Multiplicative (ZMod 2)
  let ρX' : H' →* Equiv.Perm X := ρX.noncommCoprod (involutionPermHom s hs) fun h a => by
    change Commute (ρX h) (if a.toAdd = 0 then 1 else s)
    split_ifs
    · exact Commute.one_right _
    · exact Equiv.ext (hsComm h)
  let ρY' : H' →* Equiv.Perm Y := ρY.noncommCoprod (involutionPermHom t ht) fun h a => by
    change Commute (ρY h) (if a.toAdd = 0 then 1 else t)
    split_ifs
    · exact Commute.one_right _
    · exact Equiv.ext (htComm h)
  let : MulAction H' X := MulAction.compHom X ρX'
  let : MulAction H' Y := MulAction.compHom Y ρY'
  have hx (h : H) (a : Multiplicative (ZMod 2)) (x : X) :
      (h, a) • x = ρX h (if a.toAdd = 0 then x else s x) := by
    change ρX h ((if a.toAdd = 0 then (1 : Equiv.Perm X) else s) x) = _
    split_ifs <;> rfl
  have hy (h : H) (a : Multiplicative (ZMod 2)) (y : Y) :
      (h, a) • y = ρY h (if a.toAdd = 0 then y else t y) := by
    change ρY h ((if a.toAdd = 0 then (1 : Equiv.Perm Y) else t) y) = _
    split_ifs <;> rfl
  have hTransport (h : H') (x : X) (y : Y) (hp : P x y) : P (h • x) (h • y) := by
    rcases h with ⟨h, a⟩
    rw [hx, hy]
    by_cases ha : a.toAdd = 0
    · simpa only [ha, ite_true] using hP h x y hp
    · simpa only [ha, ite_false] using hP h (s x) (t y) (hPt x y hp)
  have hLocal (x : X) : ∃ y, P x y ∧ ∀ h : H', h • x = x → h • y = y := by
    obtain ⟨y, hp, hfix, hflip⟩ := hex x
    refine ⟨y, hp, ?_⟩
    rintro ⟨h, a⟩ hh
    rw [hx] at hh
    rw [hy]
    by_cases ha : a.toAdd = 0
    · simp only [ha, ite_true] at hh ⊢
      exact hfix h hh
    · simp only [ha, ite_false] at hh ⊢
      have hhs : ρX h x = s x := calc
        ρX h x = ρX h (s (s x)) := by rw [hs]
        _ = s (ρX h (s x)) := hsComm _ _
        _ = s x := congrArg s hh
      rw [htComm, hflip h hhs, ht]
  obtain ⟨f, hf, he⟩ := exists_equivariant_choice P hTransport hLocal
  refine ⟨f, hf, fun h x => ?_, fun x => ?_⟩
  · have hz : (1 : Multiplicative (ZMod 2)).toAdd = 0 := rfl
    simpa only [hx, hy, hz, ite_true] using he (h, 1) x
  · have htwo : (Multiplicative.ofAdd (1 : ZMod 2)).toAdd ≠ 0 := by decide
    simpa only [hx, hy, htwo, ite_false, map_one,
      Equiv.Perm.one_apply] using he (1, Multiplicative.ofAdd (1 : ZMod 2)) x

section MatrixUnits

open AntidiagonalCartan AntidiagonalIwasawa

variable {F : Type*} [Field F] {n : ℕ}

private def reverseTranspose (M : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  adjoint Fin.revPerm (RingHom.id F) M

private theorem reverseTranspose_mul (M N : Matrix (Fin n) (Fin n) F) :
    reverseTranspose (M * N) = reverseTranspose N * reverseTranspose M :=
  adjoint_mul M N

private theorem reverseTranspose_one :
    reverseTranspose (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  ext a b
  simp [reverseTranspose, Matrix.one_apply, eq_comm]

private def dualMatrixUnit (U : (Matrix (Fin n) (Fin n) F)ˣ) :
    (Matrix (Fin n) (Fin n) F)ˣ where
  val := reverseTranspose (↑U⁻¹)
  inv := reverseTranspose (↑U)
  val_inv := by
    rw [← reverseTranspose_mul]
    change reverseTranspose (U.val * U.inv) = 1
    rw [U.val_inv, reverseTranspose_one]
  inv_val := by
    rw [← reverseTranspose_mul]
    change reverseTranspose (U.inv * U.val) = 1
    rw [U.inv_val, reverseTranspose_one]

private theorem dualMatrixUnit_involutive :
    Function.Involutive (dualMatrixUnit (n := n) (F := F)) := by
  intro U
  apply Units.ext
  ext a b
  change U.val a.rev.rev b.rev.rev = U.val a b
  rw [Fin.rev_rev, Fin.rev_rev]

private theorem dualMatrixUnit_mul (U V : (Matrix (Fin n) (Fin n) F)ˣ) :
    dualMatrixUnit (U * V) = dualMatrixUnit U * dualMatrixUnit V := by
  apply Units.ext
  change reverseTranspose _ = reverseTranspose _ * reverseTranspose _
  rw [mul_inv_rev, Units.val_mul, reverseTranspose_mul]

private theorem dualMatrixUnit_upperTriangular {U : (Matrix (Fin n) (Fin n) F)ˣ}
    (hU : U.val.IsUpperTriangular) : (dualMatrixUnit U).val.IsUpperTriangular := by
  let : Invertible U.val := ⟨U.inv, U.inv_val, U.val_inv⟩
  intro a b hab
  change U.inv b.rev a.rev = 0
  rw [← Matrix.inv_eq_left_inv U.inv_val]
  exact (Matrix.blockTriangular_inv_of_blockTriangular hU) (Fin.rev_lt_rev.mpr hab)

private def coefficientPerm {R : Type*} [CommSemiring R] [Algebra R F] (n : ℕ) :
    (F ≃ₐ[R] F) →* Equiv.Perm (Matrix (Fin n) (Fin n) F)ˣ where
  toFun γ := (Units.mapEquiv (γ.mapMatrix.toRingEquiv.toMulEquiv)).toEquiv
  map_one' := by
    ext U : 1
    apply Units.ext
    rfl
  map_mul' γ δ := by
    ext U : 1
    apply Units.ext
    rfl

private theorem coefficientPerm_dual {R : Type*} [CommSemiring R] [Algebra R F]
    (γ : F ≃ₐ[R] F) (U : (Matrix (Fin n) (Fin n) F)ˣ) :
    coefficientPerm n γ (dualMatrixUnit U) = dualMatrixUnit (coefficientPerm n γ U) := by
  apply Units.ext
  rfl

end MatrixUnits

section Chart

open KottwitzUnramified KottwitzDual GeometricChart AntidiagonalCartan AntidiagonalIwasawa

universe u v w uS

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {S : Type uS} [Field S] [Algebra ℚ S] [Algebra ℚ_[p] S] [IsScalarTower ℚ ℚ_[p] S]

local notation "Ω" => PadicAlgCl p
local notation "Γ" => (Ω ≃ₐ[ℚ_[p]] Ω)
local notation "π" => galoisCMEmbeddingPerm (θ := θ)
local notation "ι" => (K →+* ℂ)
local notation "bar" => ComplexEmbedding.conjugate
local notation "M" => Matrix (Fin n) (Fin n)
local notation "G" => σ.rationalInvolution.Points S
local notation "μ" => AlgebraInvolution.Points.multiplier σ.rationalInvolution S

private def IsIntegralUnit (U : (M Ω)ˣ) : Prop :=
  (∀ a b, U.val a b ∈ geometricIntegers p) ∧ ∀ a b, U.inv a b ∈ geometricIntegers p

omit [Algebra ℚ S] [IsScalarTower ℚ ℚ_[p] S] in
private theorem fixes_coefficients (e : S →ₐ[ℚ_[p]] Ω) {γ : Γ}
    (hγ : γ ∈ e.fieldRange.fixingSubgroup) (s : S) : γ (e s) = e s :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).mp hγ _ (AlgHom.mem_fieldRange.mpr ⟨s, rfl⟩)

private theorem pointMatrixUnit_galois (C : GeometricChart c θ) (e : S →ₐ[ℚ_[p]] Ω)
    (hn : 0 < n) (g : G) (γ : Γ) (hγ : γ ∈ e.fieldRange.fixingSubgroup) (i : ι) :
    pointMatrixUnit C (e.restrictScalars ℚ) (π γ i) g =
      coefficientPerm n γ (pointMatrixUnit C (e.restrictScalars ℚ) i g) :=
  Units.ext (Matrix.ext fun a b =>
    C.coordinatesOver_equivariant (e.restrictScalars ℚ) hn (g.1.1 : S ⊗[ℚ] A)
      γ (fixes_coefficients e hγ) i a b)

private theorem exists_label_correction (C : GeometricChart c θ) (e : S →ₐ[ℚ_[p]] Ω)
    (hn : 0 < n) (g : G) (i : ι) :
    ∃ U : (M Ω)ˣ, IsIntegralUnit U ∧
      (pointMatrixUnit C (e.restrictScalars ℚ) i g * U).val.IsUpperTriangular ∧
      (∀ γ ∈ e.fieldRange.fixingSubgroup, π γ i = i → coefficientPerm n γ U = U) ∧
      (∀ γ ∈ e.fieldRange.fixingSubgroup, π γ i = bar i →
        coefficientPerm n γ U = dualMatrixUnit U) := by
  let eQ := e.restrictScalars ℚ
  let B (j : ι) := pointMatrixUnit C eQ j g
  let F := iwasawaLabelField C hn e i
  let f := F.val.toRingHom
  let fM : M F →+* M Ω := f.mapMatrix
  let fU : (M F)ˣ →* (M Ω)ˣ := Units.map fM.toMonoidHom
  let liftMatrix (z : G) : M F := Matrix.of fun a b =>
    ⟨pointMatrices C eQ z i a b, coordinatesOver_mem_iwasawaLabelField C hn e z.1.1 i a b⟩
  have hlift (z : G) : fM (liftMatrix z) = pointMatrices C eQ z i := rfl
  have hfM : Function.Injective fM := by
    intro X Y h
    exact Matrix.ext fun a b => Subtype.ext (congrArg (fun N => N a b) h)
  let X : (M F)ˣ :=
    ⟨liftMatrix g, liftMatrix g⁻¹,
      hfM (by rw [map_mul, hlift, hlift, pointMatrices_mul_inv, map_one]),
      hfM (by rw [map_mul, hlift, hlift, pointMatrices_inv_mul, map_one])⟩
  have hX : fU X = B i := Units.ext rfl
  let v := (PadicAlgCl.valued p).v.comap f
  have hfix (U : (M F)ˣ) (γ : Γ) (hγ : γ ∈ e.fieldRange.fixingSubgroup) (hi : π γ i = i) :
      coefficientPerm n γ (fU U) = fU U := by
    have h := (mem_iwasawaLabelField_fixingSubgroup_iff C hn e i γ).mpr
      ⟨fixes_coefficients e hγ, hi⟩
    exact Units.ext (Matrix.ext fun a b =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp h _ (U.val a b).property)
  suffices ∃ U : (M F)ˣ, (∀ a b, v (U.val a b) ≤ 1) ∧ (∀ a b, v (U.inv a b) ≤ 1) ∧
      (X * U).val.IsUpperTriangular ∧
      (∀ γ ∈ e.fieldRange.fixingSubgroup, π γ i = bar i →
        coefficientPerm n γ (fU U) = dualMatrixUnit (fU U)) by
    obtain ⟨U, hU, hUinv, htri, hconj⟩ := this
    refine ⟨fU U, ⟨hU, hUinv⟩, ?_, hfix U, hconj⟩
    change (B i * fU U).val.IsUpperTriangular
    rw [← hX, ← map_mul]
    exact htri.map f
  by_cases horbit : ∃ γ ∈ e.fieldRange.fixingSubgroup, π γ i = bar i
  · obtain ⟨γ₀, hγ₀, hi₀⟩ := horbit
    let cj := iwasawaLabelConjugation C hn e i γ₀ (fixes_coefficients e hγ₀) hi₀
    have hcc : Function.Involutive cj :=
      iwasawaLabelConjugation_involutive C hn e i γ₀ (fixes_coefficients e hγ₀) hi₀
    have hv (x : F) (hx : v x ≤ 1) : v (cj x) ≤ 1 := by
      change (PadicAlgCl.valued p).v (γ₀ (f x)) ≤ 1
      rw [padicAlgCl_valuation_algEquiv]
      exact hx
    let m : F := ⟨e (μ g : S), mem_iwasawaLabelField_coeff C hn e i (μ g : S)⟩
    have hm : m ≠ 0 := fun h =>
      ((map_ne_zero e).mpr (Units.ne_zero (μ g))) (congrArg Subtype.val h)
    have hadj : fM (adjoint Fin.revPerm cj X.val) =
        reverseTranspose (B (bar i)).val := by
      ext a b
      change γ₀ (pointMatrices C eQ g i b.rev a.rev) =
        pointMatrices C eQ g (bar i) b.rev a.rev
      have h := C.coordinatesOver_equivariant eQ hn (g.1.1 : S ⊗[ℚ] A)
        γ₀ (fixes_coefficients e hγ₀) i b.rev a.rev
      exact h.symm.trans (congrArg (fun j => pointMatrices C eQ g j b.rev a.rev) hi₀)
    have hscalar : fM (m • (1 : M F)) = Matrix.diagonal (fun _ => e (μ g : S)) := by
      rw [Matrix.smul_one_eq_diagonal]
      exact Matrix.diagonal_map f.map_zero
    have hsim : X.val * adjoint Fin.revPerm cj X.val = m • 1 := by
      apply hfM
      rw [map_mul, hadj, hscalar]
      exact pointMatrices_mul_adjoint C eQ hn g i
    obtain ⟨V, hV, htri⟩ := antidiagonalIwasawa (v := v) hcc hv X.val hm hsim
    let U : (M F)ˣ := ⟨V, adjoint Fin.revPerm cj V, hV.2, mul_eq_one_comm.mp hV.2⟩
    have hconj₀ : coefficientPerm n γ₀ (fU U) = dualMatrixUnit (fU U) := by
      apply Units.ext
      ext a b
      change γ₀ (f (V a b)) = γ₀ (f (V a.rev.rev b.rev.rev))
      rw [Fin.rev_rev, Fin.rev_rev]
    refine ⟨U, hV.1, fun a b => hv _ (hV.1 b.rev a.rev), htri, ?_⟩
    intro γ hγ hi
    have hδ : γ₀⁻¹ * γ ∈ e.fieldRange.fixingSubgroup := mul_mem (inv_mem hγ₀) hγ
    have hδi : π (γ₀⁻¹ * γ) i = i := by
      rw [map_mul, map_inv, Equiv.Perm.mul_apply, hi, ← hi₀]
      exact Equiv.symm_apply_apply (π γ₀) i
    have heq : coefficientPerm n (γ₀ * (γ₀⁻¹ * γ)) (fU U) =
        coefficientPerm n γ₀ (fU U) := by
      rw [map_mul, Equiv.Perm.mul_apply, hfix U _ hδ hδi]
    simpa only [mul_inv_cancel_left, hconj₀] using heq
  · obtain ⟨U, hU, htri⟩ := GeneralLinear.Iwasawa.exists_mul_upperTriangular v n X
    exact ⟨U, GeneralLinear.Cartan.entry_mem_of_mem hU,
      GeneralLinear.Cartan.entry_mem_of_mem (inv_mem hU), htri,
      fun γ hγ hi => (horbit ⟨γ, hγ, hi⟩).elim⟩

/-- Every similitude admits an integral right correction to upper triangular form. -/
theorem exists_mul_mem_upperTriangularPoints
    (C : GeometricChart c θ) (e : S →ₐ[ℚ_[p]] Ω) (hn : 0 < n) (g : G) :
    ∃ k ∈ integralLevel C (e.restrictScalars ℚ),
      g * k ∈ upperTriangularPoints C (e.restrictScalars ℚ) := by
  let eQ := e.restrictScalars ℚ
  let B (i : ι) := pointMatrixUnit C eQ i g
  let H := e.fieldRange.fixingSubgroup
  let ρX : H →* Equiv.Perm ι := (galoisCMEmbeddingPerm (θ := θ)).comp H.subtype
  let ρY : H →* Equiv.Perm (M Ω)ˣ := (coefficientPerm n).comp H.subtype
  let s : Equiv.Perm ι :=
    ⟨bar, bar, ComplexEmbedding.involutive_conjugate K, ComplexEmbedding.involutive_conjugate K⟩
  let t : Equiv.Perm (M Ω)ˣ :=
    ⟨dualMatrixUnit, dualMatrixUnit, dualMatrixUnit_involutive, dualMatrixUnit_involutive⟩
  let P (i : ι) (U : (M Ω)ˣ) := IsIntegralUnit U ∧ (B i * U).val.IsUpperTriangular
  have hTransport (h : H) (i : ι) (U : (M Ω)ˣ) (hu : P i U) :
      P (ρX h i) (ρY h U) := by
    change IsIntegralUnit (coefficientPerm n h.1 U) ∧ (B (π h.1 i) * ρY h U).val.IsUpperTriangular
    refine ⟨⟨fun a b => ?_, fun a b => ?_⟩, ?_⟩
    · change (PadicAlgCl.valued p).v (h.1 (U.val a b)) ≤ 1
      rw [padicAlgCl_valuation_algEquiv]
      exact hu.1.1 a b
    · change (PadicAlgCl.valued p).v (h.1 (U.inv a b)) ≤ 1
      rw [padicAlgCl_valuation_algEquiv]
      exact hu.1.2 a b
    · have hB : B (π h.1 i) = coefficientPerm n h.1 (B i) :=
        pointMatrixUnit_galois C e hn g h.1 h.2 i
      rw [hB]
      let a : (M Ω)ˣ ≃* (M Ω)ˣ := Units.mapEquiv (h.1.mapMatrix.toRingEquiv.toMulEquiv)
      change (a (B i) * a U).val.IsUpperTriangular
      rw [← map_mul]
      exact hu.2.map h.1.toRingHom
  have hBbar (i : ι) :
      (B (bar i)).val = Matrix.diagonal (fun _ => e (μ g : S)) * (dualMatrixUnit (B i)).val := by
    let D := dualMatrixUnit (B i)
    have hAdj : reverseTranspose (B (bar (bar i))).val = D.inv := by
      rw [ComplexEmbedding.involutive_conjugate K i]
      rfl
    have h := pointMatrices_mul_adjoint C eQ hn g (bar i)
    change (B (bar i)).val * reverseTranspose (B (bar (bar i))).val = _ at h
    rw [hAdj] at h
    calc
      (B (bar i)).val = ((B (bar i)).val * D.inv) * D.val := by rw [mul_assoc, D.inv_val, mul_one]
      _ = _ := by rw [h]; rfl
  have hFlip (i : ι) (U : (M Ω)ˣ) (hu : P i U) : P (s i) (t U) := by
    change IsIntegralUnit (dualMatrixUnit U) ∧ (B (bar i) * dualMatrixUnit U).val.IsUpperTriangular
    refine ⟨⟨fun a b => hu.1.2 b.rev a.rev, fun a b => hu.1.1 b.rev a.rev⟩, ?_⟩
    rw [Units.val_mul, hBbar, mul_assoc, ← Units.val_mul, ← dualMatrixUnit_mul]
    exact (Matrix.blockTriangular_diagonal _).mul (dualMatrixUnit_upperTriangular hu.2)
  have hLocal (i : ι) : ∃ U, P i U ∧ (∀ h, ρX h i = i → ρY h U = U) ∧
      (∀ h, ρX h i = s i → ρY h U = t U) := by
    obtain ⟨U, hu, ht, hfix, hc⟩ := exists_label_correction C e hn g i
    exact ⟨U, ⟨hu, ht⟩, fun h => hfix h.1 h.2, fun h => hc h.1 h.2⟩
  obtain ⟨U, hU, hUGal, hUbar⟩ := exists_choice_commuting_with_involution ρX ρY s t
    (ComplexEmbedding.involutive_conjugate K) dualMatrixUnit_involutive
    (fun h => galoisCMEmbeddingPerm_conjugate (E := E) h.1) (fun h => coefficientPerm_dual h.1)
    P hTransport hFlip hLocal
  have hGal : IsEquivariantTuple θ eQ (fun i => (U i).val) := by
    intro γ hγ i a b
    have hmem : γ ∈ e.fieldRange.fixingSubgroup :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mpr (by rintro _ ⟨x, rfl⟩; exact hγ x)
    exact congrArg (fun V : (M Ω)ˣ => V.val a b) (hUGal ⟨γ, hmem⟩ i)
  have hAdj (i : ι) : reverseTranspose (U (bar i)).val = (U i).inv := by
    have h : U (bar i) = dualMatrixUnit (U i) := hUbar i
    rw [h]
    ext a b
    change (U i).inv a.rev.rev b.rev.rev = (U i).inv a b
    rw [Fin.rev_rev, Fin.rev_rev]
  have hsim (i : ι) : (U i).val * (Matrix.of fun a b => (U (bar i)).val b.rev a.rev) =
      Matrix.diagonal (fun _ => e ((1 : Sˣ) : S)) := by
    change (U i).val * reverseTranspose (U (bar i)).val = _
    rw [hAdj, (U i).val_inv, Units.val_one, map_one, Matrix.diagonal_one]
  obtain ⟨k, hk, _⟩ := C.exists_pointMatrices_of_equivariant e hn hGal 1 hsim
  have hkInv (i : ι) : pointMatrices C eQ k⁻¹ i = (U i).inv := by
    have h := pointMatrices_inv_mul C eQ k i
    change pointMatrices C (e.restrictScalars ℚ) k⁻¹ i *
      pointMatrices C (e.restrictScalars ℚ) k i = 1 at h
    rw [congrFun hk i] at h
    exact (Matrix.inv_eq_left_inv h).symm.trans (Matrix.inv_eq_left_inv (U i).inv_val)
  refine ⟨k, (mem_integralLevel_iff C eQ k).mpr ⟨?_, ?_⟩, ?_⟩
  · intro i a b
    exact (congrArg (fun N : M Ω => N a b) (congrFun hk i)).symm ▸ (hU i).1.1 a b
  · intro i a b
    rw [hkInv]
    exact (hU i).1.2 a b
  · intro i
    rw [pointMatrices_mul, congrFun hk i]
    exact (hU i).2

end Chart

end Langlands.Shimura.KottwitzLocal
