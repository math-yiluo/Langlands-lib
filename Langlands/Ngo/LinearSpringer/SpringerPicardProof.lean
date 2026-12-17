import Langlands.Ngo.LinearSpringer.SpringerPicardStatement
import Langlands.Ngo.LinearSpringer.SpringerLatticeProof

/-! # The local Picard group of the linear affine Springer fibre: proof -/

noncomputable section

open Polynomial Matrix

universe u

namespace Langlands.Ngo.LinearSpringer

namespace SpringerPicard

open SpringerLattice

variable {K : Type u} [Field K] {n : ℕ}

local notation "O" => PowerSeries K
local notation "F" => LaurentSeries K

theorem mem_centralizerGL {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (g : GL (Fin n) R) : g ∈ centralizerGL A ↔ Commute (g : Matrix (Fin n) (Fin n) R) A :=
  Iff.rfl

/-- Two square matrices acting identically on all vectors are equal. -/
theorem matrix_ext_mulVec {A C : Matrix (Fin n) (Fin n) F} (h : ∀ v, A *ᵥ v = C *ᵥ v) :
    A = C :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h])

/-! ### Multiplication matrices -/

/-- The matrix of multiplication by `e`, transported to `K((t))^n` along `φ`. -/
def mulMatrix {P : Polynomial O} (φ : (Fin n → F) ≃ₗ[F] E P) (e : E P) :
    Matrix (Fin n) (Fin n) F :=
  LinearMap.toMatrix' (φ.symm.toLinearMap ∘ₗ LinearMap.mulLeft F e ∘ₗ φ.toLinearMap)

theorem mulMatrix_mulVec {P : Polynomial O} (φ : (Fin n → F) ≃ₗ[F] E P) (e : E P) (v : Fin n → F) :
    mulMatrix φ e *ᵥ v = φ.symm (e * φ v) := by
  rw [mulMatrix, LinearMap.toMatrix'_mulVec]
  rfl

theorem apply_mulMatrix_mulVec {P : Polynomial O} (φ : (Fin n → F) ≃ₗ[F] E P) (e : E P) (v : Fin n → F) :
    φ (mulMatrix φ e *ᵥ v) = e * φ v := by
  rw [mulMatrix_mulVec, LinearEquiv.apply_symm_apply]

theorem mulMatrix_mul {P : Polynomial O} (φ : (Fin n → F) ≃ₗ[F] E P) (e e' : E P) :
    mulMatrix φ (e * e') = mulMatrix φ e * mulMatrix φ e' :=
  matrix_ext_mulVec fun v => by
    rw [← mulVec_mulVec, mulMatrix_mulVec, mulMatrix_mulVec, mulMatrix_mulVec,
      LinearEquiv.apply_symm_apply, mul_assoc]

theorem mulMatrix_one {P : Polynomial O} (φ : (Fin n → F) ≃ₗ[F] E P) : mulMatrix φ 1 = 1 :=
  matrix_ext_mulVec fun v => by
    rw [mulMatrix_mulVec, one_mul, LinearEquiv.symm_apply_apply, one_mulVec]

theorem mulMatrix_injective {P : Polynomial O} (φ : (Fin n → F) ≃ₗ[F] E P) : Function.Injective (mulMatrix φ) := by
  intro e e' h
  have h1 := congrArg (fun A => φ (A *ᵥ φ.symm 1)) h
  simp only [apply_mulMatrix_mulVec, LinearEquiv.apply_symm_apply, mul_one] at h1
  exact h1

/-- Under an intertwining isomorphism, `γ` is the matrix of multiplication by the root. -/
theorem mulMatrix_root {P : Polynomial O} {γ : Matrix (Fin n) (Fin n) O} {φ : (Fin n → F) ≃ₗ[F] E P}
    (hφ : Intertwines P γ φ) :
    mulMatrix φ (AdjoinRoot.root (genericPolynomial P)) = γ.map (algebraMap O F) := by
  have hφ' : ∀ v, φ (γ.map (algebraMap O F) *ᵥ v) =
      AdjoinRoot.root (genericPolynomial P) * φ v := hφ
  refine matrix_ext_mulVec fun v => ?_
  rw [mulMatrix_mulVec]
  apply φ.injective
  rw [LinearEquiv.apply_symm_apply]
  exact (hφ' v).symm

theorem commute_mulMatrix {P : Polynomial O} {γ : Matrix (Fin n) (Fin n) O} {φ : (Fin n → F) ≃ₗ[F] E P}
    (hφ : Intertwines P γ φ) (e : E P) :
    Commute (mulMatrix φ e) (γ.map (algebraMap O F)) := by
  rw [← mulMatrix_root hφ]
  change mulMatrix φ e * mulMatrix φ _ = mulMatrix φ _ * mulMatrix φ e
  rw [← mulMatrix_mul, ← mulMatrix_mul, mul_comm]

/-- Every matrix commuting with `γ` is a multiplication matrix. -/
theorem eq_mulMatrix_of_commute {P : Polynomial O} {γ : Matrix (Fin n) (Fin n) O} {φ : (Fin n → F) ≃ₗ[F] E P}
    (hφ : Intertwines P γ φ) {C : Matrix (Fin n) (Fin n) F}
    (hC : Commute C (γ.map (algebraMap O F))) :
    C = mulMatrix φ (φ (C *ᵥ φ.symm 1)) := by
  have hφ' : ∀ v, φ (γ.map (algebraMap O F) *ᵥ v) =
      AdjoinRoot.root (genericPolynomial P) * φ v := hφ
  let T : E P →ₗ[F] E P := φ.toLinearMap ∘ₗ C.mulVecLin ∘ₗ φ.symm.toLinearMap
  have hT : ∀ y, T y = φ (C *ᵥ φ.symm y) := fun y => rfl
  have hroot : ∀ y, T (AdjoinRoot.root (genericPolynomial P) * y) =
      AdjoinRoot.root (genericPolynomial P) * T y := by
    intro y
    have hs : φ.symm (AdjoinRoot.root (genericPolynomial P) * y) =
        γ.map (algebraMap O F) *ᵥ φ.symm y :=
      φ.injective (by rw [LinearEquiv.apply_symm_apply, hφ', LinearEquiv.apply_symm_apply])
    rw [hT, hT, hs, mulVec_mulVec, hC.eq, ← mulVec_mulVec, hφ']
  have hpow : ∀ (d : ℕ) y, T (AdjoinRoot.root (genericPolynomial P) ^ d * y) =
      AdjoinRoot.root (genericPolynomial P) ^ d * T y := by
    intro d
    induction d with
    | zero => intro y; simp
    | succ d ih => intro y; rw [pow_succ', mul_assoc, hroot, ih, ← mul_assoc, ← pow_succ']
  have hpoly : ∀ (p : F[X]) y, T (aeval (AdjoinRoot.root (genericPolynomial P)) p * y) =
      aeval (AdjoinRoot.root (genericPolynomial P)) p * T y := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => intro y; rw [map_add, add_mul, map_add, hp, hq, add_mul]
    | monomial d c =>
      intro y
      rw [aeval_monomial, mul_assoc, ← Algebra.smul_def, map_smul, hpow, Algebra.smul_def,
        mul_assoc]
  have hmul : ∀ z y, T (z * y) = z * T y := by
    intro z y
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq, hpoly]
  refine matrix_ext_mulVec fun v => ?_
  rw [mulMatrix_mulVec]
  apply φ.injective
  rw [LinearEquiv.apply_symm_apply]
  have h1 : φ (C *ᵥ v) = T (φ v) := by rw [hT, LinearEquiv.symm_apply_apply]
  have h2 := hmul (φ v) 1
  rw [mul_one] at h2
  rw [h1, ← hT, h2, mul_comm]

/-! ### Units of `E` and the centralizer -/

/-- The homomorphism from the units of `E` to the centralizer of `γ` in `GL_n(K((t)))`. -/
def unitsHom {P : Polynomial O} {γ : Matrix (Fin n) (Fin n) O} {φ : (Fin n → F) ≃ₗ[F] E P}
    (hφ : Intertwines P γ φ) : (E P)ˣ →* centralizerGL (γ.map (algebraMap O F)) where
  toFun e := ⟨⟨mulMatrix φ e, mulMatrix φ ↑e⁻¹,
      by rw [← mulMatrix_mul, Units.mul_inv, mulMatrix_one],
      by rw [← mulMatrix_mul, Units.inv_mul, mulMatrix_one]⟩,
    (mem_centralizerGL _ _).mpr (commute_mulMatrix hφ e)⟩
  map_one' := Subtype.ext (Units.ext (mulMatrix_one φ))
  map_mul' a b := Subtype.ext (Units.ext (mulMatrix_mul φ a b))

theorem unitsHom_val {P : Polynomial O} {γ : Matrix (Fin n) (Fin n) O} {φ : (Fin n → F) ≃ₗ[F] E P}
    (hφ : Intertwines P γ φ) (e : (E P)ˣ) :
    (((unitsHom hφ e : GL (Fin n) F)) : Matrix (Fin n) (Fin n) F) = mulMatrix φ e :=
  rfl

theorem unitsHom_bijective {P : Polynomial O} {γ : Matrix (Fin n) (Fin n) O} {φ : (Fin n → F) ≃ₗ[F] E P}
    (hφ : Intertwines P γ φ) : Function.Bijective (unitsHom hφ) := by
  constructor
  · intro e e' h
    have h1 := congrArg (fun c : centralizerGL (γ.map (algebraMap O F)) =>
      ((c : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) h
    simp only [unitsHom_val] at h1
    exact Units.ext (mulMatrix_injective φ h1)
  · intro c
    have hc : ((c : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
        mulMatrix φ (φ (((c : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *ᵥ φ.symm 1)) :=
      eq_mulMatrix_of_commute hφ c.2
    have hc' : (((c⁻¹ : centralizerGL (γ.map (algebraMap O F))) : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F) = mulMatrix φ (φ ((((c⁻¹ :
          centralizerGL (γ.map (algebraMap O F))) : GL (Fin n) F) :
            Matrix (Fin n) (Fin n) F) *ᵥ φ.symm 1)) :=
      eq_mulMatrix_of_commute hφ (c⁻¹).2
    set a := φ (((c : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *ᵥ φ.symm 1)
    set a' := φ ((((c⁻¹ : centralizerGL (γ.map (algebraMap O F))) : GL (Fin n) F) :
      Matrix (Fin n) (Fin n) F) *ᵥ φ.symm 1)
    have haa' : a * a' = 1 := by
      apply mulMatrix_injective φ
      rw [mulMatrix_mul, ← hc, ← hc', mulMatrix_one, Subgroup.coe_inv, Units.mul_inv]
    refine ⟨⟨a, a', haa', by rw [mul_comm, haa']⟩, Subtype.ext (Units.ext ?_)⟩
    rw [unitsHom_val]
    exact hc.symm

/-- The isomorphism between the units of `E` and the centralizer of `γ`. -/
def unitsEquiv {P : Polynomial O} {γ : Matrix (Fin n) (Fin n) O} {φ : (Fin n → F) ≃ₗ[F] E P}
    (hφ : Intertwines P γ φ) : (E P)ˣ ≃* centralizerGL (γ.map (algebraMap O F)) :=
  MulEquiv.ofBijective (unitsHom hφ) (unitsHom_bijective hφ)

theorem unitsEquiv_val {P : Polynomial O} {γ : Matrix (Fin n) (Fin n) O} {φ : (Fin n → F) ≃ₗ[F] E P}
    (hφ : Intertwines P γ φ) (e : (E P)ˣ) :
    (((unitsEquiv hφ e : GL (Fin n) F)) : Matrix (Fin n) (Fin n) F) = mulMatrix φ e :=
  rfl

/-! ### Lattices -/

theorem mem_mulSubmodule_iff {P : Polynomial O} (a : E P) (L : Submodule O (E P)) (x : E P) :
    x ∈ mulSubmodule P a L ↔ ∃ y ∈ L, a * y = x := by
  unfold mulSubmodule
  rw [Submodule.mem_map]
  rfl

theorem transportLattice_unitsEquiv_mul {P : Polynomial O} {γ : Matrix (Fin n) (Fin n) O}
    {φ : (Fin n → F) ≃ₗ[F] E P} (hφ : Intertwines P γ φ) (e : (E P)ˣ) (g : GL (Fin n) F) :
    transportLattice P φ ((unitsEquiv hφ e : GL (Fin n) F) * g) =
      mulSubmodule P (e : E P) (transportLattice P φ g) := by
  ext x
  rw [mem_transportLattice_iff, mem_mulSubmodule_iff]
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := (mem_latticeOf_iff' _ _).mp hx
    refine ⟨φ ((g : Matrix (Fin n) (Fin n) F) *ᵥ incl w), ?_, ?_⟩
    · rw [mem_transportLattice_iff, LinearEquiv.symm_apply_apply]
      exact (mem_latticeOf_iff' _ _).mpr ⟨w, rfl⟩
    · rw [← apply_mulMatrix_mulVec, mulVec_mulVec, ← unitsEquiv_val hφ e, ← Units.val_mul, hw,
        LinearEquiv.apply_symm_apply]
  · rintro ⟨y, hy, rfl⟩
    rw [mem_transportLattice_iff] at hy
    obtain ⟨w, hw⟩ := (mem_latticeOf_iff' _ _).mp hy
    refine (mem_latticeOf_iff' _ _).mpr ⟨w, ?_⟩
    apply φ.injective
    rw [LinearEquiv.apply_symm_apply, Units.val_mul, unitsEquiv_val, ← mulVec_mulVec,
      apply_mulMatrix_mulVec, hw, LinearEquiv.apply_symm_apply]

theorem transportLattice_eq_iff {P : Polynomial O} (φ : (Fin n → F) ≃ₗ[F] E P) (g h : GL (Fin n) F) :
    transportLattice P φ g = transportLattice P φ h ↔ latticeOf g = latticeOf h := by
  constructor
  · intro H
    ext x
    have hx := SetLike.ext_iff.mp H (φ x)
    rwa [mem_transportLattice_iff, mem_transportLattice_iff, LinearEquiv.symm_apply_apply] at hx
  · intro H
    unfold transportLattice
    rw [H]

/-- For monic `P`, the map `B → E` is injective. -/
theorem orderMap_injective {P : Polynomial O} (hP : P.Monic) : Function.Injective (orderMap P) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
  rw [orderMap_mk, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero, genericPolynomial,
    Polynomial.map_dvd_map _ (IsFractionRing.injective O F) hP] at hb
  exact AdjoinRoot.mk_eq_zero.mpr hb

theorem orderMultiple_eq_mulSubmodule_iff {P : Polynomial O} (hP : P.Monic) (e e0 : (E P)ˣ) :
    orderMultiple P (e0 : E P) = mulSubmodule P (e : E P) (orderMultiple P e0) ↔
      e ∈ orderUnits P := by
  have he0 : (e0 : E P) ∈ orderMultiple P e0 :=
    (mem_orderMultiple_iff _ _).mpr ⟨1, by rw [map_one, one_mul]⟩
  constructor
  · intro H
    have h1 : (e : E P) * e0 ∈ orderMultiple P e0 :=
      H ▸ (mem_mulSubmodule_iff _ _ _).mpr ⟨e0, he0, rfl⟩
    obtain ⟨b, hb⟩ := (mem_orderMultiple_iff _ _).mp h1
    have hbe : orderMap P b = e := (Units.mul_left_inj e0).mp hb
    have h2 : (e0 : E P) ∈ mulSubmodule P (e : E P) (orderMultiple P e0) := H ▸ he0
    obtain ⟨y, hy, hy'⟩ := (mem_mulSubmodule_iff _ _ _).mp h2
    obtain ⟨b', rfl⟩ := (mem_orderMultiple_iff _ _).mp hy
    have hb' : (e : E P) * orderMap P b' = 1 := by
      rw [← Units.mul_left_inj e0, one_mul, mul_assoc, hy']
    have hbb' : b * b' = 1 :=
      orderMap_injective hP (by rw [map_mul, hbe, hb', map_one])
    refine ⟨(IsUnit.of_mul_eq_one b' hbb').unit, Units.ext ?_⟩
    change orderMap P b = e
    exact hbe
  · rintro ⟨u, rfl⟩
    have hu : ((Units.map (orderMap P).toMonoidHom u : (E P)ˣ) : E P) = orderMap P u := rfl
    ext x
    rw [mem_orderMultiple_iff, mem_mulSubmodule_iff, hu]
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨orderMap P (↑u⁻¹ * b) * e0, (mem_orderMultiple_iff _ _).mpr ⟨_, rfl⟩, ?_⟩
      rw [← mul_assoc, ← map_mul, ← mul_assoc, Units.mul_inv, one_mul]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨b, rfl⟩ := (mem_orderMultiple_iff _ _).mp hy
      exact ⟨u * b, by rw [map_mul, mul_assoc]⟩

theorem one_mem_regularSpringerPoints {γ : Matrix (Fin n) (Fin n) O}
    (hγ : IsRegularMatrix (reduction γ)) :
    ((1 : GL (Fin n) F) : Grassmannian K n) ∈ regularSpringerPoints γ :=
  ⟨1, rfl, γ, by simp [adInv], hγ⟩

theorem mem_integralGL_iff {γ : Matrix (Fin n) (Fin n) O} (hγ : IsRegularMatrix (reduction γ))
    {φ : (Fin n → F) ≃ₗ[F] E γ.charpoly} (hφ : Intertwines γ.charpoly γ φ)
    (e : (E γ.charpoly)ˣ) :
    (unitsEquiv hφ e : GL (Fin n) F) ∈ integralGL K n ↔ e ∈ orderUnits γ.charpoly := by
  obtain ⟨e0, he0⟩ := (regular_iff_orderMultiple hφ 1).mp (one_mem_regularSpringerPoints hγ)
  rw [← orderMultiple_eq_mulSubmodule_iff (Matrix.charpoly_monic γ) e e0, ← he0,
    ← transportLattice_unitsEquiv_mul, mul_one, transportLattice_eq_iff, latticeOf_eq_iff,
    QuotientGroup.eq, inv_one, one_mul]

/-! ### The local Picard group -/

/-- The bijection between the local Picard group and `Eˣ/Bˣ`. -/
def picardEquiv {γ : Matrix (Fin n) (Fin n) O} (hγ : IsRegularMatrix (reduction γ))
    {φ : (Fin n → F) ≃ₗ[F] E γ.charpoly} (hφ : Intertwines γ.charpoly γ φ) :
    localPicard γ ≃ (E γ.charpoly)ˣ ⧸ orderUnits γ.charpoly :=
  Quotient.congr (unitsEquiv hφ).symm.toEquiv fun a b => by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]
    have h : ((unitsEquiv hφ).symm.toEquiv a)⁻¹ * (unitsEquiv hφ).symm.toEquiv b =
        (unitsEquiv hφ).symm (a⁻¹ * b) := by
      simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, map_mul, map_inv]
    rw [h, ← mem_integralGL_iff hγ hφ, MulEquiv.apply_symm_apply]

theorem picardEquiv_mk {γ : Matrix (Fin n) (Fin n) O} (hγ : IsRegularMatrix (reduction γ))
    {φ : (Fin n → F) ≃ₗ[F] E γ.charpoly} (hφ : Intertwines γ.charpoly γ φ)
    (e : (E γ.charpoly)ˣ) :
    picardEquiv hγ hφ (QuotientGroup.mk (unitsEquiv hφ e) : localPicard γ) =
      QuotientGroup.mk e := by
  change QuotientGroup.mk ((unitsEquiv hφ).symm (unitsEquiv hφ e)) = _
  rw [MulEquiv.symm_apply_apply]

end SpringerPicard

open SpringerPicard in
theorem springerPicard : SpringerPicardStatement.{u} := by
  intro K _ n γ hγ φ hφ
  exact ⟨unitsEquiv hφ, fun e v => apply_mulMatrix_mulVec φ e v,
    fun e => mem_integralGL_iff hγ hφ e, fun e g => transportLattice_unitsEquiv_mul hφ e g,
    picardEquiv hγ hφ, fun e => picardEquiv_mk hγ hφ e⟩

end Langlands.Ngo.LinearSpringer
