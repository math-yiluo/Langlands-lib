import Langlands.Algebra.IdealsMeetCenter

/-! # Factors paired by a scalar extension and an identification of centers

Let `K i` be finitely many field extensions of `F` and `d i` natural numbers. An
`F`-algebra isomorphism `c` from the center of an `F`-algebra `A` to the center of
`∏ᵢ M_{dᵢ}(Kᵢ)` pairs the central idempotents of the two algebras and so splits `A` into
factors `PairedFactor c i = eᵢ A eᵢ`. Each factor is a `Kᵢ`-algebra whose center is the
image of `Kᵢ`.

If moreover `E ⊗[F] A ≅ E ⊗[F] ∏ᵢ M_{dᵢ}(Kᵢ)` as `E`-algebras for a field extension `E/F`,
compatibly with `c` on centers, and each `Kᵢ` is finite-dimensional over `F`, then each factor
has dimension `dᵢ²` over `Kᵢ`, and for `dᵢ ≠ 0` it is a simple ring.
-/

noncomputable section

open scoped TensorProduct
open Module

namespace Langlands.Algebra

section MatrixProduct

variable {ι : Type*} (K : ι → Type*) [∀ i, Field (K i)] (d : ι → ℕ)

/-- The product `∏ᵢ M_{dᵢ}(Kᵢ)` of matrix algebras over fields. -/
abbrev MatrixProduct : Type _ := ∀ i, Matrix (Fin (d i)) (Fin (d i)) (K i)

variable (F : Type*) [Field F] [∀ i, Algebra F (K i)] [DecidableEq ι]
variable {K d}

/-- The central element of `∏ᵢ M_{dᵢ}(Kᵢ)` equal to the scalar `k` in the factor `i`
and to zero in the other factors. -/
def matrixFactorScalar (i : ι) (k : K i) : Subalgebra.center F (MatrixProduct K d) :=
  ⟨Pi.single i (Matrix.scalar _ k), by
    rw [Subalgebra.mem_center_iff]
    intro g
    ext j : 1
    by_cases hj : j = i
    · subst hj
      simpa using ((Matrix.scalar_commute k (fun r => Commute.all k r) (g j)).eq).symm
    · simp [hj]⟩

theorem matrixFactorScalar_val (i : ι) (k : K i) :
    (matrixFactorScalar (d := d) F i k : MatrixProduct K d) = Pi.single i (Matrix.scalar _ k) :=
  rfl

theorem matrixFactorScalar_one (i : ι) :
    (matrixFactorScalar (K := K) (d := d) F i 1 : MatrixProduct K d) = Pi.single i 1 := by
  simp [matrixFactorScalar_val]

theorem matrixFactorScalar_mul (i : ι) (k k' : K i) :
    (matrixFactorScalar F i (k * k') : Subalgebra.center F (MatrixProduct K d)) =
      matrixFactorScalar F i k * matrixFactorScalar F i k' := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, matrixFactorScalar_val, map_mul, Pi.single_mul]

theorem matrixFactorScalar_add (i : ι) (k k' : K i) :
    (matrixFactorScalar F i (k + k') : Subalgebra.center F (MatrixProduct K d)) =
      matrixFactorScalar F i k + matrixFactorScalar F i k' := by
  apply Subtype.ext
  simp only [Subalgebra.coe_add, matrixFactorScalar_val, map_add, Pi.single_add]

theorem matrixFactorScalar_zero (i : ι) :
    (matrixFactorScalar F i 0 : Subalgebra.center F (MatrixProduct K d)) = 0 := by
  apply Subtype.ext
  simp [matrixFactorScalar_val]

theorem matrixFactorScalar_algebraMap (i : ι) (r : F) :
    (matrixFactorScalar F i (algebraMap F (K i) r) : Subalgebra.center F (MatrixProduct K d)) =
      r • matrixFactorScalar F i 1 := by
  apply Subtype.ext
  simp only [matrixFactorScalar_val, Subalgebra.coe_smul, map_one]
  rw [← Pi.single_smul, Algebra.smul_def, mul_one, Matrix.algebraMap_eq_diagonal]
  rfl

theorem completeOrthogonalIdempotents_matrixFactorScalar [Fintype ι] :
    CompleteOrthogonalIdempotents
      (fun i => (matrixFactorScalar F i 1 : Subalgebra.center F (MatrixProduct K d))) := by
  rw [← CompleteOrthogonalIdempotents.map_injective_iff
    (Subalgebra.center F (MatrixProduct K d)).val.toRingHom (by exact Subtype.val_injective)]
  convert CompleteOrthogonalIdempotents.single
    (fun i => Matrix (Fin (d i)) (Fin (d i)) (K i)) using 1
  funext i
  exact matrixFactorScalar_one F i

end MatrixProduct

section Factors

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : ι → Type*} [∀ i, Field (K i)] [∀ i, Algebra F (K i)] {d : ι → ℕ}
  {A : Type*} [Ring A] [Algebra F A]
  (c : Subalgebra.center F A ≃ₐ[F] Subalgebra.center F (MatrixProduct K d))

/-- The central idempotent of `A` corresponding to the factor `i` of `∏ᵢ M_{dᵢ}(Kᵢ)`. -/
def pairedIdempotent (i : ι) : A := (c.symm (matrixFactorScalar F i 1) : A)

theorem completeOrthogonalIdempotents_pairedIdempotent :
    CompleteOrthogonalIdempotents (pairedIdempotent c) :=
  (completeOrthogonalIdempotents_matrixFactorScalar (K := K) (d := d) F).map
    ((Subalgebra.center F A).val.comp c.symm.toAlgHom).toRingHom

omit [Fintype ι] in
theorem isMulCentral_pairedIdempotent (i : ι) : IsMulCentral (pairedIdempotent c i) :=
  Set.mem_center_iff.mp (c.symm (matrixFactorScalar F i 1)).property

/-- The factor `eᵢ A eᵢ` of `A` at the paired central idempotent `eᵢ`. -/
def PairedFactor (i : ι) : Type _ :=
  ((completeOrthogonalIdempotents_pairedIdempotent c).idem i).Corner

instance (i : ι) : Ring (PairedFactor c i) :=
  inferInstanceAs (Ring ((completeOrthogonalIdempotents_pairedIdempotent c).idem i).Corner)

/-- `A` is the product of its paired factors. -/
def pairedFactorRingEquiv : A ≃+* ∀ i, PairedFactor c i :=
  (completeOrthogonalIdempotents_pairedIdempotent c).ringEquivOfIsMulCentral
    (isMulCentral_pairedIdempotent c)

theorem pairedFactorRingEquiv_apply_val (a : A) (i : ι) :
    (pairedFactorRingEquiv c a i).1 = pairedIdempotent c i * a * pairedIdempotent c i := rfl

theorem pairedFactorRingEquiv_pairedIdempotent (i : ι) :
    pairedFactorRingEquiv c (pairedIdempotent c i) = Pi.single i 1 := by
  have he := completeOrthogonalIdempotents_pairedIdempotent c
  funext j
  apply Subtype.ext
  rw [pairedFactorRingEquiv_apply_val]
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same, (he.idem j).eq, (he.idem j).eq]
    rfl
  · rw [Pi.single_eq_of_ne hj, he.ortho hj, zero_mul]
    rfl

theorem pairedFactorRingEquiv_central_comm {z : A} (hz : z ∈ Set.center A) (i : ι)
    (x : PairedFactor c i) :
    pairedFactorRingEquiv c z i * x = x * pairedFactorRingEquiv c z i := by
  let y := (pairedFactorRingEquiv c).symm (Pi.single i x)
  have hy : pairedFactorRingEquiv c y i = x := by simp [y]
  have hzy : z * y = y * z := ((Semigroup.mem_center_iff.mp hz) y).symm
  have h := congrArg (fun a => pairedFactorRingEquiv c a i) hzy
  simpa only [map_mul, Pi.mul_apply, hy] using h

/-- The field `Kᵢ` acting on the paired factor through the center of `A`. -/
def pairedFactorScalar (i : ι) : K i →+* PairedFactor c i where
  toFun k := pairedFactorRingEquiv c (c.symm (matrixFactorScalar F i k) : A) i
  map_one' := by
    change pairedFactorRingEquiv c (pairedIdempotent c i) i = 1
    rw [pairedFactorRingEquiv_pairedIdempotent, Pi.single_eq_same]
  map_mul' k k' := by
    simp only [matrixFactorScalar_mul, map_mul, Subalgebra.coe_mul, Pi.mul_apply]
  map_zero' := by
    simp only [matrixFactorScalar_zero, map_zero, ZeroMemClass.coe_zero, Pi.zero_apply]
  map_add' k k' := by
    simp only [matrixFactorScalar_add, map_add, Subalgebra.coe_add, Pi.add_apply]

theorem pairedFactorScalar_apply (i : ι) (k : K i) :
    pairedFactorScalar c i k = pairedFactorRingEquiv c (c.symm (matrixFactorScalar F i k) : A) i :=
  rfl

instance (i : ι) : Algebra (K i) (PairedFactor c i) :=
  (pairedFactorScalar c i).toAlgebra' fun k x =>
    pairedFactorRingEquiv_central_comm c (c.symm (matrixFactorScalar F i k)).property i x

instance (i : ι) : Algebra F (PairedFactor c i) :=
  ((pairedFactorScalar c i).comp (algebraMap F (K i))).toAlgebra' fun r x =>
    Algebra.commutes (R := K i) (algebraMap F (K i) r) x

instance (i : ι) : IsScalarTower F (K i) (PairedFactor c i) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem algebraMap_pairedFactor (i : ι) (k : K i) :
    algebraMap (K i) (PairedFactor c i) k = pairedFactorScalar c i k := rfl

/-- `A` is the product of its paired factors, as `F`-algebras. -/
def pairedFactorAlgEquiv : A ≃ₐ[F] ∀ i, PairedFactor c i :=
  AlgEquiv.ofRingEquiv (f := pairedFactorRingEquiv c) fun r => by
    funext i
    change pairedFactorRingEquiv c (algebraMap F A r) i =
      pairedFactorRingEquiv c (c.symm (matrixFactorScalar F i (algebraMap F (K i) r)) : A) i
    rw [matrixFactorScalar_algebraMap, map_smul, Subalgebra.coe_smul]
    apply Subtype.ext
    rw [pairedFactorRingEquiv_apply_val, pairedFactorRingEquiv_apply_val]
    change pairedIdempotent c i * algebraMap F A r * pairedIdempotent c i =
      pairedIdempotent c i * (r • pairedIdempotent c i) * pairedIdempotent c i
    rw [Algebra.smul_def, ← mul_assoc (pairedIdempotent c i),
      mul_assoc _ (pairedIdempotent c i) (pairedIdempotent c i),
      ((completeOrthogonalIdempotents_pairedIdempotent c).idem i).eq]

theorem pairedFactorAlgEquiv_apply (a : A) :
    pairedFactorAlgEquiv c a = pairedFactorRingEquiv c a := rfl

/-- The center of each paired factor is the image of the field `Kᵢ`. -/
theorem isCentral_pairedFactor (i : ι) : Algebra.IsCentral (K i) (PairedFactor c i) := by
  refine ⟨fun w hw => ?_⟩
  rw [Subalgebra.mem_center_iff] at hw
  let w' : A := (pairedFactorRingEquiv c).symm (Pi.single i w)
  have hw'e : pairedFactorRingEquiv c w' = Pi.single i w := by simp [w']
  have hw'c : w' ∈ Set.center A := by
    rw [Semigroup.mem_center_iff]
    intro a
    apply (pairedFactorRingEquiv c).injective
    rw [map_mul, map_mul, hw'e]
    funext j
    by_cases hj : j = i
    · subst hj
      simpa using hw (pairedFactorRingEquiv c a j)
    · simp [hj]
  let W : Subalgebra.center F A := ⟨w', hw'c⟩
  -- the element of `∏ⱼ M_{dⱼ}(Kⱼ)` corresponding to `w'`
  let z : MatrixProduct K d := (c W : MatrixProduct K d)
  have hidem : pairedIdempotent c i * w' = w' := by
    apply (pairedFactorRingEquiv c).injective
    rw [map_mul, pairedFactorRingEquiv_pairedIdempotent, hw'e]
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have hzidem : Pi.single i 1 * z = z := by
    have h1 : c.symm (matrixFactorScalar F i 1) * W = W := Subtype.ext hidem
    have h2 := congrArg (fun u => (c u : MatrixProduct K d)) h1
    simpa only [map_mul, AlgEquiv.apply_symm_apply, Subalgebra.coe_mul,
      matrixFactorScalar_one] using h2
  have hzc : z i ∈ Set.center (Matrix (Fin (d i)) (Fin (d i)) (K i)) := by
    rw [Semigroup.mem_center_iff]
    intro g
    have h := (Subalgebra.mem_center_iff.mp (c W).property) (Pi.single i g)
    simpa using congrFun h i
  rw [Matrix.center_eq_range] at hzc
  obtain ⟨k, hk⟩ := hzc
  have hcW : c W = matrixFactorScalar F i k := by
    apply Subtype.ext
    rw [matrixFactorScalar_val]
    funext j
    by_cases hj : j = i
    · subst hj
      simpa using hk.symm
    · rw [Pi.single_eq_of_ne hj]
      have := congrFun hzidem j
      simpa [hj] using this.symm
  refine ⟨k, ?_⟩
  change pairedFactorScalar c i k = w
  rw [pairedFactorScalar_apply, ← hcW, AlgEquiv.symm_apply_apply]
  change pairedFactorRingEquiv c w' i = w
  rw [hw'e, Pi.single_eq_same]

end Factors

section BaseChange

/-- `E ⊗[F] M_m(K)` and `M_m(E ⊗[F] K)` are isomorphic rings. -/
def tensorMatrixRingEquiv (F E K : Type*) [Field F] [Field E] [Algebra F E] [Ring K]
    [Algebra F K] (m : Type*) [Fintype m] [DecidableEq m] :
    E ⊗[F] Matrix m m K ≃+* Matrix m m (E ⊗[F] K) :=
  ((Algebra.TensorProduct.congr AlgEquiv.refl (matrixEquivTensor m F K)).trans
    ((Algebra.TensorProduct.assoc F F F E K (Matrix m m F)).symm.trans
      (matrixEquivTensor m F (E ⊗[F] K)).symm)).toRingEquiv

theorem pi_single_one_mul {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, Ring (R i)]
    (i : ι) (y : ∀ j, R j) : (Pi.single i 1 : ∀ j, R j) * y = Pi.single i (y i) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- An algebra equivalence of products which sends the unit of the factor `i` to the unit of
the factor `i` restricts to a linear equivalence of these factors. -/
def piFactorLinearEquiv {E : Type*} [CommRing E] {ι : Type*} [DecidableEq ι]
    {R S : ι → Type*} [∀ i, Ring (R i)] [∀ i, Ring (S i)] [∀ i, Algebra E (R i)]
    [∀ i, Algebra E (S i)] (Φ : (∀ i, R i) ≃ₐ[E] ∀ i, S i) (i : ι)
    (hΦ : Φ (Pi.single i 1) = Pi.single i 1) : R i ≃ₗ[E] S i := by
  have hΦ' : Φ.symm (Pi.single i 1) = Pi.single i 1 := by
    rw [← hΦ, AlgEquiv.symm_apply_apply]
  have hR : ∀ x : R i, Pi.single i (Φ (Pi.single i x) i) = Φ (Pi.single i x) := by
    intro x
    rw [← pi_single_one_mul, ← hΦ, ← map_mul, ← Pi.single_mul, one_mul]
  have hS : ∀ y : S i, Pi.single i (Φ.symm (Pi.single i y) i) = Φ.symm (Pi.single i y) := by
    intro y
    rw [← pi_single_one_mul, ← hΦ', ← map_mul, ← Pi.single_mul, one_mul]
  exact
    { toFun := fun x => Φ (Pi.single i x) i
      invFun := fun y => Φ.symm (Pi.single i y) i
      map_add' := fun x y => by
        simp only [Pi.single_add, map_add, Pi.add_apply]
      map_smul' := fun r x => by
        change Φ (LinearMap.single E R i (r • x)) i = r • Φ (LinearMap.single E R i x) i
        rw [map_smul, map_smul]
        rfl
      left_inv := fun x => by
        simp only
        rw [hR, AlgEquiv.symm_apply_apply, Pi.single_eq_same]
      right_inv := fun y => by
        simp only
        rw [hS, AlgEquiv.apply_symm_apply, Pi.single_eq_same] }

theorem piRight_one_tmul_single {F E : Type*} [Field F] [Field E] [Algebra F E] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {B : ι → Type*} [∀ i, Ring (B i)] [∀ i, Algebra F (B i)]
    (i : ι) :
    Algebra.TensorProduct.piRight F E E B ((1 : E) ⊗ₜ[F] (Pi.single i 1 : ∀ j, B j)) =
      Pi.single i 1 := by
  rw [Algebra.TensorProduct.piRight_tmul]
  funext j
  by_cases hj : j = i
  · subst hj
    simp [Algebra.TensorProduct.one_def]
  · simp [hj]

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : ι → Type*} [∀ i, Field (K i)] [∀ i, Algebra F (K i)] {d : ι → ℕ}
  {A : Type*} [Ring A] [Algebra F A]
  (c : Subalgebra.center F A ≃ₐ[F] Subalgebra.center F (MatrixProduct K d))
  {E : Type*} [Field E] [Algebra F E]

theorem idealsMeetCenter_tensor_matrixProduct :
    IdealsMeetCenter (E ⊗[F] MatrixProduct K d) :=
  IdealsMeetCenter.of_ringEquiv
    ((Algebra.TensorProduct.piRight F E E
        (fun i => Matrix (Fin (d i)) (Fin (d i)) (K i))).toRingEquiv.trans
      (RingEquiv.piCongrRight fun i => tensorMatrixRingEquiv F E (K i) (Fin (d i)))).symm
    (IdealsMeetCenter.pi fun i => IdealsMeetCenter.matrix (E ⊗[F] K i) (Fin (d i)))

/-- If `E ⊗[F] A ≅ E ⊗[F] ∏ᵢ M_{dᵢ}(Kᵢ)`, then nonzero ideals of each paired factor meet its
center. -/
theorem idealsMeetCenter_pairedFactor (e : E ⊗[F] A ≃ₐ[E] E ⊗[F] MatrixProduct K d) (i : ι) :
    IdealsMeetCenter (PairedFactor c i) :=
  IdealsMeetCenter.pi_factor
    (IdealsMeetCenter.of_ringEquiv (pairedFactorRingEquiv c)
      (IdealsMeetCenter.of_scalarExtension (E := E)
        (IdealsMeetCenter.of_ringEquiv e.symm.toRingEquiv
          idealsMeetCenter_tensor_matrixProduct))) i

/-- If `E ⊗[F] A ≅ E ⊗[F] ∏ᵢ M_{dᵢ}(Kᵢ)` compatibly with the identification of centers, then
the paired factor `i` has dimension `dᵢ²` over `Kᵢ`. -/
theorem finrank_pairedFactor [∀ i, FiniteDimensional F (K i)]
    (e : E ⊗[F] A ≃ₐ[E] E ⊗[F] MatrixProduct K d)
    (hc : ∀ z, (1 : E) ⊗ₜ[F] (c z : MatrixProduct K d) = e ((1 : E) ⊗ₜ[F] (z : A)))
    (i : ι) : finrank (K i) (PairedFactor c i) = d i ^ 2 := by
  let ΦA := Algebra.TensorProduct.piRight F E E (fun j => PairedFactor c j)
  let ΦB := Algebra.TensorProduct.piRight F E E
    (fun j => Matrix (Fin (d j)) (Fin (d j)) (K j))
  let Φ : (∀ j, E ⊗[F] PairedFactor c j) ≃ₐ[E]
      ∀ j, E ⊗[F] Matrix (Fin (d j)) (Fin (d j)) (K j) :=
    ΦA.symm.trans ((Algebra.TensorProduct.congr AlgEquiv.refl (pairedFactorAlgEquiv c)).symm.trans
      (e.trans ΦB))
  have h1 : ΦA.symm (Pi.single i 1) = (1 : E) ⊗ₜ[F] (Pi.single i 1 : ∀ j, PairedFactor c j) := by
    rw [AlgEquiv.symm_apply_eq, piRight_one_tmul_single]
  have h2 : (pairedFactorAlgEquiv c).symm (Pi.single i 1) = pairedIdempotent c i := by
    rw [AlgEquiv.symm_apply_eq, pairedFactorAlgEquiv_apply,
      pairedFactorRingEquiv_pairedIdempotent]
  have h3 : e ((1 : E) ⊗ₜ[F] pairedIdempotent c i) =
      (1 : E) ⊗ₜ[F] (Pi.single i 1 : MatrixProduct K d) := by
    have h := (hc (c.symm (matrixFactorScalar F i 1))).symm
    rw [AlgEquiv.apply_symm_apply, matrixFactorScalar_one] at h
    exact h
  have hΦ : Φ (Pi.single i 1) = Pi.single i 1 := by
    simp only [Φ, AlgEquiv.trans_apply, h1, Algebra.TensorProduct.congr_symm_apply,
      Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, AlgEquiv.refl_symm,
      AlgEquiv.coe_refl, id_eq, h2, h3, ΦB]
    exact piRight_one_tmul_single i
  have h := (piFactorLinearEquiv Φ i hΦ).finrank_eq
  rw [Module.finrank_baseChange, Module.finrank_baseChange, Module.finrank_matrix,
    Fintype.card_fin, ← Module.finrank_mul_finrank F (K i) (PairedFactor c i)] at h
  have hpos : 0 < finrank F (K i) := Module.finrank_pos
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  rw [h]
  ring

/-- If `E ⊗[F] A ≅ E ⊗[F] ∏ᵢ M_{dᵢ}(Kᵢ)` compatibly with the identification of centers and
`dᵢ ≠ 0`, then the paired factor `i` is a simple ring. -/
theorem isSimpleRing_pairedFactor [∀ i, FiniteDimensional F (K i)]
    (e : E ⊗[F] A ≃ₐ[E] E ⊗[F] MatrixProduct K d)
    (hc : ∀ z, (1 : E) ⊗ₜ[F] (c z : MatrixProduct K d) = e ((1 : E) ⊗ₜ[F] (z : A)))
    (i : ι) [NeZero (d i)] : IsSimpleRing (PairedFactor c i) := by
  have : Nontrivial (PairedFactor c i) := by
    apply Module.nontrivial_of_finrank_pos (R := K i)
    rw [finrank_pairedFactor c e hc i]
    exact pow_pos (Nat.pos_of_ne_zero (NeZero.ne _)) 2
  have := isCentral_pairedFactor c i
  apply (idealsMeetCenter_pairedFactor c e i).isSimpleRing
  intro z hz hz0
  have hz' : z ∈ Subalgebra.center (K i) (PairedFactor c i) :=
    Subalgebra.mem_center_iff.mpr fun b => ((Semigroup.mem_center_iff.mp hz) b)
  obtain ⟨k, rfl⟩ := (Algebra.IsCentral.mem_center_iff (K i)).mp hz'
  have hk : k ≠ 0 := by
    rintro rfl
    exact hz0 (map_zero _)
  exact (IsUnit.mk0 k hk).map (algebraMap (K i) (PairedFactor c i))

end BaseChange

end Langlands.Algebra
