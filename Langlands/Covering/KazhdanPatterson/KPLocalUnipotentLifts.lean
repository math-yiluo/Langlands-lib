import Langlands.Covering.GenuineBorelUnipotentSplitting
import Langlands.Covering.KazhdanPatterson.KPMetaplecticForms
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerStatement
import Langlands.Covering.KazhdanPatterson.KPUnipotentLiftConjugation
import Langlands.Covering.KazhdanPatterson.LowerUnipotentLift
import Langlands.Covering.KazhdanPatterson.UnitriangularRootGeneration

/-!
# Local unipotent lifts in the Kazhdan–Patterson cover

The canonical splitting of the local upper unipotent group is compatible with the
adelic block lifts on matrices supported at one place. The lifted diagonal torus
normalizes its image. At a tame place the splitting sends integral upper unipotent
matrices into the lifted level.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open Matrix.SpecialLinearGroup (toGL transvection)
open scoped RestrictedProduct
open Classical

attribute [local instance] trivialCoefficientAction

universe u w

section Eval

variable {K : Type u} [Field K] [NumberField K]

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- The component at a place of an adele, in the coordinates of the completions. -/
def kpAdeleEval (v : V) : Adeles K →+* F v :=
  (RestrictedProduct.evalRingHom F v).comp (kpNumberFieldAdeleEquiv (K := K)).symm.toRingHom

/-- The adele with a given component at one place and `0` at the other places. -/
def kpAdeleSingle (v : V) : F v →+ Adeles K :=
  (kpNumberFieldAdeleEquiv (K := K)).toAddMonoidHom.comp
    (RestrictedProduct.singleAddMonoidHom (fun w : V => O w) v)

theorem kpAdeleEval_kpAdeleSingle (v w : V) (c : F v) :
    kpAdeleEval w (kpAdeleSingle v c) = Pi.single (M := F) v c w := by
  change (kpNumberFieldAdeleEquiv (K := K)).symm (kpNumberFieldAdeleEquiv
    (RestrictedProduct.single (fun w : V => O w) v c)) w = _
  rw [RingEquiv.symm_apply_apply]
  rfl

theorem kpAdeleEval_kpAdeleSingle_self (v : V) (c : F v) :
    kpAdeleEval v (kpAdeleSingle v c) = c := by
  rw [kpAdeleEval_kpAdeleSingle, Pi.single_eq_same]

variable (n r : ℕ) [NeZero n]

/-- The local matrix at a place of an adelic invertible matrix. -/
def kpAdelicGLEval (v : V) : AdelicGL K r →* GeneralLinear r (F v) :=
  Matrix.GeneralLinearGroup.map (kpAdeleEval v)

theorem kpAdelicGLEval_apply_val (v : V) (g : AdelicGL K r) (i j : Fin r) :
    (kpAdelicGLEval r v g : Matrix (Fin r) (Fin r) (F v)) i j = kpAdeleEval v (g i j) :=
  rfl

theorem kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph (v : V)
    (x : Πʳ w : V, [GeneralLinear r (F w), adelicTameLinearLevel O (kpNumberFieldTamePlaces n) r w]) :
    kpAdelicGLEval r v (kpNumberFieldAdelicLinearHomeomorph n r x) = x v := by
  apply Units.ext
  ext i j
  rw [kpAdelicGLEval_apply_val, kpNumberFieldAdelicLinearHomeomorph_apply]
  change (kpNumberFieldAdeleEquiv (K := K)).symm (kpNumberFieldAdeleEquiv _) v = _
  rw [RingEquiv.symm_apply_apply]
  rfl

theorem kpNumberFieldAdelicLinearHomeomorph_symm_apply (v : V) (g : AdelicGL K r) :
    (kpNumberFieldAdelicLinearHomeomorph n r).symm g v = kpAdelicGLEval r v g := by
  conv_rhs => rw [← (kpNumberFieldAdelicLinearHomeomorph n r).apply_symm_apply g]
  rw [kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]

variable {r} in
/-- An adelic invertible matrix is determined by its local matrices. -/
theorem kpAdelicGL_ext {g h : AdelicGL K r} (hgh : ∀ v, kpAdelicGLEval r v g = kpAdelicGLEval r v h) :
    g = h := by
  apply (kpNumberFieldAdelicLinearHomeomorph (K := K) 1 r).symm.injective
  apply RestrictedProduct.ext
  intro v
  rw [kpNumberFieldAdelicLinearHomeomorph_symm_apply, kpNumberFieldAdelicLinearHomeomorph_symm_apply,
    hgh]

end Eval

section BlockUnipotent

variable {R : Type*} [CommRing R] {a b r : ℕ}

theorem blockUnipotent_apply_inl_inr (hab : a + b = r) (C : Matrix (Fin a) (Fin b) R)
    (i : Fin a) (j : Fin b) :
    (blockUnipotent hab C : Matrix (Fin r) (Fin r) R) ((finSumFinEquiv.trans (finCongr hab)) (Sum.inl i))
      ((finSumFinEquiv.trans (finCongr hab)) (Sum.inr j)) = C i j := by
  simp [blockUnipotent_val, Matrix.reindex_apply, Matrix.submatrix_apply]

theorem blockUnipotent_injective (hab : a + b = r) :
    Function.Injective (blockUnipotent (R := R) hab) := by
  intro C C' h
  ext i j
  rw [← blockUnipotent_apply_inl_inr hab C, ← blockUnipotent_apply_inl_inr hab C', h]

private theorem blockUnipotent_single (hab : a + b = r) (i : Fin a) (j : Fin b) (t : R) :
    (blockUnipotent hab (Matrix.single i j t) : Matrix (Fin r) (Fin r) R) =
      Matrix.transvection ((finSumFinEquiv.trans (finCongr hab)) (Sum.inl i))
        ((finSumFinEquiv.trans (finCongr hab)) (Sum.inr j)) t := by
  let e := finSumFinEquiv.trans (finCongr hab)
  ext k l
  obtain ⟨k', rfl⟩ := e.surjective k
  obtain ⟨l', rfl⟩ := e.surjective l
  change (blockUnipotent hab (Matrix.single i j t) : Matrix (Fin r) (Fin r) R) (e k') (e l') =
    Matrix.transvection (e (Sum.inl i)) (e (Sum.inr j)) t (e k') (e l')
  simp only [blockUnipotent_val, Matrix.reindex_apply, Matrix.submatrix_apply,
    show (finSumFinEquiv.trans (finCongr hab)) = e from rfl, Equiv.symm_apply_apply,
    Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, EmbeddingLike.apply_eq_iff_eq]
  rcases k' with k | k <;> rcases l' with l | l <;> simp [Matrix.one_apply, Matrix.single_apply]

end BlockUnipotent

section LocalBlock

variable {K : Type u} [Field K] [NumberField K] {a b r : ℕ}

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K

theorem kpAdelicGLEval_blockUnipotent (hab : a + b = r) (v w : V)
    (X : Matrix (Fin a) (Fin b) (F v)) :
    kpAdelicGLEval r w (blockUnipotent hab (X.map (kpAdeleSingle v))) =
      Pi.mulSingle (M := fun u : V => GeneralLinear r (F u)) v (blockUnipotent hab X) w := by
  change Matrix.GeneralLinearGroup.map _ _ = _
  rw [map_blockUnipotent]
  by_cases hw : w = v
  · subst w
    rw [Pi.mulSingle_eq_same]
    congr 1
    ext i j
    exact kpAdeleEval_kpAdeleSingle_self v (X i j)
  · rw [Pi.mulSingle_eq_of_ne hw, ← blockUnipotent_zero (R := F w) hab]
    congr 1
    ext i j
    change kpAdeleEval w (kpAdeleSingle v (X i j)) = 0
    rw [kpAdeleEval_kpAdeleSingle, Pi.single_eq_of_ne hw]

private def kpPlaceBlockUnipotentInclusion (v : V) :
    Multiplicative (Matrix (Fin a) (Fin b) (F v)) →* AdelicBlockUnipotent K a b where
  toFun X := Multiplicative.ofAdd (X.toAdd.map (kpAdeleSingle v))
  map_one' := by
    change (0 : Matrix (Fin a) (Fin b) (F v)).map (kpAdeleSingle v) = 0
    exact Matrix.map_zero _ (map_zero _)
  map_mul' X Y := by
    change (X.toAdd + Y.toAdd).map (kpAdeleSingle v) = _
    exact Matrix.map_add _ (map_add (kpAdeleSingle v)) X.toAdd Y.toAdd

private def blockUpperUnipotentHom {R : Type*} [CommRing R] (hab : a + b = r) :
    Multiplicative (Matrix (Fin a) (Fin b) R) →* upperUnipotent r R where
  toFun X := ⟨blockUnipotent hab X.toAdd, Langlands.Covering.GenuineAutomorphic.blockUnipotent_mem_upperUnipotent hab X.toAdd⟩
  map_one' := Subtype.ext (blockUnipotent_zero hab)
  map_mul' X Y := Subtype.ext (blockUnipotent_add hab X.toAdd Y.toAdd)

end LocalBlock

section UpperGeneration

variable {R : Type*} [Field R] {r : ℕ}

private theorem upperUnipotent_mem_of_blockUnipotent (J : AddSubgroup R)
    (S : Submonoid (upperUnipotent r R))
    (hS : ∀ {a b : ℕ} (hab : a + b = r) (C : Matrix (Fin a) (Fin b) R),
      (∀ i j, C i j ∈ J) → blockUpperUnipotentHom hab (Multiplicative.ofAdd C) ∈ S)
    (u : upperUnipotent r R) (hJ : ∀ i j : Fin r, i < j → (u.val : Matrix _ _ R) i j ∈ J) :
    u ∈ S := by
  let e : slUpperUnipotent r R ≃* upperUnipotent r R := slUpperUnipotentEquiv
  let S' := (S.comap e.toMonoidHom).map (slUpperUnipotent r R).subtype
  let b := e.symm u
  have hb : (toGL b.val : GeneralLinear r R) = u.val :=
    congrArg Subtype.val (e.apply_symm_apply u)
  have hb' (i j : Fin r) : b.val i j = (u.val : Matrix _ _ R) i j :=
    congrArg (fun M : GeneralLinear r R => M i j) hb
  have hroot (i j : Fin r) (hij : i < j) (t : R) (ht : t ∈ J) :
      transvection hij.ne t ∈ S' := by
    let a := (i : ℕ) + 1
    let b := r - a
    have hab : a + b = r := by dsimp [a, b]; omega
    let i' : Fin a := ⟨i, by dsimp [a]; omega⟩
    let j' : Fin b := ⟨j - a, by dsimp [b, a]; omega⟩
    have hi : (finSumFinEquiv.trans (finCongr hab)) (Sum.inl i') = i := by
      apply Fin.ext
      rfl
    have hj : (finSumFinEquiv.trans (finCongr hab)) (Sum.inr j') = j := by
      apply Fin.ext
      change a + ((j : ℕ) - a) = j
      dsimp [a]
      omega
    refine ⟨⟨transvection hij.ne t, transvection_mem_slUpperUnipotent hij t⟩, ?_, rfl⟩
    change e _ ∈ S
    have heq : e ⟨transvection hij.ne t, transvection_mem_slUpperUnipotent hij t⟩ =
        blockUpperUnipotentHom hab (Multiplicative.ofAdd (Matrix.single i' j' t)) := by
      apply Subtype.ext
      apply Units.ext
      change Matrix.transvection i j t = ↑(blockUnipotent hab (Matrix.single i' j' t))
      rw [blockUnipotent_single, hi, hj]
    rw [heq]
    apply hS
    intro k l
    rw [Matrix.single_apply]
    exact ite_mem.mpr ⟨fun _ => ht, fun _ => J.zero_mem⟩
  obtain ⟨z, hz, hz'⟩ := upperUnitriangular_mem_of_roots J S' hroot b.val
    (fun i j hij => (hb' i j).trans (u.2.1 hij))
    (fun i => (hb' i i).trans (u.2.2 i))
    (fun i j hij => (hb' i j).symm ▸ hJ i j hij)
  have hz'' : z = b := Subtype.ext hz'
  subst z
  change e b ∈ S at hz
  rwa [e.apply_symm_apply] at hz

end UpperGeneration

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

local instance placeCompletionCharZero (v : V) : CharZero (F v) :=
  charZero_of_injective_algebraMap (algebraMap K (F v)).injective

theorem kpAdelicGLEval_projection_localEmbedding_self (v : V) (y : (D.localCocycle v).Extension) :
    kpAdelicGLEval r v (kpNumberFieldAdelicProjection D (D.localEmbedding v y)) = y.right := by
  rw [kpNumberFieldAdelicProjection_apply, kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph,
    D.localEmbedding_right, RestrictedProduct.mulSingle_eq_same]

theorem kpAdelicGLEval_projection_localEmbedding_of_ne {v w : V} (hw : w ≠ v)
    (y : (D.localCocycle v).Extension) :
    kpAdelicGLEval r w (kpNumberFieldAdelicProjection D (D.localEmbedding v y)) = 1 := by
  rw [kpNumberFieldAdelicProjection_apply, kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph,
    D.localEmbedding_right, RestrictedProduct.mulSingle_eq_of_ne _ _ hw]

variable (hA : ∀ a : A, a ^ n = 1)

/-- The canonical lift of the upper unipotent group in the local cocycle coordinates. -/
def kpLocalUpperUnipotentLift (v : V) : upperUnipotent r (F v) →* (D.localCocycle v).Extension :=
  (glUpperUnipotentSplitting n (Nat.cast_ne_zero.mpr (NeZero.ne n))
    (projection (D.localCocycle v)) (NormalizedTwoCocycle.Extension.projection_surjective _)
    (D.localCocycle v).ker_projection_le_center
    ((D.localCocycle v).ker_projection_pow n hA)).default.val

@[simp]
theorem projection_kpLocalUpperUnipotentLift (v : V) (u : upperUnipotent r (F v)) :
    projection (D.localCocycle v) (kpLocalUpperUnipotentLift D hA v u) = u.val :=
  (glUpperUnipotentSplitting n (Nat.cast_ne_zero.mpr (NeZero.ne n))
    (projection (D.localCocycle v)) (NormalizedTwoCocycle.Extension.projection_surjective _)
    (D.localCocycle v).ker_projection_le_center
    ((D.localCocycle v).ker_projection_pow n hA)).default.property u

/-- A lift of a local block matrix agrees with the adelic unipotent lift of the matrix
supported at that place. The two lifts agree after taking `n`-th powers of lifts of
the parameter divided by `n`. -/
theorem localEmbedding_kpLocalUpperUnipotentLift_blockUnipotent (v : V) {a b : ℕ} (hab : a + b = r)
    {L : AdelicBlockUnipotent K a b →* D.cocycle.Extension}
    (hL : IsUnipotentLift (kpNumberFieldAdelicProjection D) hab L)
    (C : Matrix (Fin a) (Fin b) (F v)) :
    D.localEmbedding v (kpLocalUpperUnipotentLift D hA v
      ⟨blockUnipotent hab C, Langlands.Covering.GenuineAutomorphic.blockUnipotent_mem_upperUnipotent hab C⟩) =
        L (Multiplicative.ofAdd (C.map (kpAdeleSingle v))) := by
  let α := (D.localEmbedding v).comp ((kpLocalUpperUnipotentLift D hA v).comp (blockUpperUnipotentHom hab))
  let β := L.comp (kpPlaceBlockUnipotentInclusion v)
  change α (Multiplicative.ofAdd C) = β (Multiplicative.ofAdd C)
  let B := (n : F v)⁻¹ • C
  have hB : Multiplicative.ofAdd B ^ n = Multiplicative.ofAdd C := by
    change n • B = C
    rw [← Nat.cast_smul_eq_nsmul (F v), show B = (n : F v)⁻¹ • C from rfl, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_smul]
  have hproj : kpNumberFieldAdelicProjection D (α (Multiplicative.ofAdd B)) =
      kpNumberFieldAdelicProjection D (β (Multiplicative.ofAdd B)) := by
    apply kpAdelicGL_ext
    intro w
    change kpAdelicGLEval r w (kpNumberFieldAdelicProjection D (D.localEmbedding v
      (kpLocalUpperUnipotentLift D hA v (blockUpperUnipotentHom hab (Multiplicative.ofAdd B))))) =
      kpAdelicGLEval r w (kpNumberFieldAdelicProjection D (L (Multiplicative.ofAdd (B.map _))))
    rw [hL, kpAdelicGLEval_blockUnipotent]
    by_cases hw : w = v
    · subst w
      rw [kpAdelicGLEval_projection_localEmbedding_self, Pi.mulSingle_eq_same]
      exact projection_kpLocalUpperUnipotentLift D hA v _
    · rw [kpAdelicGLEval_projection_localEmbedding_of_ne D hw, Pi.mulSingle_eq_of_ne hw]
  have hpow := pow_eq_of_map_eq_of_central_kernel n (kpNumberFieldAdelicProjection D)
    (fun x hx => Subgroup.mem_center_iff.mpr fun y =>
      (kpNumberFieldAdelicProjection_ker_commute D x (MonoidHom.mem_ker.mp hx) y).symm)
    (fun x hx => kpNumberFieldAdelicProjection_ker_pow D hA x (MonoidHom.mem_ker.mp hx))
    hproj
  rwa [← map_pow α, ← map_pow β, hB] at hpow

/-- The image of the canonical upper-unipotent splitting at a place. -/
def kpLocalLiftedUnipotent (v : V) : Subgroup (D.localCocycle v).Extension :=
  (kpLocalUpperUnipotentLift D hA v).range

/-- If an adelic block lift belongs to a local factor, the local element is upper unipotent
in the canonical splitting. -/
theorem mem_kpLocalLiftedUnipotent_of_localEmbedding_eq (v : V) {a b : ℕ} (hab : a + b = r)
    {L : AdelicBlockUnipotent K a b →* D.cocycle.Extension}
    (hL : IsUnipotentLift (kpNumberFieldAdelicProjection D) hab L)
    {y : (D.localCocycle v).Extension} {X : AdelicBlockUnipotent K a b}
    (hy : D.localEmbedding v y = L X) : y ∈ kpLocalLiftedUnipotent D hA v := by
  let C := X.toAdd.map (kpAdeleEval v)
  have hloc (w : V) :
      kpAdelicGLEval r w (blockUnipotent hab X.toAdd) =
        kpAdelicGLEval r w (kpNumberFieldAdelicProjection D (D.localEmbedding v y)) := by
    rw [hy, ← hL X.toAdd, ofAdd_toAdd]
  have hX : X.toAdd = C.map (kpAdeleSingle v) := by
    apply blockUnipotent_injective hab
    apply kpAdelicGL_ext
    intro w
    rw [kpAdelicGLEval_blockUnipotent]
    by_cases hw : w = v
    · subst w
      rw [Pi.mulSingle_eq_same]
      exact map_blockUnipotent (kpAdeleEval v) hab _
    · rw [Pi.mulSingle_eq_of_ne hw, hloc, kpAdelicGLEval_projection_localEmbedding_of_ne D hw]
  refine ⟨⟨blockUnipotent hab C, Langlands.Covering.GenuineAutomorphic.blockUnipotent_mem_upperUnipotent hab C⟩,
    D.localEmbedding_injective v ?_⟩
  rw [localEmbedding_kpLocalUpperUnipotentLift_blockUnipotent D hA v hab hL, ← hX,
    ofAdd_toAdd, hy]

/-- The lifted upper unipotent group is generated by the lifts of the local blocks. -/
theorem kpLocalLiftedUnipotent_le_of_blockUnipotent (v : V)
    (P : Submonoid (D.localCocycle v).Extension)
    (hP : ∀ {a b : ℕ} (hab : a + b = r) (C : Matrix (Fin a) (Fin b) (F v)),
      kpLocalUpperUnipotentLift D hA v
        ⟨blockUnipotent hab C, Langlands.Covering.GenuineAutomorphic.blockUnipotent_mem_upperUnipotent hab C⟩ ∈ P)
    {y : (D.localCocycle v).Extension} (hy : y ∈ kpLocalLiftedUnipotent D hA v) : y ∈ P := by
  obtain ⟨u, rfl⟩ := hy
  exact upperUnipotent_mem_of_blockUnipotent ⊤ (P.comap (kpLocalUpperUnipotentLift D hA v))
    (fun hab C _ => hP hab C) u (fun _ _ _ => AddSubgroup.mem_top _)

/-- The torus preimage normalizes the canonical local unipotent lift. -/
theorem conj_mem_kpLocalLiftedUnipotent (v : V) {m y : (D.localCocycle v).Extension}
    (hm : m ∈ kpLocalTorusPreimage D v) (hy : y ∈ kpLocalLiftedUnipotent D hA v) :
    m * y * m⁻¹ ∈ kpLocalLiftedUnipotent D hA v := by
  obtain ⟨d, hd⟩ := hm
  obtain ⟨u, rfl⟩ := hy
  let q := projection (D.localCocycle v)
  have hdq : q m = GroupScheme.GeneralLinear.diagonalMatrixUnits (F v) d := hd.symm
  have hconj : q m * u.val * (q m)⁻¹ ∈ upperUnipotent r (F v) := by
    rw [hdq, ← map_inv]
    refine ⟨?_, ?_⟩
    · intro i j hij
      simp only [Units.val_mul, GroupScheme.GeneralLinear.diagonalMatrixUnits_val,
        Matrix.mul_diagonal, Matrix.diagonal_mul, u.2.1 hij, mul_zero, zero_mul]
    · intro i
      change (GroupScheme.GeneralLinear.diagonalMatrixUnits (F v) d * u.val *
        GroupScheme.GeneralLinear.diagonalMatrixUnits (F v) d⁻¹).val i i = 1
      simp only [Units.val_mul, GroupScheme.GeneralLinear.diagonalMatrixUnits_val,
        Matrix.mul_diagonal, Matrix.diagonal_mul, show u.val.val i i = 1 from u.2.2 i,
        mul_one, Pi.inv_apply]
      exact congrArg Units.val (mul_inv_cancel (d i))
  refine ⟨⟨_, hconj⟩, ?_⟩
  exact (conj_glUpperUnipotentSplitting (Nat.cast_ne_zero.mpr (NeZero.ne n))
    (NormalizedTwoCocycle.Extension.projection_surjective _)
    (D.localCocycle v).ker_projection_le_center
    ((D.localCocycle v).ker_projection_pow n hA) m u hconj).symm

private theorem blockUnipotent_mem_integralSubgroup (v : V) {a b : ℕ} (hab : a + b = r)
    (C : Matrix (Fin a) (Fin b) (F v)) (hC : ∀ i j, C i j ∈ O v) :
    blockUnipotent hab C ∈ GeneralLinearGroup.integralSubgroup (Fin r) (O v) := by
  let C₀ : Matrix (Fin a) (Fin b) (O v) := Matrix.of fun i j => ⟨C i j, hC i j⟩
  let g := blockUnipotent hab C₀
  have hg : Matrix.GeneralLinearGroup.map (O v).subtype g = blockUnipotent hab C := by
    rw [map_blockUnipotent]
    rfl
  rw [← hg, GeneralLinearGroup.mem_integralSubgroup]
  exact ⟨fun i j => (g.val i j).property, fun i j => by
    rw [← map_inv]
    exact (g⁻¹.val i j).property⟩

omit [NeZero n] in
private theorem inv_degree_mem_integralRing (v : V) (hv : v ∈ kpNumberFieldTamePlaces n) :
    (n : F v)⁻¹ ∈ O v := by
  rcases v with v | v
  · let E := (NumberField.HeightOneSpectrum.adicAbv K v).Completion
    have hv' : NumberField.HeightOneSpectrum.adicAbv K v (n : K) = 1 := hv
    apply (mem_kpNumberFieldIntegralRings_iff_norm v _).mpr
    change ‖(n : E)⁻¹‖ ≤ 1
    rw [norm_inv, ← map_natCast (algebraMap K E) n,
      KTheory.norm_algebraMap_finitePlaceCompletion, hv', inv_one]
  · exact False.elim hv

private theorem kpLocalUpperUnipotentLift_blockUnipotent_mem_liftedLevel (v : V)
    (hv : v ∈ kpNumberFieldTamePlaces n) {a b : ℕ} (hab : a + b = r)
    (C : Matrix (Fin a) (Fin b) (F v)) (hC : ∀ i j, C i j ∈ O v) :
    kpLocalUpperUnipotentLift D hA v
      (blockUpperUnipotentHom hab (Multiplicative.ofAdd C)) ∈ D.liftedLevel v := by
  let B := (n : F v)⁻¹ • C
  have hB : Multiplicative.ofAdd B ^ n = Multiplicative.ofAdd C := by
    change n • B = C
    rw [← Nat.cast_smul_eq_nsmul (F v), show B = (n : F v)⁻¹ • C from rfl, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_smul]
  have hb : blockUnipotent hab B ∈ adelicTameLinearLevel O (kpNumberFieldTamePlaces n) r v := by
    rw [adelicTameLinearLevel, ite_eq_left hv]
    exact blockUnipotent_mem_integralSubgroup v hab B (fun i j =>
      (O v).mul_mem (inv_degree_mem_integralRing v hv) (hC i j))
  let b := D.levelLift v ⟨_, hb⟩
  let L := (kpLocalUpperUnipotentLift D hA v).comp (blockUpperUnipotentHom hab)
  have hp : projection (D.localCocycle v) (L (Multiplicative.ofAdd B)) =
      projection (D.localCocycle v) b :=
    projection_kpLocalUpperUnipotentLift D hA v _
  have hpow := pow_eq_of_map_eq_of_central_kernel n (projection (D.localCocycle v))
    (D.localCocycle v).ker_projection_le_center ((D.localCocycle v).ker_projection_pow n hA) hp
  rw [← map_pow L, hB] at hpow
  change L (Multiplicative.ofAdd C) ∈ D.liftedLevel v
  rw [hpow]
  exact pow_mem (show b ∈ D.liftedLevel v from ⟨⟨_, hb⟩, rfl⟩) n

/-- At a tame place the canonical lift of an integral unipotent matrix belongs to the lifted
integral level. -/
theorem kpLocalUpperUnipotentLift_mem_liftedLevel (v : V) (hv : v ∈ kpNumberFieldTamePlaces n)
    (u : upperUnipotent r (F v))
    (hu : u.val ∈ adelicTameLinearLevel O (kpNumberFieldTamePlaces n) r v) :
    kpLocalUpperUnipotentLift D hA v u ∈ D.liftedLevel v := by
  rw [adelicTameLinearLevel, ite_eq_left hv, GeneralLinearGroup.mem_integralSubgroup] at hu
  exact upperUnipotent_mem_of_blockUnipotent (O v).toAddSubgroup
    ((D.liftedLevel v).toSubmonoid.comap (kpLocalUpperUnipotentLift D hA v))
    (kpLocalUpperUnipotentLift_blockUnipotent_mem_liftedLevel D hA v hv) u
    (fun i j _ => hu.1 i j)

end Cover

end Langlands.KazhdanPatterson
