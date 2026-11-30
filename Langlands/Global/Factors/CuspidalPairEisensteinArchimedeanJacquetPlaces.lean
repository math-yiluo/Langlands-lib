import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetComparison
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanLocalJacquetStatement
import Langlands.Global.Factors.CuspidalPairEisensteinOneplaceLaw
import Langlands.Global.Factors.CuspidalPairEisensteinOneplace
import Langlands.LinearAlgebra.TriangularUnitary
import Langlands.Global.AdelicGLInverseTranspose

/-! # Archimedean components of the two-block Jacquet data

The real and complex components of the archimedean matrix groups commute with the block Weyl
representative, the exchanged radical, the Levi embedding, the unipotent radical and the
standard compact subgroup. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open scoped Matrix.Norms.Operator CategoryTheory.MonObj

namespace Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet

open NumberField Automorphic RankinSelbergGlobal InfinitePlaceFamily Oneplace AdelicBlockParabolic
  PrimitiveAdelicHeight

variable {F : Type u} [Field F] [NumberField F]

set_option linter.unusedSectionVars false

local notation "RP" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "CP" => {v : InfinitePlace F // InfinitePlace.IsComplex v}

/-- The real coordinate of the archimedean adeles at a real place. -/
def realPlaceHom (v : RP) : InfiniteAdeleRing F →+* ℝ :=
  ((Pi.evalRingHom (fun _ : RP => ℝ) v).comp (RingHom.fst _ _)).comp
    (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom

/-- The complex coordinate of the archimedean adeles at a complex place. -/
def complexPlaceHom (w : CP) : InfiniteAdeleRing F →+* ℂ :=
  ((Pi.evalRingHom (fun _ : CP => ℂ) w).comp (RingHom.snd _ _)).comp
    (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom

theorem realComponent_eq_map (n : ℕ) (v : RP) (g : InfiniteAdelicGL F n) :
    realComponent n v g = Matrix.GeneralLinearGroup.map (realPlaceHom v) g := by
  apply Units.ext
  rfl

theorem complexComponent_eq_map (n : ℕ) (w : CP) (g : InfiniteAdelicGL F n) :
    complexComponent n w g = Matrix.GeneralLinearGroup.map (complexPlaceHom w) g := by
  apply Units.ext
  rfl

theorem realComponent_mul (n : ℕ) (v : RP) (g h : InfiniteAdelicGL F n) :
    realComponent n v (g * h) = realComponent n v g * realComponent n v h := by
  simp only [realComponent_eq_map, map_mul]

theorem complexComponent_mul (n : ℕ) (w : CP) (g h : InfiniteAdelicGL F n) :
    complexComponent n w (g * h) = complexComponent n w g * complexComponent n w h := by
  simp only [complexComponent_eq_map, map_mul]

theorem map_map_GL {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S)
    (g : S →+* T) {n : ℕ} (x : Langlands.GeneralLinear n R) :
    Matrix.GeneralLinearGroup.map g (Matrix.GeneralLinearGroup.map f x) =
      Matrix.GeneralLinearGroup.map (g.comp f) x := by
  apply Units.ext
  rfl

variable (r t : ℕ)

/-- The archimedean matrix at a real place. -/
def realMatrixComponent (v : RP) {a b : ℕ} (X : Matrix (Fin a) (Fin b) (InfiniteAdeles F)) :
    Matrix (Fin a) (Fin b) ℝ :=
  X.map (realPlaceHom v)

/-- The archimedean matrix at a complex place. -/
def complexMatrixComponent (w : CP) {a b : ℕ} (X : Matrix (Fin a) (Fin b) (InfiniteAdeles F)) :
    Matrix (Fin a) (Fin b) ℂ :=
  X.map (complexPlaceHom w)

theorem realComponent_openCellWeyl (v : RP) :
    realComponent (r + t + 2) v (AdelicGL.infinite F (r + t + 2) (openCellWeyl F r t)) =
      LocalJacquet.openCellWeyl ℝ r t := by
  rw [realComponent_eq_map, infinite_eq_map, map_map_GL, openCellWeyl]
  exact (map_reindex _ _ _).trans (congrArg _ (map_blockWeyl _ _ _))

theorem complexComponent_openCellWeyl (w : CP) :
    complexComponent (r + t + 2) w (AdelicGL.infinite F (r + t + 2) (openCellWeyl F r t)) =
      LocalJacquet.openCellWeyl ℂ r t := by
  rw [complexComponent_eq_map, infinite_eq_map, map_map_GL, openCellWeyl]
  exact (map_reindex _ _ _).trans (congrArg _ (map_blockWeyl _ _ _))

theorem realComponent_openCellUnipotent (v : RP)
    (X : Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)) :
    realComponent (r + t + 2) v
        (AdelicGL.infinite F (r + t + 2) (openCellUnipotent F r t (archimedeanMatrix F r t X))) =
      LocalJacquet.openCellUnipotent ℝ r t (realMatrixComponent v X) := by
  rw [realComponent_eq_map, infinite_eq_map, map_map_GL, openCellUnipotent]
  exact (map_reindex _ _ _).trans (congrArg _ (map_intertwiningUnipotent _ _ _ _))

theorem complexComponent_openCellUnipotent (w : CP)
    (X : Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)) :
    complexComponent (r + t + 2) w
        (AdelicGL.infinite F (r + t + 2) (openCellUnipotent F r t (archimedeanMatrix F r t X))) =
      LocalJacquet.openCellUnipotent ℂ r t (complexMatrixComponent w X) := by
  rw [complexComponent_eq_map, infinite_eq_map, map_map_GL, openCellUnipotent]
  exact (map_reindex _ _ _).trans (congrArg _ (map_intertwiningUnipotent _ _ _ _))

/-- The Levi components at a real place. -/
def realLevi (v : RP) (m : InfiniteLevi F (blockShape r t)) : (blockShape r t).Levi ℝ :=
  fun i => Matrix.GeneralLinearGroup.map (realPlaceHom v) (m i)

/-- The Levi components at a complex place. -/
def complexLevi (w : CP) (m : InfiniteLevi F (blockShape r t)) : (blockShape r t).Levi ℂ :=
  fun i => Matrix.GeneralLinearGroup.map (complexPlaceHom w) (m i)

theorem realComponent_leviEmbedding (v : RP) (m : InfiniteLevi F (blockShape r t)) :
    realComponent (r + t + 2) v ((blockShape r t).leviEmbedding (InfiniteAdeleRing F) m) =
      (blockShape r t).leviEmbedding ℝ (realLevi r t v m) := by
  rw [realComponent_eq_map, map_leviEmbedding]
  rfl

theorem complexComponent_leviEmbedding (w : CP) (m : InfiniteLevi F (blockShape r t)) :
    complexComponent (r + t + 2) w ((blockShape r t).leviEmbedding (InfiniteAdeleRing F) m) =
      (blockShape r t).leviEmbedding ℂ (complexLevi r t w m) := by
  rw [complexComponent_eq_map, map_leviEmbedding]
  rfl

theorem map_mem_unipotentSubgroup {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (B : GeneralLinear.BlockShape n) {g : Langlands.GeneralLinear n R}
    (hg : g ∈ B.unipotentSubgroup R) :
    Matrix.GeneralLinearGroup.map f g ∈ B.unipotentSubgroup S := by
  rw [GeneralLinear.BlockShape.mem_unipotentSubgroup_iff] at hg ⊢
  obtain ⟨hp, hd⟩ := hg
  rw [GeneralLinear.BlockShape.mem_parabolic_iff] at hp ⊢
  refine ⟨fun i j a b hji => ?_, fun i a b => ?_⟩
  · change f (g (B.index i a) (B.index j b)) = 0
    rw [hp i j a b hji, map_zero]
  · change f (g (B.index i a) (B.index i b)) = _
    rw [hd i a b, apply_ite f, map_one, map_zero]

theorem realComponent_mem_unitaryCompact (n : ℕ) (v : RP) {k : InfiniteAdelicGL F n}
    (hk : k ∈ standardInfiniteCompact F n) :
    realComponent n v k ∈ Archimedean.unitaryCompact ℝ n :=
  ((mem_standardInfiniteCompact_iff F n k).1 hk).1 v

theorem complexComponent_mem_unitaryCompact (n : ℕ) (w : CP) {k : InfiniteAdelicGL F n}
    (hk : k ∈ standardInfiniteCompact F n) :
    complexComponent n w k ∈ Archimedean.unitaryCompact ℂ n :=
  ((mem_standardInfiniteCompact_iff F n k).1 hk).2 w

section Norms

open InfinitePlace.Completion
open scoped Classical

theorem norm_realPlaceHom (v : RP) (x : InfiniteAdeleRing F) :
    ‖realPlaceHom v x‖ = ‖x v.1‖ :=
  (isometry_extensionEmbeddingOfIsReal v.2).norm_map_of_map_zero (map_zero _) _

theorem norm_complexPlaceHom (w : CP) (x : InfiniteAdeleRing F) :
    ‖complexPlaceHom w x‖ = ‖x w.1‖ :=
  (isometry_extensionEmbedding w.1).norm_map_of_map_zero (map_zero _) _

theorem normalizedAbs_real (x : ℝ) : LocalJacquet.normalizedAbs ℝ x = ‖x‖ := by
  simp [LocalJacquet.normalizedAbs]

theorem normalizedAbs_complex (x : ℂ) : LocalJacquet.normalizedAbs ℂ x = ‖x‖ ^ 2 := by
  simp [LocalJacquet.normalizedAbs, Complex.finrank_real_complex]

/-- The archimedean determinant norm is the product of the local normalized absolute values of
the determinants of the real and complex components. -/
theorem infiniteDeterminantNorm_eq_prod (n : ℕ) (g : InfiniteAdelicGL F n) :
    ((AdelicBlockDeterminantCharacter.infiniteDeterminantNorm F n g : NNReal) : ℝ) =
      (∏ v : RP, LocalJacquet.normalizedAbs ℝ (realComponent n v g).val.det) *
        ∏ w : CP, LocalJacquet.normalizedAbs ℂ (complexComponent n w g).val.det := by
  change ((IdeleAbsoluteValue.infinite F (Matrix.GeneralLinearGroup.det g) : NNReal) : ℝ) = _
  rw [IdeleAbsoluteValue.coe_infinite, InfinitePlace.prod_eq_prod_mul_prod]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [InfinitePlace.mult_isReal, pow_one, normalizedAbs_real, realComponent_eq_map]
    change _ = ‖((realPlaceHom v).mapMatrix g.val).det‖
    rw [← RingHom.map_det, norm_realPlaceHom]
    rfl
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [InfinitePlace.mult_isComplex, normalizedAbs_complex, complexComponent_eq_map]
    change _ = ‖((complexPlaceHom w).mapMatrix g.val).det‖ ^ 2
    rw [← RingHom.map_det, norm_complexPlaceHom]
    rfl

theorem determinantNorm_pair_one (n : ℕ) (g : InfiniteAdelicGL F n) :
    AdelicBlockDeterminantCharacter.determinantNorm F n (AdelicGL.pair F n g 1) =
      AdelicBlockDeterminantCharacter.infiniteDeterminantNorm F n g := by
  rw [AdelicBlockDeterminantCharacter.determinantNorm_split, AdelicGL.infinite_pair,
    AdelicGL.finite_pair, map_one, mul_one]

/-- The modulus of `P` at an archimedean Levi element with identity finite component is the
product of the local moduli at the real and complex places. -/
theorem leviCharacter_leviPair_one (m : InfiniteLevi F (blockShape r t)) :
    ((AdelicBlockDeterminantCharacter.leviCharacter F (blockShape r t)
        (AdelicBlockParabolic.leviPair F (blockShape r t) m 1) : NNReal) : ℝ) =
      (∏ v : RP, LocalJacquet.leviModulus ℝ r t (realLevi r t v m)) *
        ∏ w : CP, LocalJacquet.leviModulus ℂ r t (complexLevi r t w m) := by
  rw [AdelicBlockDeterminantCharacter.leviCharacter_apply]
  have hfilter0 : (Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j)) = {1} := by decide
  have hfilter1 : (Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) < j)) = ∅ := by decide
  change ((∏ i : Fin 2, ∏ j ∈ Finset.univ.filter (fun j => i < j),
    AdelicBlockDeterminantCharacter.determinantNorm F ((blockShape r t).size i)
        ((AdelicBlockParabolic.leviPair F (blockShape r t) m 1) i) ^ (blockShape r t).size j /
      AdelicBlockDeterminantCharacter.determinantNorm F ((blockShape r t).size j)
        ((AdelicBlockParabolic.leviPair F (blockShape r t) m 1) j) ^ (blockShape r t).size i : NNRealˣ) : ℝ) = _
  rw [Fin.prod_univ_two, hfilter0, hfilter1, Finset.prod_singleton, Finset.prod_empty, mul_one]
  change ((AdelicBlockDeterminantCharacter.determinantNorm F ((blockShape r t).size (0 : Fin 2))
        (AdelicGL.pair F ((blockShape r t).size (0 : Fin 2)) (m (0 : Fin 2)) 1) ^ (t + 1) /
      AdelicBlockDeterminantCharacter.determinantNorm F ((blockShape r t).size (1 : Fin 2))
        (AdelicGL.pair F ((blockShape r t).size (1 : Fin 2)) (m (1 : Fin 2)) 1) ^ (r + 1) : NNRealˣ) : ℝ) = _
  rw [determinantNorm_pair_one, determinantNorm_pair_one]
  push_cast
  rw [infiniteDeterminantNorm_eq_prod, infiniteDeterminantNorm_eq_prod]
  simp only [LocalJacquet.leviModulus, realLevi, complexLevi, ← realComponent_eq_map,
    ← complexComponent_eq_map, Finset.prod_div_distrib, Finset.prod_pow, mul_pow]
  ring

theorem normalizedAbs_nonneg {K : Type} [RCLike K] (x : K) :
    0 ≤ LocalJacquet.normalizedAbs K x :=
  pow_nonneg (norm_nonneg x) _

theorem normalizedAbs_pos {K : Type} [RCLike K] {x : K} (hx : x ≠ 0) :
    0 < LocalJacquet.normalizedAbs K x :=
  pow_pos (norm_pos_iff.mpr hx) _

theorem leviModulus_pos {K : Type} [RCLike K] (m : (blockShape r t).Levi K) :
    0 < LocalJacquet.leviModulus K r t m := by
  unfold LocalJacquet.leviModulus
  apply div_pos <;> apply pow_pos <;> apply normalizedAbs_pos <;>
    exact ((m _).isUnit.map Matrix.detMonoidHom).ne_zero

/-- The positive half `δ_P^(1/2)` of the modulus at an archimedean Levi element with identity
finite component is the product of the square roots of the local moduli. -/
theorem leviHalfCharacter_leviPair_one (m : InfiniteLevi F (blockShape r t)) :
    (AdelicBlockDeterminantCharacter.leviHalfCharacter F (blockShape r t)
        (AdelicBlockParabolic.leviPair F (blockShape r t) m 1) : ℂ) =
      (((∏ v : RP, Real.sqrt (LocalJacquet.leviModulus ℝ r t (realLevi r t v m))) *
        ∏ w : CP, Real.sqrt (LocalJacquet.leviModulus ℂ r t (complexLevi r t w m)) : ℝ) : ℂ) := by
  rw [AdelicBlockDeterminantCharacter.coe_leviHalfCharacter, Real.coe_sqrt,
    leviCharacter_leviPair_one,
    Real.sqrt_mul (Finset.prod_nonneg fun v _ => (leviModulus_pos r t _).le),
    Real.sqrt_prod _ fun v _ => (leviModulus_pos r t _).le,
    Real.sqrt_prod _ fun w _ => (leviModulus_pos r t _).le]

end Norms

section Assembly

/-- Every element of `GL_N(K)` is a product `p k` with `p` in the block parabolic and `k`
unitary (the Iwasawa decomposition). -/
theorem localParabolicFactor_exists {K : Type} [RCLike K] (g : Langlands.GeneralLinear (r + t + 2) K) :
    ∃ p : (blockShape r t).parabolic K, ∃ k ∈ Archimedean.unitaryCompact K (r + t + 2),
      p.val * k = g := by
  obtain ⟨b, u, hb, hbu, hu, hg⟩ :=
    Langlands.LinearAlgebra.TriangularUnitary.exists_upperTriangular_mul_unitary g.val g.isUnit
  have huu : IsUnit u := ⟨Unitary.toUnits ⟨u, hu⟩, rfl⟩
  refine ⟨⟨hbu.unit, (blockShape r t).upperTriangularSubgroup_le_parabolic K hb⟩, huu.unit,
    hu, Units.ext hg.symm⟩

/-- The local height at a factorization chosen by its definition. -/
theorem localHeightPower_eq_choose {K : Type} [RCLike K] (s : ℂ)
    (g : Langlands.GeneralLinear (r + t + 2) K) :
    LocalJacquet.heightPower K r t s g = Complex.exp (s / ((r + t + 2 : ℕ) : ℂ) *
      (Real.log (LocalJacquet.leviModulus K r t
        ((blockShape r t).leviProjection K (localParabolicFactor_exists r t g).choose)) : ℂ)) := by
  unfold LocalJacquet.heightPower
  rw [dite_eq_left_of_eq_true (eq_true (localParabolicFactor_exists r t g))]

variable {r t}

/-- Assemble local matrices at the real and complex places into an archimedean matrix. -/
def assemble (n : ℕ) (a : RP → Langlands.GeneralLinear n ℝ) (b : CP → Langlands.GeneralLinear n ℂ) :
    InfiniteAdelicGL F n :=
  (archimedeanGLCoordinates F n).symm (placeGL F n (a, b))

theorem realComponent_assemble (n : ℕ) (a : RP → Langlands.GeneralLinear n ℝ)
    (b : CP → Langlands.GeneralLinear n ℂ) (v : RP) :
    realComponent n v (assemble n a b) = a v := by
  unfold realComponent assemble
  rw [ContinuousMulEquiv.apply_symm_apply]
  apply Units.ext
  rfl

theorem complexComponent_assemble (n : ℕ) (a : RP → Langlands.GeneralLinear n ℝ)
    (b : CP → Langlands.GeneralLinear n ℂ) (w : CP) :
    complexComponent n w (assemble n a b) = b w := by
  unfold complexComponent assemble
  rw [ContinuousMulEquiv.apply_symm_apply]
  apply Units.ext
  rfl

theorem ext_components {n : ℕ} {g h : InfiniteAdelicGL F n}
    (hr : ∀ v, realComponent n v g = realComponent n v h)
    (hc : ∀ w, complexComponent n w g = complexComponent n w h) : g = h :=
  (archimedeanGLCoordinates F n).injective (ArchimedeanGL.archimedeanGL_ext_places hr hc)

theorem eq_of_placeHom {x y : InfiniteAdeleRing F} (hr : ∀ v, realPlaceHom v x = realPlaceHom v y)
    (hc : ∀ w, complexPlaceHom w x = complexPlaceHom w y) : x = y :=
  (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective (Prod.ext (funext hr) (funext hc))

theorem realComponent_apply (n : ℕ) (v : RP) (g : InfiniteAdelicGL F n) (i j : Fin n) :
    (realComponent n v g).val i j = realPlaceHom v (g.val i j) := by
  rw [realComponent_eq_map]
  rfl

theorem complexComponent_apply (n : ℕ) (w : CP) (g : InfiniteAdelicGL F n) (i j : Fin n) :
    (complexComponent n w g).val i j = complexPlaceHom w (g.val i j) := by
  rw [complexComponent_eq_map]
  rfl

theorem mem_parabolic_of_components {g : InfiniteAdelicGL F (r + t + 2)}
    (hr : ∀ v, realComponent (r + t + 2) v g ∈ (blockShape r t).parabolic ℝ)
    (hc : ∀ w, complexComponent (r + t + 2) w g ∈ (blockShape r t).parabolic ℂ) :
    g ∈ (blockShape r t).parabolic (InfiniteAdeleRing F) := by
  rw [GeneralLinear.BlockShape.mem_parabolic_iff]
  intro i j a b hji
  apply eq_of_placeHom
  · intro v
    rw [map_zero, ← realComponent_apply]
    exact ((blockShape r t).mem_parabolic_iff ℝ _).mp (hr v) i j a b hji
  · intro w
    rw [map_zero, ← complexComponent_apply]
    exact ((blockShape r t).mem_parabolic_iff ℂ _).mp (hc w) i j a b hji

theorem mem_standardInfiniteCompact_of_components {n : ℕ} {g : InfiniteAdelicGL F n}
    (hr : ∀ v, realComponent n v g ∈ Archimedean.unitaryCompact ℝ n)
    (hc : ∀ w, complexComponent n w g ∈ Archimedean.unitaryCompact ℂ n) :
    g ∈ standardInfiniteCompact F n :=
  (mem_standardInfiniteCompact_iff F n g).2 ⟨hr, hc⟩

end Assembly

section Height

open scoped Classical

variable {r t}

theorem realLevi_leviProjection (v : RP) (q : (blockShape r t).parabolic (InfiniteAdeleRing F))
    (hq : realComponent (r + t + 2) v q.val ∈ (blockShape r t).parabolic ℝ) :
    realLevi r t v ((blockShape r t).leviProjection (InfiniteAdeleRing F) q) =
      (blockShape r t).leviProjection ℝ ⟨_, hq⟩ := by
  funext i
  apply Units.ext
  ext a b
  rfl

theorem complexLevi_leviProjection (w : CP) (q : (blockShape r t).parabolic (InfiniteAdeleRing F))
    (hq : complexComponent (r + t + 2) w q.val ∈ (blockShape r t).parabolic ℂ) :
    complexLevi r t w ((blockShape r t).leviProjection (InfiniteAdeleRing F) q) =
      (blockShape r t).leviProjection ℂ ⟨_, hq⟩ := by
  funext i
  apply Units.ext
  ext a b
  rfl

theorem ofInfinite_eq_pair (n : ℕ) (g : InfiniteAdelicGL F n) :
    AdelicGL.ofInfinite F n g = AdelicGL.pair F n g 1 := by
  rw [← AdelicGL.pair_projections F n (AdelicGL.ofInfinite F n g), AdelicGL.infinite_ofInfinite,
    AdelicGL.finite_ofInfinite]

/-- The global height at an archimedean point with identity finite component is the product of
the local heights at the real and complex places. -/
theorem heightPower_ofInfinite (s : ℂ) (g : InfiniteAdelicGL F (r + t + 2)) :
    heightPower F r t s (AdelicGL.ofInfinite F (r + t + 2) g) =
      (∏ v : RP, LocalJacquet.heightPower ℝ r t s (realComponent (r + t + 2) v g)) *
        ∏ w : CP, LocalJacquet.heightPower ℂ r t s (complexComponent (r + t + 2) w g) := by
  let pR : RP → (blockShape r t).parabolic ℝ := fun v =>
    (localParabolicFactor_exists r t (realComponent (r + t + 2) v g)).choose
  let pC : CP → (blockShape r t).parabolic ℂ := fun w =>
    (localParabolicFactor_exists r t (complexComponent (r + t + 2) w g)).choose
  have hR : ∀ v, ∃ k ∈ Archimedean.unitaryCompact ℝ (r + t + 2),
      (pR v).val * k = realComponent (r + t + 2) v g := fun v =>
    (localParabolicFactor_exists r t (realComponent (r + t + 2) v g)).choose_spec
  have hC : ∀ w, ∃ k ∈ Archimedean.unitaryCompact ℂ (r + t + 2),
      (pC w).val * k = complexComponent (r + t + 2) w g := fun w =>
    (localParabolicFactor_exists r t (complexComponent (r + t + 2) w g)).choose_spec
  choose kR hkR hpkR using hR
  choose kC hkC hpkC using hC
  let pI := assemble (r + t + 2) (fun v => (pR v).val) (fun w => (pC w).val)
  have hpIR : ∀ v, realComponent (r + t + 2) v pI ∈ (blockShape r t).parabolic ℝ := fun v => by
    rw [realComponent_assemble]; exact (pR v).2
  have hpIC : ∀ w, complexComponent (r + t + 2) w pI ∈ (blockShape r t).parabolic ℂ := fun w => by
    rw [complexComponent_assemble]; exact (pC w).2
  have hpI : pI ∈ (blockShape r t).parabolic (InfiniteAdeleRing F) :=
    mem_parabolic_of_components hpIR hpIC
  let kI := assemble (r + t + 2) kR kC
  have hkI : kI ∈ standardInfiniteCompact F (r + t + 2) :=
    mem_standardInfiniteCompact_of_components
      (fun v => by rw [realComponent_assemble]; exact hkR v)
      (fun w => by rw [complexComponent_assemble]; exact hkC w)
  have hg : pI * kI = g := ext_components
    (fun v => by rw [realComponent_mul, realComponent_assemble, realComponent_assemble, hpkR v])
    (fun w => by rw [complexComponent_mul, complexComponent_assemble, complexComponent_assemble,
      hpkC w])
  let q : (blockShape r t).parabolic (InfiniteAdeleRing F) := ⟨pI, hpI⟩
  let p : Full F (blockShape r t) := AdelicBlockParabolic.pair F (blockShape r t) q 1
  have hk : AdelicGL.ofInfinite F (r + t + 2) kI ∈ standardCompact F (r + t + 2) :=
    (mem_standardCompact_iff F (r + t + 2) _).2
      ⟨by rw [AdelicGL.infinite_ofInfinite]; exact hkI,
        by rw [AdelicGL.finite_ofInfinite]; exact (FiniteAdelicGL.standardIntegral F _).one_mem⟩
  have hpk : p.val * AdelicGL.ofInfinite F (r + t + 2) kI = AdelicGL.ofInfinite F (r + t + 2) g := by
    apply AdelicGL.ext_infinite_finite
    · rw [map_mul, AdelicBlockParabolic.pair_val, AdelicGL.infinite_pair, AdelicGL.infinite_ofInfinite,
        AdelicGL.infinite_ofInfinite]
      exact hg
    · rw [map_mul, AdelicBlockParabolic.pair_val, AdelicGL.finite_pair, AdelicGL.finite_ofInfinite,
        AdelicGL.finite_ofInfinite, mul_one]
      rfl
  rw [heightPower_eq s p hk hpk]
  have hchar : AdelicBlockDeterminantCharacter.parabolicCharacter F (blockShape r t) p =
      AdelicBlockDeterminantCharacter.leviCharacter F (blockShape r t)
        (AdelicBlockParabolic.leviPair F (blockShape r t)
          ((blockShape r t).leviProjection (InfiniteAdeleRing F) q) 1) := by
    change AdelicBlockDeterminantCharacter.leviCharacter F (blockShape r t)
      ((blockShape r t).leviProjection (AdeleRing (𝓞 F) F) p) = _
    rw [AdelicBlockParabolic.leviProjection_pair, map_one]
  rw [hchar, leviCharacter_leviPair_one]
  have hLR : ∀ v, realLevi r t v ((blockShape r t).leviProjection (InfiniteAdeleRing F) q) =
      (blockShape r t).leviProjection ℝ (pR v) := fun v => by
    rw [realLevi_leviProjection v q (hpIR v)]
    congr 1
    exact Subtype.ext (realComponent_assemble _ _ _ v)
  have hLC : ∀ w, complexLevi r t w ((blockShape r t).leviProjection (InfiniteAdeleRing F) q) =
      (blockShape r t).leviProjection ℂ (pC w) := fun w => by
    rw [complexLevi_leviProjection w q (hpIC w)]
    congr 1
    exact Subtype.ext (complexComponent_assemble _ _ _ w)
  simp only [hLR, hLC, localHeightPower_eq_choose]
  have hposR : ∀ v ∈ (Finset.univ : Finset RP),
      LocalJacquet.leviModulus ℝ r t ((blockShape r t).leviProjection ℝ (pR v)) ≠ 0 :=
    fun v _ => (leviModulus_pos r t _).ne'
  have hposC : ∀ w ∈ (Finset.univ : Finset CP),
      LocalJacquet.leviModulus ℂ r t ((blockShape r t).leviProjection ℂ (pC w)) ≠ 0 :=
    fun w _ => (leviModulus_pos r t _).ne'
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr hposR) (Finset.prod_ne_zero_iff.mpr hposC),
    Real.log_prod hposR, Real.log_prod hposC]
  push_cast
  rw [mul_add, Complex.exp_add, Finset.mul_sum, Finset.mul_sum, Complex.exp_sum, Complex.exp_sum]

end Height

section Integrand

open scoped Classical
open HeckeFunctionalEquation LocalFactor.Archimedean

variable {r t}

theorem localPhase_real (v : RP) (X : Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)) :
    ∑ i : Fin (r + t + 1),
        ((LocalJacquet.openCellUnipotent ℝ r t (realMatrixComponent v X) :
          Langlands.GeneralLinear (r + t + 2) ℝ) : Matrix _ _ ℝ) i.castSucc i.succ =
      realPlaceHom v (X (Fin.last t) 0) := by
  rw [← realComponent_openCellUnipotent]
  simp only [realComponent_apply]
  rw [← map_sum]
  congr 1
  have h := congrArg Prod.fst (openCellUnipotent_superdiagonal_sum F r t (archimedeanMatrix F r t X))
  rw [Prod.fst_sum] at h
  exact h

theorem localPhase_complex (w : CP) (X : Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)) :
    ∑ i : Fin (r + t + 1),
        ((LocalJacquet.openCellUnipotent ℂ r t (complexMatrixComponent w X) :
          Langlands.GeneralLinear (r + t + 2) ℂ) : Matrix _ _ ℂ) i.castSucc i.succ =
      complexPlaceHom w (X (Fin.last t) 0) := by
  rw [← complexComponent_openCellUnipotent]
  simp only [complexComponent_apply]
  rw [← map_sum]
  congr 1
  have h := congrArg Prod.fst (openCellUnipotent_superdiagonal_sum F r t (archimedeanMatrix F r t X))
  rw [Prod.fst_sum] at h
  exact h

theorem addChar_map_sum {A M I : Type*} [AddCommMonoid A] [CommMonoid M] (ψ : AddChar A M)
    (s : Finset I) (f : I → A) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, ih, Finset.prod_insert ha]

/-- A standard character at an archimedean adele with vanishing finite component is the
product of its local components. -/
theorem character_archimedean (ψ : AddChar (Adeles F) ℂ)
    (hψ : IsStandardAdditiveCharacter F ψ) (aR : RP → ℝˣ)
    (haR : ∀ v, IsRealAdditiveComponent
      (CuspidalPairEisensteinLocalNumerator.unitaryCharacter ψ hψ) v.1 v.2 (aR v))
    (aC : CP → ℂˣ) (haC : ∀ w, IsComplexAdditiveComponent
      (CuspidalPairEisensteinLocalNumerator.unitaryCharacter ψ hψ) w.1 w.2 (aC w))
    (x : InfiniteAdeles F) :
    ψ ((x, 0) : Adeles F) =
      (∏ v : RP, (realScaledCharacter (aR v)).complex (realPlaceHom v x)) *
        ∏ w : CP, (complexScaledCharacter (aC w)).complex (complexPlaceHom w x) := by
  have hx : ((x, 0) : Adeles F) =
      ∑ u : InfinitePlace F, ((Pi.single u (x u) : InfiniteAdeles F), (0 : FiniteAdeles F)) := by
    apply Prod.ext
    · change x = (∑ u : InfinitePlace F, ((Pi.single u (x u) : InfiniteAdeles F),
        (0 : FiniteAdeles F))).1
      rw [Prod.fst_sum]
      exact (Finset.univ_sum_single x).symm
    · change (0 : FiniteAdeles F) = (∑ u : InfinitePlace F, ((Pi.single u (x u) : InfiniteAdeles F),
        (0 : FiniteAdeles F))).2
      rw [Prod.snd_sum, Finset.sum_const_zero]
  rw [hx, addChar_map_sum, InfinitePlace.prod_eq_prod_mul_prod]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    have h := haR v (x v.1)
    have h' := congrArg (fun z : Circle => (z : ℂ)) h
    exact h'
  · refine Finset.prod_congr rfl fun w _ => ?_
    have h := haC w (x w.1)
    have h' := congrArg (fun z : Circle => (z : ℂ)) h
    exact h'

theorem realComponent_openCell (v : RP)
    (X : Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)) :
    realComponent (r + t + 2) v (AdelicGL.infinite F (r + t + 2)
        (openCellWeyl F r t * openCellUnipotent F r t (archimedeanMatrix F r t X))) =
      LocalJacquet.openCellWeyl ℝ r t *
        LocalJacquet.openCellUnipotent ℝ r t (realMatrixComponent v X) := by
  rw [map_mul, realComponent_mul, realComponent_openCellWeyl, realComponent_openCellUnipotent]

theorem complexComponent_openCell (w : CP)
    (X : Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)) :
    complexComponent (r + t + 2) w (AdelicGL.infinite F (r + t + 2)
        (openCellWeyl F r t * openCellUnipotent F r t (archimedeanMatrix F r t X))) =
      LocalJacquet.openCellWeyl ℂ r t *
        LocalJacquet.openCellUnipotent ℂ r t (complexMatrixComponent w X) := by
  rw [map_mul, complexComponent_mul, complexComponent_openCellWeyl,
    complexComponent_openCellUnipotent]

/-- The archimedean Jacquet integrand of a product of local functions is the product of the
local Jacquet integrands at the components of the archimedean matrix. -/
theorem jacquetIntegrand_placeProduct (ψ : AddChar (Adeles F) ℂ)
    (hψ : IsStandardAdditiveCharacter F ψ) (aR : RP → ℝˣ)
    (haR : ∀ v, IsRealAdditiveComponent
      (CuspidalPairEisensteinLocalNumerator.unitaryCharacter ψ hψ) v.1 v.2 (aR v))
    (aC : CP → ℂˣ) (haC : ∀ w, IsComplexAdditiveComponent
      (CuspidalPairEisensteinLocalNumerator.unitaryCharacter ψ hψ) w.1 w.2 (aC w))
    (fR : RP → Langlands.GeneralLinear (r + t + 2) ℝ → ℂ)
    (fC : CP → Langlands.GeneralLinear (r + t + 2) ℂ → ℂ) (s : ℂ)
    (X : Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)) :
    jacquetIntegrand ψ (placeProduct (r + t + 2) fR fC) s X =
      (∏ v : RP, LocalJacquet.jacquetIntegrand ℝ r t
          (fun x => (realScaledCharacter (aR v)).complex x) (fR v) s (realMatrixComponent v X)) *
        ∏ w : CP, LocalJacquet.jacquetIntegrand ℂ r t
          (fun x => (complexScaledCharacter (aC w)).complex x) (fC w) s
            (complexMatrixComponent w X) := by
  have hphase : ψ (∑ i : Fin (r + t + 1),
      (openCellUnipotent F r t (archimedeanMatrix F r t X) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) (Adeles F)) i.castSucc i.succ) =
      (∏ v : RP, (realScaledCharacter (aR v)).complex (realPlaceHom v (X (Fin.last t) 0))) *
        ∏ w : CP, (complexScaledCharacter (aC w)).complex (complexPlaceHom w (X (Fin.last t) 0)) := by
    rw [openCellUnipotent_superdiagonal_sum]
    exact character_archimedean ψ hψ aR haR aC haC (X (Fin.last t) 0)
  unfold jacquetIntegrand LocalJacquet.jacquetIntegrand placeProduct
  simp only []
  rw [heightPower_ofInfinite, hphase, map_mul (starRingEnd ℂ), map_prod (starRingEnd ℂ),
    map_prod (starRingEnd ℂ)]
  simp only [realComponent_openCell, complexComponent_openCell, localPhase_real,
    localPhase_complex, Finset.prod_mul_distrib]
  ring

end Integrand

end Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet
