import Langlands.Global.Factors.CuspidalPairEisensteinPadicLocalSlice
import Langlands.Group.GL.BlockDeterminant
import Langlands.Representation.Tensor.TensorProductInterchange
import Langlands.Representation.Unramified.SphericalConstituentExistenceProof

/-! # Finite-place sections in Shahidi's normalization -/

noncomputable section

open scoped NNReal TensorProduct

namespace Langlands.Global.CuspidalPairEisenstein.Oneplace

open Automorphic AdelicBlockParabolic FiniteAdelicGL FiniteTensor NumberField PrimitiveAdelicHeight Shahidi

universe u w

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "B" => blockShape r t
local notation "Bv" => Shahidi.UnramifiedSection.shape r t
local notation "N" => (r + t + 2)
local notation "Nv" => (r + 1 + (t + 1))

private abbrev localData (v : FinitePlace F) :=
  (CompletionPadic.padicField v).canonicalTopologicalData

/-- The determinant exponent converting the Shahidi twist to the global height twist. -/
def determinantExponent (r t : ℕ) (s : ℂ) : ℂ :=
  s * (((t + 1 : ℕ) : ℂ) - ((r + 1 : ℕ) : ℂ)) / (2 * ((r + t + 2 : ℕ) : ℂ))

/-- The character `|det y|ᵥ^(s(n-m)/(2N))` relating the two normalizations. -/
def determinantTwist (v : FinitePlace F) (s : ℂ) :
    FiniteLocalGL F Nv v →* ℂˣ :=
  (localData v).determinantComplexPower Nv (determinantExponent r t s)

theorem determinantTwist_apply (v : FinitePlace F) (s : ℂ) (y : FiniteLocalGL F Nv v) :
    (determinantTwist (r := r) (t := t) v s y : ℂ) =
      (((((localData v).determinantNorm Nv y : ℝ≥0) : ℝ) : ℂ) ^
        determinantExponent r t s) :=
  (localData v).determinantComplexPower_apply Nv (determinantExponent r t s) y

theorem determinantTwist_eq_one_of_norm_eq_one (v : FinitePlace F) (s : ℂ)
    {y : FiniteLocalGL F Nv v} (hy : (localData v).determinantNorm Nv y = 1) :
    determinantTwist (r := r) (t := t) v s y = 1 := by
  apply Units.ext
  rw [determinantTwist_apply, hy]
  simp

theorem determinantTwist_eq_one_of_integral (v : FinitePlace F) (s : ℂ)
    {y : FiniteLocalGL F Nv v} (hy : y ∈ FiniteAdelicGL.localIntegral F Nv v) :
    determinantTwist (r := r) (t := t) v s y = 1 := by
  apply determinantTwist_eq_one_of_norm_eq_one
  have h := (FiniteAdelicGL.mem_localIntegral F Nv v y).mp hy
  exact Unramified.SphericalExistence.determinantNorm_eq_one_of_integral _ (localData v) y
    (fun i j => (FiniteAdelicGL.mem_localIntegers_iff_canonical F v _).mp (h.1 i j))
    (fun i j => (FiniteAdelicGL.mem_localIntegers_iff_canonical F v _).mp (h.2 i j))

private theorem detNorm_parabolic (v : FinitePlace F) (p : (Bv).parabolic (FiniteCompletion F v)) :
    let l := (Bv).leviProjection (FiniteCompletion F v) p
    (localData v).determinantNorm Nv p.val =
      (localData v).determinantNorm (r + 1) (l 0) *
        (localData v).determinantNorm (t + 1) (l 1) := by
  let l := (Bv).leviProjection (FiniteCompletion F v) p
  have h := GeneralLinear.determinant_blockParabolic Bv p
  change GeneralLinear.determinant p.val = ∏ i : Fin 2, GeneralLinear.determinant (l i) at h
  rw [Fin.prod_univ_two] at h
  exact (congrArg (localData v).normalizedAbsUnits h).trans (map_mul _ _ _)

private theorem determinantPower_factor {G : Type*} [Group G] (x y : G →* ℝ≥0ˣ) (s : ℂ) :
    complexPower (x ^ (t + 1) * (y ^ (r + 1))⁻¹) (s / ((N : ℕ) : ℂ)) =
      complexPower (x * y) (determinantExponent r t s) *
        (complexPower x (s / 2) * complexPower y (-(s / 2))) := by
  have hN : ((N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx : ((t + 1 : ℕ) : ℂ) * (s / ((N : ℕ) : ℂ)) = determinantExponent r t s + s / 2 := by
    unfold determinantExponent
    field_simp
    push_cast
    ring
  have hy : -(((r + 1 : ℕ) : ℂ) * (s / ((N : ℕ) : ℂ))) =
      determinantExponent r t s + -(s / 2) := by
    unfold determinantExponent
    field_simp
    push_cast
    ring
  rw [complexPower_mul, complexPower_pow, complexPower_inv, complexPower_pow,
    ← complexPower_neg, hx, hy, complexPower_add, complexPower_add, complexPower_mul]
  exact mul_mul_mul_comm (G := G →* ℂˣ) _ _ _ _

/-- The scalar of the normalized, twisted local parabolic action. -/
def sourceCovarianceScalar (v : FinitePlace F) (s : ℂ)
    (p : (Bv).parabolic (FiniteCompletion F v)) : ℂ :=
  let l := (Bv).leviProjection (FiniteCompletion F v) p
  ((localData v).parabolicHalfModulus Bv p : ℂ) *
    (((localData v).determinantComplexPower (r + 1) (s / 2) (l 0) : ℂ) *
      ((localData v).determinantComplexPower (t + 1) (-(s / 2)) (l 1) : ℂ))

set_option maxHeartbeats 600000 in
private theorem levFactor_eq_determinantTwist_mul (v : FinitePlace F) (s : ℂ)
    (p : (Bv).parabolic (FiniteCompletion F v)) :
    let l := (Bv).leviProjection (FiniteCompletion F v) p
    levFactor s (localLevi F r t v (l 0) (l 1)) =
      (determinantTwist (r := r) (t := t) v s p.val : ℂ) * sourceCovarianceScalar v s p := by
  let T := localData v
  let l := (Bv).leviProjection (FiniteCompletion F v) p
  let x := T.blockDeterminantNorm Bv 0
  let y := T.blockDeterminantNorm Bv 1
  let δ := T.leviModulus Bv
  have hδ : δ = x ^ (t + 1) * (y ^ (r + 1))⁻¹ := by
    apply MonoidHom.ext
    intro a
    simp only [δ, MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.inv_apply, ← div_eq_mul_inv]
    exact T.leviModulus_twoBlocks (Nat.succ_pos r) (Nat.succ_pos t) a
  have hreal : ((δ l : ℝ≥0) : ℝ) = twoBlockModulus (CompletionPadic.padicField v) (l 0) (l 1) := by
    change ((T.leviModulus Bv l : ℝ≥0) : ℝ) = _
    rw [T.leviModulus_twoBlocks]
    simp only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, NNReal.coe_div, NNReal.coe_pow,
      twoBlockModulus, T]
    rfl
  have hlev : levFactor s (localLevi F r t v (l 0) (l 1)) =
      (complexPower δ (1 / 2 + s / ((N : ℕ) : ℂ)) l : ℂ) := by
    refine (levFactor_localLevi s v (l 0) (l 1)).trans ?_
    exact (congrArg (fun x : ℝ => (x : ℂ) ^ (1 / 2 + s / ((N : ℕ) : ℂ))) hreal).symm
  have htwist : complexPower δ (s / ((N : ℕ) : ℂ)) =
      complexPower (x * y) (determinantExponent r t s) *
        (complexPower x (s / 2) * complexPower y (-(s / 2))) :=
    hδ.symm ▸ determinantPower_factor (r := r) (t := t) x y s
  have hdet : (complexPower (x * y) (determinantExponent r t s) l : ℂ) =
      (determinantTwist (r := r) (t := t) v s p.val : ℂ) := by
    rw [determinantTwist_apply, complexPower_apply, detNorm_parabolic v p]
    rfl
  have hx : (complexPower x (s / 2) l : ℂ) =
      (T.determinantComplexPower (r + 1) (s / 2) (l 0) : ℂ) :=
    (T.determinantComplexPower_apply _ _ _).symm
  have hy : (complexPower y (-(s / 2)) l : ℂ) =
      (T.determinantComplexPower (t + 1) (-(s / 2)) (l 1) : ℂ) :=
    (T.determinantComplexPower_apply _ _ _).symm
  change levFactor s (localLevi F r t v (l 0) (l 1)) = _
  rw [hlev, complexPower_add, htwist, MonoidHom.mul_apply, Units.val_mul,
    MonoidHom.mul_apply, Units.val_mul, MonoidHom.mul_apply, Units.val_mul, hdet, hx, hy]
  rw [complexPower_half]
  change _ * (_ * (_ * _)) = _ * (_ * (_ * _))
  rw [mul_left_comm]
  rfl

variable [CompactSpace (AdeleQuotient F)]
variable {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
variable {S : FiniteRealization F (r + 1)} {Sd : FiniteRealization F (t + 1)}

private local instance (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} (C : FiniteRealization F n) : AddCommGroup C.Space :=
  Submodule.addCommGroup _

/-- Remove the determinant character to give the local slice Shahidi's covariance. -/
def normalizedLocalSlice {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ) (hspan : HasFiniteSliceSpan S Sd φ)
    (s : ℂ) (v : FinitePlace F) (k₀ : standardCompact F N) (y : FiniteLocalGL F Nv v) :
    ⨂[ℂ] i, pairCarrier S.Space Sd.Space i :=
  (determinantTwist (r := r) (t := t) v s y : ℂ)⁻¹ • twistedLocalSlice hφ hspan s v k₀ y

set_option maxHeartbeats 600000 in
theorem normalizedLocalSlice_covariant {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ) (hspan : HasFiniteSliceSpan S Sd φ)
    (s : ℂ) (v : FinitePlace F) (k₀ : standardCompact F N)
    (p : (Bv).parabolic (FiniteCompletion F v)) (y : FiniteLocalGL F Nv v) :
    normalizedLocalSlice hφ hspan s v k₀ (p.val * y) =
      sourceCovarianceScalar v s p •
        finiteSliceAction S Sd v ((Bv).leviProjection (FiniteCompletion F v) p)
          (normalizedLocalSlice hφ hspan s v k₀ y) := by
  let χ := determinantTwist (r := r) (t := t) v s
  let l := (Bv).leviProjection (FiniteCompletion F v) p
  let z := twistedLocalSlice hφ hspan s v k₀ y
  let A := finiteSliceAction S Sd v l
  let c := sourceCovarianceScalar v s p
  have hχ : (χ (p.val * y) : ℂ) = (χ p.val : ℂ) * (χ y : ℂ) :=
    (congrArg (fun a : ℂˣ => (a : ℂ)) (map_mul χ p.val y)).trans (Units.val_mul _ _)
  have hc : (χ (p.val * y) : ℂ)⁻¹ *
      levFactor s (localLevi F r t v (l 0) (l 1)) = c * (χ y : ℂ)⁻¹ := by
    rw [hχ, levFactor_eq_determinantTwist_mul]
    change ((χ p.val : ℂ) * (χ y : ℂ))⁻¹ * ((χ p.val : ℂ) * c) = c * (χ y : ℂ)⁻¹
    field_simp [Units.ne_zero (χ p.val), Units.ne_zero (χ y)]
  change (χ (p.val * y) : ℂ)⁻¹ • twistedLocalSlice hφ hspan s v k₀ (p.val * y) =
    c • A ((χ y : ℂ)⁻¹ • z)
  calc
    _ = (χ (p.val * y) : ℂ)⁻¹ • (levFactor s (localLevi F r t v (l 0) (l 1)) • A z) :=
      congrArg ((χ (p.val * y) : ℂ)⁻¹ • ·) (twistedLocalSlice_covariant hφ hspan s v k₀ p y)
    _ = (c * (χ y : ℂ)⁻¹) • A z :=
      (smul_smul _ _ _).trans (congrArg (· • A z) hc)
    _ = _ := (smul_smul _ _ _).symm.trans (congrArg (c • ·) (map_smul A _ _).symm)

set_option maxHeartbeats 400000 in
theorem normalizedLocalSlice_right_invariant {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ) (hspan : HasFiniteSliceSpan S Sd φ)
    (s : ℂ) (v : FinitePlace F) (k₀ : standardCompact F N)
    (hk₀ : comp F N v k₀.val = 1) :
    ∃ J : OpenSubgroup (FiniteLocalGL F Nv v),
      ∀ (j : J) (y : FiniteLocalGL F Nv v),
        normalizedLocalSlice hφ hspan s v k₀ (y * j.val) =
          normalizedLocalSlice hφ hspan s v k₀ y := by
  obtain ⟨J, hJ, hinv⟩ := twistedLocalSlice_right_invariant hφ hspan s v k₀ hk₀
  refine ⟨J, fun j y => ?_⟩
  let χ := determinantTwist (r := r) (t := t) v s
  have hj : χ j.val = 1 := determinantTwist_eq_one_of_integral v s (hJ j.val j.property)
  have hχ : χ (y * j.val) = χ y := (map_mul χ y j.val).trans (by rw [hj, mul_one])
  exact congrArg₂ (fun (a : ℂˣ) (z : ⨂[ℂ] i, pairCarrier S.Space Sd.Space i) =>
    (a : ℂ)⁻¹ • z) hχ (hinv j y)

set_option maxHeartbeats 600000 in
theorem normalizedLocalSlice_eval {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ) (hspan : HasFiniteSliceSpan S Sd φ)
    (s : ℂ) (v : FinitePlace F) (k₀ : standardCompact F N)
    (y : FiniteLocalGL F Nv v) (M : FullLevi F B) :
    twisted (r := r) (t := t) φ s
      ((B).leviEmbedding (Adeles F) M * (blockAt F r t v y * k₀.val)) =
      (determinantTwist (r := r) (t := t) v s y : ℂ) *
        (levFactor s M * finiteSliceEvaluation S Sd (normalizedLocalSlice hφ hspan s v k₀ y) M) := by
  let χ := determinantTwist (r := r) (t := t) v s y
  let E := (LinearMap.proj M : (FullLevi F B → ℂ) →ₗ[ℂ] ℂ).comp (finiteSliceEvaluation S Sd)
  let z := twistedLocalSlice hφ hspan s v k₀ y
  have he : E ((χ : ℂ)⁻¹ • z) = (χ : ℂ)⁻¹ * E z := map_smul E _ _
  have hscalar (a b : ℂ) : a * b = (χ : ℂ) * (a * ((χ : ℂ)⁻¹ * b)) := by
    rw [mul_left_comm (χ : ℂ) a, ← mul_assoc (χ : ℂ),
      mul_inv_cancel₀ (Units.ne_zero χ), one_mul]
  calc
    _ = levFactor s M * E z := twistedLocalSlice_eval hφ hspan s v k₀ y M
    _ = (χ : ℂ) * (levFactor s M * ((χ : ℂ)⁻¹ * E z)) := hscalar _ _
    _ = _ := congrArg (fun b : ℂ => (χ : ℂ) * (levFactor s M * b)) he.symm

private theorem pairTensorEquiv_comp_map
    {L Q W : Fin 2 → Type*}
    [∀ i, AddCommGroup (L i)] [∀ i, Module ℂ (L i)]
    [∀ i, AddCommGroup (Q i)] [∀ i, Module ℂ (Q i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (e : ∀ i, L i ⊗[ℂ] Q i ≃ₗ[ℂ] W i)
    (a : ∀ i, L i →ₗ[ℂ] L i) (b : ∀ i, W i →ₗ[ℂ] W i)
    (he : ∀ i, (e i).toLinearMap.comp (TensorProduct.map (a i) LinearMap.id) =
      (b i).comp (e i).toLinearMap)
    (z : (⨂[ℂ] i, L i) ⊗[ℂ] (⨂[ℂ] i, Q i)) :
    ((pairTensorEquiv L Q).trans (PiTensorProduct.congr e))
        (TensorProduct.map (PiTensorProduct.map a) LinearMap.id z) =
      PiTensorProduct.map b (((pairTensorEquiv L Q).trans (PiTensorProduct.congr e)) z) := by
  have hmap := pairTensorEquiv_map a (fun i => (LinearMap.id : Q i →ₗ[ℂ] Q i)) z
  rw [PiTensorProduct.map_id] at hmap
  calc
    _ = PiTensorProduct.congr e
        (PiTensorProduct.map (fun i => TensorProduct.map (a i) LinearMap.id)
          (pairTensorEquiv L Q z)) := congrArg (PiTensorProduct.congr e) hmap
    _ = _ := by
      change PiTensorProduct.map (fun i => (e i).toLinearMap)
          (PiTensorProduct.map (fun i => TensorProduct.map (a i) LinearMap.id)
            (pairTensorEquiv L Q z)) =
        PiTensorProduct.map b (PiTensorProduct.map (fun i => (e i).toLinearMap)
          (pairTensorEquiv L Q z))
      simpa only [PiTensorProduct.map_comp, LinearMap.comp_apply] using
        congrArg (fun d => PiTensorProduct.map d (pairTensorEquiv L Q z)) (funext he)

private theorem rightBasisCoordinate_map {L M I : Type*} [DecidableEq I]
    [AddCommGroup L] [Module ℂ L] [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis I ℂ M) (A : L →ₗ[ℂ] L) (i : I) (z : L ⊗[ℂ] M) :
    TensorProduct.equivFinsuppOfBasisRight b (TensorProduct.map A LinearMap.id z) i =
      A (TensorProduct.equivFinsuppOfBasisRight b z i) := by
  let c : L ⊗[ℂ] M →ₗ[ℂ] L :=
    (Finsupp.lapply i).comp (TensorProduct.equivFinsuppOfBasisRight b).toLinearMap
  have h : c.comp (TensorProduct.map A LinearMap.id) = A.comp c := by
    apply TensorProduct.ext'
    intro x m
    change TensorProduct.equivFinsuppOfBasisRight b
        (TensorProduct.map A LinearMap.id (x ⊗ₜ[ℂ] m)) i =
      A (TensorProduct.equivFinsuppOfBasisRight b (x ⊗ₜ[ℂ] m) i)
    rw [TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_smul]
  exact LinearMap.congr_fun h z

section LocalPair

variable (D : CuspidalSpectralPresentation.{u, w} T)
  (Dd : CuspidalSpectralPresentation.{u, w} (dualRealization T')) (v : FinitePlace F)

local notation "π₁" => SmoothRep.representation (D.localFactor v)
local notation "π₂" => SmoothRep.representation (Dd.localFactor v)
local notation "S₁" => D.finiteSlice.subspace
local notation "S₂" => Dd.finiteSlice.subspace

private abbrev tailCarrier {a : ℕ} {R : CuspidalOperatorRealization F a}
    (D : CuspidalSpectralPresentation.{u, w} R) (v : FinitePlace F) :=
  LocalTensorTail (K := ℂ) F D.tensorExceptional v D.reference

local notation "V" => pairCarrier (D.localFactor v) (Dd.localFactor v)
local notation "Q" => pairCarrier (tailCarrier D v) (tailCarrier Dd v)
local notation "W" => pairCarrier D.finiteSlice.subspace.Space Dd.finiteSlice.subspace.Space

private def factorEquiv (i : Fin 2) : V i ⊗[ℂ] Q i ≃ₗ[ℂ] W i :=
  match i with
  | 0 => (D.presentation.localEquiv v).toLinearEquiv
  | 1 => (Dd.presentation.localEquiv v).toLinearEquiv

private def localPairEquiv :
    ((⨂[ℂ] i, V i) ⊗[ℂ] (⨂[ℂ] i, Q i)) ≃ₗ[ℂ] (⨂[ℂ] i, W i) :=
  (pairTensorEquiv V Q).trans (PiTensorProduct.congr (factorEquiv D Dd v))

private abbrev localPairAction (l : (Bv).Levi (FiniteCompletion F v)) :=
  (Bv).blockTensor (pairFamily π₁ π₂) l

set_option maxHeartbeats 3000000 in
private theorem localPairEquiv_action (l : (Bv).Levi (FiniteCompletion F v))
    (z : (⨂[ℂ] i, V i) ⊗[ℂ] (⨂[ℂ] i, Q i)) :
    localPairEquiv D Dd v (TensorProduct.map (localPairAction D Dd v l) LinearMap.id z) =
      finiteSliceAction S₁ S₂ v l (localPairEquiv D Dd v z) := by
  let a := fun i => pairFamily π₁ π₂ i (l i)
  let b := fun i => pairFamily ((S₁).localRepresentation v) ((S₂).localRepresentation v) i (l i)
  let e := factorEquiv D Dd v
  have he (i : Fin 2) :
      (e i).toLinearMap.comp (TensorProduct.map (a i) LinearMap.id) =
        (b i).comp (e i).toLinearMap :=
    match i with
    | 0 => (D.presentation.localEquiv v).isIntertwining' (l 0)
    | 1 => (Dd.presentation.localEquiv v).isIntertwining' (l 1)
  exact pairTensorEquiv_comp_map e a b he z

private def localCoordinates {I : Type*} [DecidableEq I] (b : Module.Basis I ℂ (⨂[ℂ] i, Q i)) :
    (⨂[ℂ] i, W i) ≃ₗ[ℂ] (I →₀ (⨂[ℂ] i, V i)) :=
  (localPairEquiv D Dd v).symm.trans (TensorProduct.equivFinsuppOfBasisRight b)

set_option maxHeartbeats 1000000 in
private theorem localCoordinates_action {I : Type*} [DecidableEq I]
    (b : Module.Basis I ℂ (⨂[ℂ] i, Q i))
    (l : (Bv).Levi (FiniteCompletion F v)) (z : ⨂[ℂ] i, W i) (i : I) :
    localCoordinates D Dd v b (finiteSliceAction S₁ S₂ v l z) i =
      localPairAction D Dd v l (localCoordinates D Dd v b z i) := by
  let e := localPairEquiv D Dd v
  let A := localPairAction D Dd v l
  let act := finiteSliceAction S₁ S₂ v l
  have h : e.symm (act z) = TensorProduct.map A LinearMap.id (e.symm z) :=
    e.symm_apply_eq.mpr
      ((localPairEquiv_action D Dd v l (e.symm z)).trans (congrArg act (e.apply_symm_apply z))).symm
  exact (congrArg (fun x => TensorProduct.equivFinsuppOfBasisRight b x i) h).trans
    (rightBasisCoordinate_map b A i (e.symm z))

/-- The source of Shahidi's operator for the two presented local factors at `v`. -/
abbrev PadicSourceSpace (s : ℂ) :=
  (localData v).ShahidiSourceSpace (Nat.succ_pos r) (Nat.succ_pos t) s π₁ π₂

private abbrev sourceAction (s : ℂ) :=
  twist ((localData v).parabolicHalfModulus Bv)
    (((Bv).blockTensor ((localData v).shahidiTwistedPair s π₁ π₂)).comp
      ((Bv).leviProjection (FiniteCompletion F v)))

set_option maxHeartbeats 600000 in
private theorem sourceAction_apply (s : ℂ) (p : (Bv).parabolic (FiniteCompletion F v))
    (x : ⨂[ℂ] i, V i) :
    sourceAction D Dd v s p x = sourceCovarianceScalar v s p •
      localPairAction D Dd v ((Bv).leviProjection (FiniteCompletion F v) p) x := by
  let T := localData v
  let l := (Bv).leviProjection (FiniteCompletion F v) p
  let χ₁ := T.determinantComplexPower (r + 1) (s / 2)
  let χ₂ := T.determinantComplexPower (t + 1) (-(s / 2))
  let δ := (T.parabolicHalfModulus Bv p : ℂ)
  have h := LinearMap.congr_fun
    (blockTensor_pairFamily_twist (Nat.succ_pos r) (Nat.succ_pos t) χ₁ χ₂ π₁ π₂ l) x
  change δ • (((Bv).blockTensor (pairFamily (twist χ₁ π₁) (twist χ₂ π₂))) l x) = _
  exact (congrArg (δ • ·) h).trans (smul_smul _ _ _)

set_option maxHeartbeats 900000 in
private theorem sliceCoordinate_covariant {I : Type*} [DecidableEq I]
    (b : Module.Basis I ℂ (⨂[ℂ] i, Q i)) {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ) (hspan : HasFiniteSliceSpan S₁ S₂ φ)
    (s : ℂ) (k₀ : standardCompact F N) (p : (Bv).parabolic (FiniteCompletion F v))
    (y : FiniteLocalGL F Nv v) (i : I) :
    localCoordinates D Dd v b (normalizedLocalSlice hφ hspan s v k₀ (p.val * y)) i =
      sourceAction D Dd v s p
        (localCoordinates D Dd v b (normalizedLocalSlice hφ hspan s v k₀ y) i) := by
  let c := (Finsupp.lapply i).comp (localCoordinates D Dd v b).toLinearMap
  let l := (Bv).leviProjection (FiniteCompletion F v) p
  let a := sourceCovarianceScalar v s p
  let z := normalizedLocalSlice hφ hspan s v k₀ y
  calc
    _ = c (a • finiteSliceAction S₁ S₂ v l z) :=
      congrArg c (normalizedLocalSlice_covariant hφ hspan s v k₀ p y)
    _ = a • c (finiteSliceAction S₁ S₂ v l z) := map_smul c a _
    _ = a • localPairAction D Dd v l (c z) :=
      congrArg (a • ·) (localCoordinates_action D Dd v b l z i)
    _ = _ := (sourceAction_apply D Dd v s p (c z)).symm

set_option maxHeartbeats 1000000 in
private theorem exists_coordinate_sections {I : Type*} [DecidableEq I]
    (b : Module.Basis I ℂ (⨂[ℂ] i, Q i)) {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ) (hspan : HasFiniteSliceSpan S₁ S₂ φ)
    (s : ℂ) (k₀ : standardCompact F N) (hk₀ : comp F N v k₀.val = 1) :
    ∃ (f : I → PadicSourceSpace D Dd v s), ∀ i y,
      (localData v).shahidiSourceEval (Nat.succ_pos r) (Nat.succ_pos t) s π₁ π₂ (f i) y =
        localCoordinates D Dd v b (normalizedLocalSlice hφ hspan s v k₀ y) i := by
  obtain ⟨J, hJ⟩ := normalizedLocalSlice_right_invariant hφ hspan s v k₀ hk₀
  let sub := J.toSubgroup
  have hinv (j : sub) (y : FiniteLocalGL F Nv v) :
      normalizedLocalSlice hφ hspan s v k₀ (y * j.val) =
        normalizedLocalSlice hφ hspan s v k₀ y :=
    hJ ⟨j.val, j.property⟩ y
  let T := localData v
  have ho : @IsOpen (FiniteLocalGL F Nv v) (T.generalLinearTopology Nv)
      (sub : Set (FiniteLocalGL F Nv v)) := by
    change @IsOpen _ ((CompletionPadic.padicField v).canonicalGeneralLinearTopology Nv) _
    rw [← localGL_topology_eq F v Nv]
    exact J.isOpen
  let : TopologicalSpace (FiniteLocalGL F Nv v) := T.generalLinearTopology Nv
  let : IsTopologicalGroup (FiniteLocalGL F Nv v) := T.generalLinearTopologicalGroup Nv
  let K : OpenSubgroup (FiniteLocalGL F Nv v) := ⟨sub, ho⟩
  let f (i : I) : PadicSourceSpace D Dd v s :=
    Induction.smoothFunctionOf ((Bv).parabolic (FiniteCompletion F v)) (sourceAction D Dd v s)
      (fun y => localCoordinates D Dd v b (normalizedLocalSlice hφ hspan s v k₀ y) i)
      (fun p y => sliceCoordinate_covariant D Dd v b hφ hspan s k₀ p y i)
      K (fun j y => congrArg (fun z => localCoordinates D Dd v b z i) (hinv ⟨j.val, j.property⟩ y))
  exact ⟨f, fun _ _ => rfl⟩

omit [CompactSpace (AdeleQuotient F)] in
private theorem exists_uniform_coordinate_support {L I : Type*} [Zero L] [DecidableEq I]
    (v : FinitePlace F) (c : FiniteLocalGL F Nv v → I →₀ L)
    (J : OpenSubgroup (FiniteLocalGL F Nv v)) (hJ : ∀ (j : J) y, c (y * j.val) = c y)
    (hzero : ∀ (p : (Bv).parabolic (FiniteCompletion F v)) y i,
      c y i = 0 → c (p.val * y) i = 0) :
    ∃ K : Finset I, ∀ y, (c y).support ⊆ K := by
  classical
  let hR := finite_range_on_localIntegral v c J hJ
  let R := hR.toFinset
  let K := R.biUnion Finsupp.support
  refine ⟨K, fun y => ?_⟩
  obtain ⟨p, k, hk⟩ := exists_local_parabolic_mul_integral F Bv v y
  have hkR : c k.val ∈ R := hR.mem_toFinset.mpr ⟨k, rfl⟩
  intro i hi
  have hki : i ∈ (c k.val).support := by
    apply Finsupp.mem_support_iff.mpr
    intro hz
    exact (Finsupp.mem_support_iff.mp hi) ((congrArg (fun x => c x i) hk).trans (hzero p k.val i hz))
  exact Finset.mem_biUnion.mpr ⟨c k.val, hkR, hki⟩

set_option maxHeartbeats 1500000 in
private theorem exists_local_sections_at_compact {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ) (hspan : HasFiniteSliceSpan S₁ S₂ φ)
    (s : ℂ) (k₀ : standardCompact F N) (hk₀ : comp F N v k₀.val = 1) :
    ∃ (d : ℕ) (f : Fin d → PadicSourceSpace D Dd v s)
      (Λ : FullLevi F B → Fin d → Module.Dual ℂ (⨂[ℂ] i, V i)), ∀ M y,
      twisted (r := r) (t := t) φ s
        ((B).leviEmbedding (Adeles F) M * (blockAt F r t v y * k₀.val)) =
        (determinantTwist (r := r) (t := t) v s y : ℂ) *
          ∑ i, Λ M i ((localData v).shahidiSourceEval (Nat.succ_pos r) (Nat.succ_pos t) s π₁ π₂ (f i) y) := by
  classical
  let b := Module.Free.chooseBasis ℂ (⨂[ℂ] i, Q i)
  let z := normalizedLocalSlice hφ hspan s v k₀
  let c := fun y => localCoordinates D Dd v b (z y)
  obtain ⟨f, hf⟩ := exists_coordinate_sections D Dd v b hφ hspan s k₀ hk₀
  obtain ⟨J, hJ⟩ := normalizedLocalSlice_right_invariant hφ hspan s v k₀ hk₀
  have hc (j : J) y : c (y * j.val) = c y :=
    congrArg (localCoordinates D Dd v b) (hJ j y)
  have hzero (p : (Bv).parabolic (FiniteCompletion F v)) y i (hi : c y i = 0) :
      c (p.val * y) i = 0 :=
    (sliceCoordinate_covariant D Dd v b hφ hspan s k₀ p y i).trans
      ((congrArg (sourceAction D Dd v s p) hi).trans (map_zero _))
  obtain ⟨K, hK⟩ := exists_uniform_coordinate_support v c J hc hzero
  let ε := Fintype.equivFin (↑K)
  let e := localPairEquiv D Dd v
  let eval (M : FullLevi F B) : Module.Dual ℂ (⨂[ℂ] i, W i) :=
    levFactor s M • (LinearMap.proj M).comp (finiteSliceEvaluation S₁ S₂)
  let Λ (M : FullLevi F B) (i : Module.Free.ChooseBasisIndex ℂ (⨂[ℂ] j, Q j)) :
      Module.Dual ℂ (⨂[ℂ] i, V i) :=
    ((eval M).comp e.toLinearMap).comp ((TensorProduct.mk ℂ _ _).flip (b i))
  refine ⟨_, fun j => f (ε.symm j).val, fun M j => Λ M (ε.symm j).val, fun M y => ?_⟩
  let C := TensorProduct.equivFinsuppOfBasisRight (M := ⨂[ℂ] i, V i) b
  have he : e (C.symm (c y)) = z y :=
    (localCoordinates D Dd v b).symm_apply_apply (z y)
  have hb : C.symm (c y) = ∑ i ∈ K, c y i ⊗ₜ[ℂ] b i :=
    (TensorProduct.equivFinsuppOfBasisRight_symm_apply b (c y)).trans
      ((c y).sum_of_support_subset (hK y) (fun i x => x ⊗ₜ[ℂ] b i)
        (fun i _ => TensorProduct.zero_tmul (R := ℂ) (M := ⨂[ℂ] j, V j) (b i)))
  have hsum : eval M (z y) = ∑ i ∈ K, Λ M i (c y i) := calc
    _ = eval M (e (C.symm (c y))) := congrArg (eval M) he.symm
    _ = eval M (e (∑ i ∈ K, c y i ⊗ₜ[ℂ] b i)) := congrArg (fun x => eval M (e x)) hb
    _ = _ := map_sum ((eval M).comp e.toLinearMap) _ _
  let g i := Λ M i ((localData v).shahidiSourceEval (Nat.succ_pos r) (Nat.succ_pos t) s π₁ π₂ (f i) y)
  have hindex : (∑ i ∈ K, Λ M i (c y i)) = ∑ j, g (ε.symm j).val := calc
    _ = ∑ i ∈ K, g i := Finset.sum_congr rfl fun i _ => congrArg (Λ M i) (hf i y).symm
    _ = ∑ i : K, g i.val := (Finset.sum_attach K g).symm
    _ = _ := Fintype.sum_equiv ε _ _ fun i =>
      congrArg (fun j : K => g j.val) (ε.symm_apply_apply i).symm
  exact (normalizedLocalSlice_eval hφ hspan s v k₀ y M).trans
    (congrArg ((determinantTwist (r := r) (t := t) v s y : ℂ) * ·) (hsum.trans hindex))

/-- A twisted adelic section with its component away from `v` fixed is a finite sum of
matrix values of Shahidi source sections, multiplied by the determinant character. -/
def PadicLocalSectionExpansionStatement (φ : AdelicGL F N → ℂ) (s : ℂ) (h : AdelicGL F N) : Prop :=
  ∃ (d : ℕ) (f : Fin d → PadicSourceSpace D Dd v s)
    (Λ : Fin d → Module.Dual ℂ (⨂[ℂ] i, V i)), ∀ y,
    twisted (r := r) (t := t) φ s (blockAt F r t v y * h) =
      (determinantTwist (r := r) (t := t) v s y : ℂ) *
        ∑ i, Λ i ((localData v).shahidiSourceEval (Nat.succ_pos r) (Nat.succ_pos t) s π₁ π₂ (f i) y)

set_option maxHeartbeats 1100000 in
theorem exists_padic_local_sections {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ) (hspan : HasFiniteSliceSpan S₁ S₂ φ)
    (s : ℂ) (h : AdelicGL F N) (hh : comp F N v h = 1) :
    PadicLocalSectionExpansionStatement D Dd v φ s h := by
  obtain ⟨p, k, hp, hk, hpk⟩ := exists_parabolic_compact_away v h hh
  let M := (B).leviProjection (Adeles F) p
  let m := (B).leviEmbedding (Adeles F) M
  let n : AdelicGL F N := (((B).unipotentPart (Adeles F) p : (B).parabolic (Adeles F)) : AdelicGL F N)
  obtain ⟨d, f, Λ, hΛ⟩ := exists_local_sections_at_compact D Dd v hφ hspan s k hk
  refine ⟨d, f, Λ M, fun y => ?_⟩
  let b := blockAt F r t v y
  have hb : b * p.val = p.val * b :=
    (commute_adelicAt v hp (GeneralLinear.reindex (blockEquiv r t) y)).eq.symm
  have harg : b * h = n * (m * (b * k.val)) := calc
    _ = b * (p.val * k.val) := congrArg (b * ·) hpk.symm
    _ = p.val * (b * k.val) :=
      ((mul_assoc _ _ _).symm.trans (congrArg (· * k.val) hb)).trans (mul_assoc _ _ _)
    _ = _ := (congrArg (· * (b * k.val)) (parabolic_eq_unipotent_mul_levi p)).trans (mul_assoc _ _ _)
  calc
    _ = twisted (r := r) (t := t) φ s (n * (m * (b * k.val))) :=
      congrArg (twisted (r := r) (t := t) φ s) harg
    _ = twisted (r := r) (t := t) φ s (m * (b * k.val)) :=
      twisted_unipotent_mul hφ s n (unipotentPart_mem p) _
    _ = _ := hΛ M y

end LocalPair

end Langlands.Global.CuspidalPairEisenstein.Oneplace
