import Langlands.Endoscopy.CoTempered.MixedMiddleFactors
import Langlands.Endoscopy.CoTempered.ShapeParityProof
import Langlands.Endoscopy.Parameter.CompleteReducibilityProof
import Langlands.Endoscopy.Parameter.TensorWeights
import Langlands.Endoscopy.Parameter.LocalWDOperationsProof
import Langlands.Endoscopy.LClassNormalizationProof
import Langlands.LocalFactor.InvariantsDual
import Langlands.Weil.Representation.OperationClosureProof
import Langlands.Galois.QuadraticFrobeniusPatching.CharacterRigidity
import Langlands.Correspondence.BaseReciprocityCoherence

/-! # Euler polynomials of a Weil representation and its standard plane -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MiddleEuler
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure Matrix
open Langlands.Weil.FiniteIndexRestrictionSemisimplicity
universe u t

variable {p : ℕ} [Fact p.Prime] {K : PadicField.{u} p} {n m : ℕ}

abbrev Param (K : PadicField.{u} p) (n : ℕ) := LRep nonarchimedean (localWeilGroup K) n

def poly (A : Param K n) :=
  WeilDeligne.eulerPolynomial (localWDPair.{u,t} K A) (localInertia K) (localGeometricFrobenius K)

def tr (A : Param K n) (w : localWeilGroup K) (b : SL₂) := trace (A.val (w,b)).val

theorem tr_tensor (A : Param K n) (B : Param K m) (w : localWeilGroup K) (b : SL₂) :
    tr (tensorL A B) w b = tr A w b * tr B w b :=
  ShapeParity.trace_tensorMatrix _ _

theorem tr_dual (A : Param K n) (w : localWeilGroup K) (b : SL₂) :
    tr (dualL A) w b = tr A w⁻¹ b⁻¹ := by
  change trace ((A.val (w,b))⁻¹).valᵀ = trace (A.val (w,b)⁻¹).val
  rw [trace_transpose, map_inv]

private theorem semisimple (A : Param K n) :
    (matrixObject A.val).representation.IsSemisimpleRepresentation := by
  let E := Correspondence.baseExtension K
  let f := Correspondence.baseWeilEquiv K
  let g := f.symm.toMulEquiv.prodCongr (MulEquiv.refl SL₂)
  let B : LRep nonarchimedean (weilSubgroup K E) n :=
    ⟨A.val.comp g.toMonoidHom, fun w => A.property.1 (f.symm w),
      A.property.2.1.comp f.symm.continuous, by
        intro i j
        obtain ⟨P,hP⟩ := A.property.2.2 i j
        refine ⟨P, fun b => ?_⟩
        change (A.val (f.symm 1, b)).val i j = _
        rw [map_one]
        exact hP b⟩
  exact (isSemisimpleRepresentation_iff_of_range_eq (matrixObject B.val).representation
    (matrixObject A.val).representation
    (g.surjective.range_comp (matrixObject A.val).representation)).mp
      ((completeReducibility K E n).1 B)

private theorem conj {A B : Param K n} (h : ∀ w b, tr A w b = tr B w b) :
    ∃ g : ComplexGL n, ∀ x, g * A.val x = B.val x * g := by
  have he : (matrixObject A.val).representation.character =
      (matrixObject B.val).representation.character := by
    funext x
    change LinearMap.trace ℂ _ (toLin' (A.val x).val) = LinearMap.trace ℂ _ (toLin' (B.val x).val)
    rw [trace_toLin'_eq, trace_toLin'_eq]
    exact h x.1 x.2
  obtain ⟨f⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq
    (semisimple A) (semisimple B) he
  let g : ComplexGL n := GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv f.toLinearEquiv)
  refine ⟨g, fun x => GeneralLinearGroup.toLin.injective ?_⟩
  rw [map_mul, map_mul, show GeneralLinearGroup.toLin g = _ from
    GeneralLinearGroup.toLin.apply_symm_apply _]
  exact Units.ext (f.isIntertwining' x)

private def erase (A : Param K n) : Param K n :=
  ⟨A.val.comp ((MonoidHom.inl _ _).comp (MonoidHom.fst _ _)), A.property.1,
    A.property.2.1, fun i j => ⟨MvPolynomial.C ((A.val (1,1)).val i j),
      fun _ => (MvPolynomial.eval_C _).symm⟩⟩

private theorem trivial_action (A : Param K n) (h : ∀ w b, tr A w b = tr A w 1) (w b) :
    A.val (w,b) = A.val (w,1) := by
  obtain ⟨g,hg⟩ := conj (A := A) (B := erase A) h
  apply mul_left_cancel (a := g)
  rw [hg, hg]
  rfl

private theorem poly_eq {A : Param K n} {B : Param K m} (e : n = m)
    (h : ∀ w b, tr A w b = tr B w b) : poly.{u,t} A = poly.{u,t} B := by
  subst m
  obtain ⟨g,hg⟩ := conj h
  let f := wdPairEquiv (localGeometricNorm K) A (wdCoordinates.{t} n)
    (localNormCharacter K).toMonoidHom (localGeometricNorm_spec K) B g hg
  exact WeilDeligne.eulerPolynomial_eq_of_equiv (localInertia K) f (localGeometricFrobenius K)

private abbrev V (A : Param K n) := matrixObject (wdWeil (localGeometricNorm K) A)

private abbrev fixed (A : Param K n) := FiniteRepresentation.invariants (localInertia K) (V A)

private theorem scale (A : Param K n) (B : Param K m)
    (f : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (hf : Function.Injective f)
    (hk : ∀ v, deligneMonodromy B *ᵥ v = 0 ↔ ∃ x, f x = v)
    (hi : ∀ (i : localInertia K) x,
      (V B).representation i (f x) = f ((V A).representation i x))
    (a : ℂ) (ha : ∀ x, (V B).representation (localGeometricFrobenius K) (f x) =
      a • f ((V A).representation (localGeometricFrobenius K) x)) (z : ℂ) :
    (poly.{u,t} B).eval z = (eulerPolynomial ((fixed A).representation
      (localGeometricFrobenius K))).eval (a*z) := by
  let D := localWDPair.{u,t} K B
  let W := D.inertiaKernelRepresentation (localInertia K)
  let j : fixed A →ₗ[ℂ] W :=
    { toFun x := ⟨⟨ULift.up (f x.val), by
        change D.monodromy _ = 0
        exact ULift.ext ((hk _).mpr ⟨_, rfl⟩)⟩, fun i => Subtype.ext (ULift.ext
          ((hi i x.val).trans (congrArg f (x.property i))))⟩
      map_add' x y := Subtype.ext (Subtype.ext (ULift.ext (map_add f x.val y.val)))
      map_smul' c x := Subtype.ext (Subtype.ext (ULift.ext (map_smul f c x.val))) }
  have bij : Function.Bijective j := by
    constructor
    · intro x y h
      exact Subtype.ext (hf (congrArg (fun w : W => w.val.val.down) h))
    · intro y
      have hy : D.monodromy y.val.val = 0 := y.val.property
      obtain ⟨x,hx⟩ := (hk y.val.val.down).mp (congrArg ULift.down hy)
      refine ⟨⟨x, fun i => hf ?_⟩, Subtype.ext (Subtype.ext (ULift.ext hx))⟩
      change f ((V A).representation i x) = f x
      rw [← hi, hx]
      exact congrArg (fun w : D.kernelRepresentation => w.val.down) (y.property i)
  let e := LinearEquiv.ofBijective j bij
  let Φ := localGeometricFrobenius K
  have hT : W.representation Φ = e.conj (a • (fixed A).representation Φ) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.smul_apply, map_smul]
    exact Subtype.ext (Subtype.ext (ULift.ext (ha x.val)))
  change (eulerPolynomial (W.representation Φ)).eval z = _
  rw [hT, eulerPolynomial_conj, eulerPolynomial_eval, eulerPolynomial_eval, smul_smul, mul_comm z a]

private theorem mono_zero (A : Param K n) (h : ∀ w b, tr A w b = tr A w 1) :
    deligneMonodromy A = 0 := by
  ext i j
  change deriv (fun z => (A.val (1, deligneRoot z)).val i j) 0 = 0
  simp_rw [show ∀ z, A.val (1, deligneRoot z) = A.val (1, 1) from
    fun z => trivial_action A h 1 (deligneRoot z)]
  simp

private theorem eval_fixed (A : Param K n) (h : ∀ w b, tr A w b = tr A w 1) (z : ℂ) :
    (poly.{u,t} A).eval z =
      (eulerPolynomial ((fixed A).representation (localGeometricFrobenius K))).eval z := by
  simpa only [one_mul] using scale.{u,t} A A LinearMap.id Function.injective_id
    (by intro v; simp [mono_zero A h, eq_comm]) (fun _ _ => rfl) 1
    (fun x => (one_smul ℂ _).symm) z

def plane (K : PadicField.{u} p) : Param K 2 :=
  diagonalL (Index.planeRep (localWeilGroup K) false)

theorem tr_plane (w : localWeilGroup K) (b : SL₂) :
    tr (plane K) w b = trace (b : Matrix (Fin 2) (Fin 2) ℂ) := rfl

private theorem mono_plane : deligneMonodromy (plane K) = !![0,1;0,0] := by
  ext i j
  change deriv (fun z : ℂ => !![(1:ℂ),z;0,1] i j) 0 = _
  fin_cases i <;> fin_cases j <;> simp

private def first (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin (n * 2) → ℂ) :=
  (tensorSlices n 2).symm.toLinearMap.comp
    ({toFun x := ![x,0]
      map_add' x y := by funext i; fin_cases i <;> simp
      map_smul' c x := by funext i; fin_cases i <;> simp } :
      (Fin n → ℂ) →ₗ[ℂ] (Fin 2 → Fin n → ℂ))

private theorem first_spec (x : Fin n → ℂ) : tensorSlices n 2 (first n x) = ![x,0] :=
  (tensorSlices n 2).apply_symm_apply _

private theorem slices_mul (X : Matrix (Fin n) (Fin n) ℂ) (Y : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin (n * 2) → ℂ) (r : Fin 2) :
    tensorSlices n 2 (tensorMatrix X Y *ᵥ v) r =
      X *ᵥ (Y r 0 • tensorSlices n 2 v 0 + Y r 1 • tensorSlices n 2 v 1) := by
  funext i
  change (tensorMatrix X Y *ᵥ v) (finProdFinEquiv (i,r)) = _
  rw [mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
    mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [tensorMatrix, coe_reindexAlgEquiv, tensorSlices, Fin.sum_univ_two,
    mul_add, mul_assoc]

private theorem kernel_plane (A : Param K n) (h : ∀ w b, tr A w b = tr A w 1)
    (v : Fin (n * 2) → ℂ) :
    deligneMonodromy (tensorL A (plane K)) *ᵥ v = 0 ↔ ∃ x, first n x = v := by
  rw [deligneMonodromy_tensorL, mono_zero A h, mono_plane, add_mulVec,
    ← (tensorSlices n 2).injective.eq_iff, map_add, map_zero]
  have he : tensorSlices n 2 v 1 = 0 ↔ ∃ x, first n x = v := by
    constructor
    · intro hv
      refine ⟨tensorSlices n 2 v 0, (tensorSlices n 2).injective ?_⟩
      rw [first_spec]
      funext i
      fin_cases i
      · rfl
      · exact hv.symm
    · rintro ⟨x,rfl⟩
      rw [first_spec]
      rfl
  rw [← he]
  constructor
  · intro e
    simpa [slices_mul] using congrFun e 0
  · intro e
    funext i
    fin_cases i <;> simp [slices_mul, e]

private theorem act_first (A : Param K n) (w : localWeilGroup K) (x : Fin n → ℂ) :
    (V (tensorL A (plane K))).representation w (first n x) =
      ((localGeometricNorm K).half w : ℂ) • first n ((V A).representation w x) := by
  let a : ℂ := (localGeometricNorm K).half w
  have hd : ((localGeometricNorm K).diagonal w : Matrix (Fin 2) (Fin 2) ℂ) =
      !![a,0;0,a⁻¹] :=
    SpecialLinearGroup.diag2_coe' (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr ((localGeometricNorm K).positive w)).ne')
  change tensorMatrix (wdWeil (localGeometricNorm K) A w).val
      ((localGeometricNorm K).diagonal w : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ first n x =
    a • first n ((wdWeil (localGeometricNorm K) A w).val *ᵥ x)
  apply (tensorSlices n 2).injective
  rw [hd, map_smul, first_spec]
  funext i
  fin_cases i <;> simp [slices_mul, first_spec, mulVec_smul]

def half (K : PadicField.{u} p) :=
  RankinSelberg.spectralPoint K.canonicalTopologicalData.residueCardinality (1 / 2)

private theorem half_frob :
    ((localGeometricNorm K).half (localGeometricFrobenius K) : ℂ) = half K := by
  change (Real.sqrt ((padicNorm K).norm (localGeometricFrobenius K)⁻¹) : ℂ) =
    RankinSelberg.spectralPoint (Nat.card (localResidueField K)) (1 / 2)
  rw [padicNorm_arithmetic, Real.sqrt_inv, Real.sqrt_eq_rpow, Complex.ofReal_inv,
    Complex.ofReal_cpow (Nat.cast_nonneg _), RankinSelberg.spectralPoint, Complex.cpow_neg]
  simp

/-- The Deligne plane contributes only its highest weight to the kernel. -/
theorem shift (A : Param K n) (B : Param K m) (h : ∀ w b, tr A w b = tr A w 1)
    (e : m = n * 2) (hb : ∀ w b, tr B w b = tr A w b * trace (b : Matrix (Fin 2) (Fin 2) ℂ))
    (z : ℂ) : (poly.{u,t} B).eval z = (poly.{u,t} A).eval (half K * z) := by
  rw [poly_eq (A := B) (B := tensorL A (plane K)) e (by
    intro w b; rw [hb, tr_tensor, tr_plane]), eval_fixed A h]
  refine scale A _ (first n) ?_ (kernel_plane A h) ?_ _ ?_ z
  · intro x y hxy
    have hs := congrArg (tensorSlices n 2) hxy
    rw [first_spec, first_spec] at hs
    exact congrFun hs 0
  · intro i x
    have hi : (localGeometricNorm K).half i = 1 := by
      change Real.sqrt ((localGeometricNorm K).norm i) = 1
      have hn : (localGeometricNorm K).norm i = 1 := by
        apply Complex.ofReal_injective
        rw [← localGeometricNorm_spec]
        change (localNormCharacter K i : ℂ) = _
        rw [localNormCharacter_on_inertia]
        simp
      rw [hn, Real.sqrt_one]
    rw [act_first, hi, Complex.ofReal_one, one_smul]
  · intro x
    rw [act_first, half_frob]

private theorem semisimple_weil (A : Param K n) (h : ∀ w b, tr A w b = tr A w 1) :
    (V A).representation.IsSemisimpleRepresentation := by
  refine (isSemisimpleRepresentation_iff_of_range_eq (matrixObject A.val).representation
    (V A).representation ?_).mp (semisimple A)
  ext T
  constructor
  · rintro ⟨⟨w,b⟩,rfl⟩
    refine ⟨w, ?_⟩
    change toLin' (A.val (w,(localGeometricNorm K).diagonal w)).val =
      toLin' (A.val (w,b)).val
    rw [trivial_action A h w b, trivial_action A h w ((localGeometricNorm K).diagonal w)]
  · rintro ⟨w,rfl⟩
    exact ⟨(w,(localGeometricNorm K).diagonal w), rfl⟩

private abbrev pull (A : Param K n) (c : localWeilGroup K ≃* localWeilGroup K) :=
  FiniteRepresentation.of ((V A).representation.comp c.toMonoidHom)

private theorem dual_equiv (A : Param K n) (h : ∀ w b, tr A w b = tr A w 1)
    (c : localWeilGroup K ≃* localWeilGroup K)
    (hs : ∀ w, tr A w 1 = tr A (c w)⁻¹ 1) :
    Nonempty (FiniteRepresentation.Equiv (pull A c) (FiniteRepresentation.dual (V A))) := by
  have hs₁ := semisimple_weil A h
  have hs₂ : (pull A c).representation.IsSemisimpleRepresentation :=
    (isSemisimpleRepresentation_iff_of_range_eq (pull A c).representation (V A).representation
      (c.surjective.range_comp (V A).representation)).mpr hs₁
  apply GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq hs₂
    ((Langlands.Weil.OperationClosure.semisimple_dual_iff (V A).representation).mpr hs₁)
  funext w
  rw [Representation.char_dual]
  change LinearMap.trace ℂ _ (toLin' (wdWeil (localGeometricNorm K) A (c w)).val) =
    LinearMap.trace ℂ _ (toLin' (wdWeil (localGeometricNorm K) A w⁻¹).val)
  rw [trace_toLin'_eq, trace_toLin'_eq]
  change tr A (c w) ((localGeometricNorm K).diagonal (c w)) =
    tr A w⁻¹ ((localGeometricNorm K).diagonal w⁻¹)
  rw [h, h w⁻¹, hs w⁻¹, map_inv, inv_inv]

/-- An automorphism preserving degree acts trivially on the unramified quotient. -/
private theorem fixed_pull (A : Param K n) (c : localWeilGroup K ≃* localWeilGroup K)
    (hc : ∀ w, localDegree K (c w) = localDegree K w) (w : localWeilGroup K) :
    eulerPolynomial ((fixed A).representation w) =
      eulerPolynomial ((FiniteRepresentation.invariants (localInertia K) (pull A c)).representation w) := by
  let I := localInertia K
  have he : (V A).invariantSubspace I = (pull A c).invariantSubspace I := by
    ext x
    constructor
    · intro hx i
      have hi : localDegree K (c i) = 1 := (hc i).trans i.property
      exact hx ⟨c i,hi⟩
    · intro hx i
      have hi : localDegree K (c.symm i) = 1 := by
        rw [← hc, c.apply_symm_apply]
        exact i.property
      have e : (V A).representation (c (c.symm i)) x = x := hx ⟨c.symm i,hi⟩
      rw [c.apply_symm_apply] at e
      exact e
  let j : fixed A ≃ₗ[ℂ] FiniteRepresentation.invariants I (pull A c) :=
    LinearEquiv.ofEq _ _ he
  have hw : j.conj ((fixed A).representation w) =
      (FiniteRepresentation.invariants I (pull A c)).representation w := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := j.surjective y
    rw [LinearEquiv.conj_apply_apply, j.symm_apply_apply]
    apply Subtype.ext
    change (V A).representation w x.val = (V A).representation (c w) x.val
    have hi : localDegree K (w⁻¹ * c w) = 1 := by rw [map_mul, map_inv, hc, inv_mul_cancel]
    have hix : (V A).representation (w⁻¹ * c w) x.val = x.val := x.property ⟨_,hi⟩
    calc
      _ = (V A).representation w ((V A).representation (w⁻¹ * c w) x.val) := by rw [hix]
      _ = _ := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  exact (eulerPolynomial_conj j ((fixed A).representation w)).symm.trans
    (congrArg eulerPolynomial hw)

private theorem eval_inverse (A : Param K n) (h : ∀ w b, tr A w b = tr A w 1)
    (c : localWeilGroup K ≃* localWeilGroup K)
    (hc : ∀ w, localDegree K (c w) = localDegree K w)
    (hs : ∀ w, tr A w 1 = tr A (c w)⁻¹ 1) (z : ℂ) :
    (poly.{u,t} A).eval z =
      LinearMap.det (1 - z • (fixed A).representation (localGeometricFrobenius K)⁻¹) := by
  let I := localInertia K
  let w := localGeometricFrobenius K
  obtain ⟨e⟩ := dual_equiv A h c hs
  let j := FiniteRepresentation.invariantsEquiv I (A := pull A c)
    (B := FiniteRepresentation.dual (V A)) e
  have hj := eulerPolynomial_conj j.toLinearEquiv
    ((FiniteRepresentation.invariants I (pull A c)).representation w)
  rw [Representation.Equiv.conj_apply_self] at hj
  have hV : (V A).IsContinuous := wdPair_continuous (localGeometricNorm K) A toLinAlgEquiv'
    (localNormCharacter K).toMonoidHom (localGeometricNorm_spec K)
  have hI := ((localWeilContinuity K (V A)).2.2.2.2.mp
    ((localWeilContinuity K (V A)).2.2.1.mp hV)).1
  rw [eval_fixed A h, fixed_pull A c hc, ← hj]
  exact eulerPolynomial_invariants_dual_eval I (V A) hI w z

/-- For a conjugate-self-dual Weil character the reversal has a nonzero scalar
and a monomial, even when the invariant space has rank zero. -/
theorem reciprocal (A : Param K n) (h : ∀ w b, tr A w b = tr A w 1)
    (c : localWeilGroup K ≃* localWeilGroup K)
    (hc : ∀ w, localDegree K (c w) = localDegree K w)
    (hs : ∀ w, tr A w 1 = tr A (c w)⁻¹ 1) :
    ∃ (d : ℕ) (k : ℂ), k ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 →
      (poly.{u,t} A).eval z = k * (-z)^d * (poly.{u,t} A).eval z⁻¹ := by
  let w := localGeometricFrobenius K
  let T := (fixed A).representation w
  let S := (fixed A).representation w⁻¹
  have hTS : T * S = 1 := by
    unfold T S
    rw [← map_mul, mul_inv_cancel, map_one]
  refine ⟨Module.finrank ℂ (fixed A), LinearMap.det T, ?_, fun z hz => ?_⟩
  · exact left_ne_zero_of_mul_eq_one (show LinearMap.det T * LinearMap.det S = 1 by
      rw [← map_mul, hTS, map_one])
  rw [eval_fixed A h z, eulerPolynomial_eval, eval_inverse A h c hc hs]
  have he : 1 - z • T = (-z • T) * (1 - z⁻¹ • S) := by
    rw [mul_sub, mul_one, smul_mul_assoc, mul_smul_comm, hTS, smul_smul, neg_mul,
      mul_inv_cancel₀ hz, neg_smul, neg_smul, one_smul]
    abel
  change LinearMap.det (1 - z • T) = _ * LinearMap.det (1 - z⁻¹ • S)
  rw [he, map_mul, LinearMap.det_smul, mul_comm ((-z) ^ _)]

end Langlands.Endoscopy.CoTempered.MiddleEuler
