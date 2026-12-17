import Langlands.GroupScheme.FixedWeil.Rank
import Langlands.GroupScheme.FixedWeil.BaseChange
import Langlands.GroupScheme.AffinePointComparison
import Langlands.GroupScheme.StabilizerImageDichotomy
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Algebra.Group.Pi.Units

/-! # The split rank of a fixed Weil restriction on a transitive fibre -/

noncomputable section
set_option autoImplicit false
universe u v

open CategoryTheory AlgebraicGeometry Langlands.Representation
open scoped TensorProduct Classical

namespace Langlands.GroupScheme.FixedWeil

variable {K C X : Type u} [Field K] [CommRing C] [Algebra K C]
  {W : Type v} [Group W] [AddCommGroup X]
  (ρ : W →* (C →ₐ[K] C)) (τ : W →* (X ≃ₗ[ℤ] X)) (H : Subgroup W)
  (p : C →ₐ[K] K)

section Branches

variable [Fintype (C →ₐ[K] K)]

/-- Interpolate the characteristic function of a single branch. -/
private theorem interpolate (q : C →ₐ[K] K) :
    ∃ z : C, ∀ r : C →ₐ[K] K, r z = if r = q then 1 else 0 := by
  have sep (r : C →ₐ[K] K) : ∃ z, q z = 1 ∧ (r ≠ q → r z = 0) := by
    by_cases h : r = q
    · exact ⟨1, map_one q, fun h' => (h' h).elim⟩
    obtain ⟨x, hx⟩ : ∃ x, q x ≠ r x := not_forall.mp fun e => h (AlgHom.ext e).symm
    refine ⟨(x - algebraMap K C (r x)) * algebraMap K C (q x - r x)⁻¹, ?_, ?_⟩
    · simp [sub_ne_zero.mpr hx]
    · simp
  choose z hq hz using sep
  refine ⟨∏ r, z r, fun r => ?_⟩
  rw [map_prod]
  split
  · subst r; simp [hq]
  · exact Finset.prod_eq_zero (Finset.mem_univ r) (hz r ‹r ≠ q›)

/-- The local idempotents of the finite algebra, including its nilpotent structure. -/
private theorem branchIdempotents [IsAlgClosed K] [Module.Finite K C] :
    ∃ e : (C →ₐ[K] K) → C, CompleteOrthogonalIdempotents e ∧
      ∀ q r : C →ₐ[K] K, r (e q) = if r = q then 1 else 0 := by
  let f : C →+* ((C →ₐ[K] K) → K) := RingHom.pi fun r => r.toRingHom
  let d : (C →ₐ[K] K) → (C →ₐ[K] K) → K := fun q r => if r = q then 1 else 0
  have hd : CompleteOrthogonalIdempotents d := by
    constructor
    · rw [OrthogonalIdempotents.iff_mul_eq]
      intro i j
      funext r
      by_cases hij : i = j
      · subst j; by_cases h : r = i <;> simp [d, h]
      · by_cases h : r = i
        · subst r; simp [d, hij]
        · simp [d, hij, h]
    · funext r; simp [Finset.sum_apply, d]
  have hker (z) (hz : z ∈ RingHom.ker f) : IsNilpotent z :=
    StabilizerImageDichotomy.isNilpotent_of_forall_algHom (k := K)
      fun r => congrFun (show f z = 0 from hz) r
  have hr (q) : d q ∈ f.range := by
    obtain ⟨z, hz⟩ := interpolate q
    exact ⟨z, funext hz⟩
  obtain ⟨e, he, h⟩ := hd.lift_of_isNilpotent_ker f hker hr
  exact ⟨e, he, fun q r => congrFun (congrFun h q) r⟩

end Branches

private def shift (w : W) : Equiv.Perm (C →ₐ[K] K) where
  toFun q := q.comp (ρ w)
  invFun q := q.comp (ρ w⁻¹)
  left_inv q := by
    ext z
    change q ((ρ w * ρ w⁻¹) z) = q z
    rw [← map_mul, mul_inv_cancel, map_one]; rfl
  right_inv q := by
    ext z
    change q ((ρ w⁻¹ * ρ w) z) = q z
    rw [← map_mul, inv_mul_cancel, map_one]; rfl

variable [Fintype (C →ₐ[K] K)] {e : (C →ₐ[K] K) → C}
  (he : CompleteOrthogonalIdempotents e)
  (hd : ∀ q r : C →ₐ[K] K, r (e q) = if r = q then 1 else 0)

include he hd in
private theorem shift_idempotent [IsAlgClosed K] [Module.Finite K C] (w : W) (q : C →ₐ[K] K) :
    ρ w (e (shift ρ w q)) = e q := by
  apply eq_of_isNilpotent_sub_of_isIdempotentElem ((he.idem _).map _) (he.idem q)
  apply StabilizerImageDichotomy.isNilpotent_of_forall_algHom (k := K)
  intro r
  rw [map_sub, sub_eq_zero]
  change (shift ρ w r) (e (shift ρ w q)) = _
  rw [hd, hd, (shift ρ w).injective.eq_iff]

section Weights

variable [Finite W]

omit [Fintype (C →ₐ[K] K)] in
/-- Transport the norm projection around the orbit. The stabilizer acts trivially
on the projection, so this construction is independent of the transporter. -/
private theorem weights
    (hp : ∀ w, (∀ z, p (ρ w z) = p z) ↔ w ∈ H)
    (ht : ∀ q : C →ₐ[K] K, ∃ w, ∀ z, q z = p (ρ w z)) :
    ∃ L : (C →ₐ[K] K) → X →ₗ[ℤ] normLattice τ H,
      (∀ x, L p x = normProjection τ H x) ∧
      ∀ w q x, L q (τ w x) = L (shift ρ w q) x := by
  choose t h using ht
  have well (g f : W) (hgf : ∀ z, p (ρ g z) = p (ρ f z)) (x : X) :
      normProjection τ H (τ g x) = normProjection τ H (τ f x) := by
    have hm : g * f⁻¹ ∈ H := by
      apply (hp _).mp
      intro z
      rw [map_mul]
      change p (ρ g (ρ f⁻¹ z)) = _
      rw [hgf]
      change p ((ρ f * ρ f⁻¹) z) = _
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    have hh := normProjection_invariant τ H _ hm (τ f x)
    rw [show τ (g * f⁻¹) (τ f x) = τ g x by
      change (τ (g * f⁻¹) * τ f) x = _
      rw [← map_mul, inv_mul_cancel_right]] at hh
    exact hh
  refine ⟨fun q => (normProjection τ H).comp (τ (t q)).toLinearMap, ?_, ?_⟩
  · intro x
    exact normProjection_invariant τ H _ ((hp _).mp fun z => (h p z).symm) x
  · intro w q x
    change normProjection τ H ((τ (t q) * τ w) x) = normProjection τ H (τ _ x)
    rw [← map_mul]
    apply well
    intro z
    rw [map_mul, ← h (shift ρ w q)]
    exact (h q (ρ w z)).symm

end Weights

section Constants

variable (A : CommAlgCat.{u} (CommRingCat.of K))

/-- Insert scalars independently on the local factors. -/
private def constantsRing : ((C →ₐ[K] K) → A) →+* C ⊗[K] A where
  toFun x := ∑ q, e q ⊗ₜ[K] x q
  map_zero' := by simp
  map_one' := by simp [← TensorProduct.sum_tmul, he.complete, Algebra.TensorProduct.one_def]
  map_add' x y := by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]
  map_mul' x y := by
    change ∑ q, e q ⊗ₜ[K] (x q * y q) = (∑ q, e q ⊗ₜ[K] x q) * ∑ r, e r ⊗ₜ[K] y r
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single q]
    · rw [Algebra.TensorProduct.tmul_mul_tmul, (he.idem q).eq]
    · intro r _ hr
      simp [Algebra.TensorProduct.tmul_mul_tmul, he.ortho hr.symm]
    · simp

private def constants : ((C →ₐ[K] K) → Aˣ) →* (C ⊗[K] A)ˣ :=
  (Units.map (constantsRing he A).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

private def evaluate : C ⊗[K] A →ₐ[K] A :=
  Algebra.TensorProduct.productMap ((Algebra.ofId K A).comp p) (AlgHom.id K A)

omit [Fintype (C →ₐ[K] K)] in
private theorem evaluate_tmul (z : C) (a : A) :
    evaluate p A (z ⊗ₜ[K] a) = algebraMap K A (p z) * a := rfl

include hd in
private theorem evaluate_constants (x : (C →ₐ[K] K) → Aˣ) :
    Units.map (evaluate p A).toMonoidHom (constants he A x) = x p := by
  apply Units.ext
  change evaluate p A (∑ q, e q ⊗ₜ[K] (x q : A)) = _
  rw [map_sum, Finset.sum_eq_single p]
  · simp [evaluate_tmul, hd]
  · intro q _ hq
    simp [evaluate_tmul, hd, Ne.symm hq]
  · simp

variable {Y : Type u} [AddCommGroup Y] (L : (C →ₐ[K] K) → X →ₗ[ℤ] Y)
  (hL : ∀ w q x, L q (τ w x) = L (shift ρ w q) x)

private def extendChar (χ : Multiplicative Y →* Aˣ) :
    Multiplicative X →* (C ⊗[K] A)ˣ :=
  (constants he A).comp (MonoidHom.pi fun q =>
    χ.comp (AddMonoidHom.toMultiplicative (L q).toAddMonoidHom))

private theorem extendChar_val (χ : Multiplicative Y →* Aˣ) (x : X) :
    (extendChar he A L χ (.ofAdd x) : C ⊗[K] A) =
      ∑ q, e q ⊗ₜ[K] (χ (.ofAdd (L q x)) : A) := rfl

include hd hL in
private theorem extendChar_mem [IsAlgClosed K] [Module.Finite K C] (χ : Multiplicative Y →* Aˣ) :
    extendChar he A L χ ∈ points ρ τ A := by
  intro w x
  apply Units.ext
  change (extendChar he A L χ (.ofAdd (τ w x)) : C ⊗[K] A) =
    act ρ A w (extendChar he A L χ (.ofAdd x) : C ⊗[K] A)
  rw [extendChar_val, extendChar_val, map_sum]
  apply Fintype.sum_equiv (shift ρ w)
  intro q
  simp only [act, Algebra.TensorProduct.map_tmul, shift_idempotent ρ he hd, AlgHom.id_apply, hL]


private def extendHom [IsAlgClosed K] [Module.Finite K C] :
    (Multiplicative Y →* Aˣ) →* points ρ τ A where
  toFun χ := ⟨extendChar he A L χ, extendChar_mem ρ τ he hd A L hL χ⟩
  map_one' := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    exact map_one (constants he A)
  map_mul' χ ψ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    exact map_mul (constants he A) (fun q => χ (.ofAdd (L q x.toAdd)))
      (fun q => ψ (.ofAdd (L q x.toAdd)))

/-- A natural family of equivariant characters on all test algebras. -/
private def insert [IsAlgClosed K] [Module.Finite K C] :
    Diagonalizable.functor (CommRingCat.of K) Y ⟶ pointFunctor ρ τ where
  app A := GrpCat.ofHom (extendHom ρ τ he hd A L hL)
  naturality A D f := by
    apply GrpCat.ext
    intro χ
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    apply Units.ext
    let φ : Multiplicative Y →* Aˣ := χ
    change (∑ q, e q ⊗ₜ[K] f.hom (φ (.ofAdd (L q x.toAdd)) : A)) =
      Algebra.TensorProduct.map (AlgHom.id K C) f.hom
        (∑ q, e q ⊗ₜ[K] (φ (.ofAdd (L q x.toAdd)) : A))
    simp

end Constants

section Evaluation

omit [Fintype (C →ₐ[K] K)]

private def evalChar (A : CommAlgCat.{u} (CommRingCat.of K)) :
    points ρ τ A →* (Multiplicative X →* Aˣ) :=
  (MonoidHom.compHom (Units.map (evaluate p A).toMonoidHom)).comp (points ρ τ A).subtype

private def evalNat : pointFunctor ρ τ ⟶ Diagonalizable.functor (CommRingCat.of K) X where
  app A := GrpCat.ofHom (evalChar ρ τ p A)
  naturality A D f := by
    apply GrpCat.ext
    intro χ
    apply MonoidHom.ext
    intro x
    apply Units.ext
    let z := ((χ : points ρ τ A).val x : C ⊗[K] A)
    change evaluate p D (Algebra.TensorProduct.map (AlgHom.id K C) f.hom z) =
      f.hom (evaluate p A z)
    induction z using TensorProduct.inductionOn with
    | tmul c a => simp [evaluate_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]

end Evaluation

section Lower

include hd he in
private theorem retract [IsAlgClosed K] [Module.Finite K C]
    {Y : Type u} [AddCommGroup Y] (L : (C →ₐ[K] K) → X →ₗ[ℤ] Y)
    (hL : ∀ w q x, L q (τ w x) = L (shift ρ w q) x)
    (s : Y →ₗ[ℤ] X) (hs : ∀ y, L p (s y) = y) :
    insert ρ τ he hd L hL ≫ evalNat ρ τ p ≫
      Diagonalizable.restrict (CommRingCat.of K) s.toAddMonoidHom = 𝟙 _ := by
  apply NatTrans.ext
  funext A
  apply GrpCat.ext
  intro χ
  apply MonoidHom.ext
  intro y
  let φ : Multiplicative Y →* Aˣ := χ
  change Units.map (evaluate p A).toMonoidHom
    (constants he A (fun q => φ (.ofAdd (L q (s y.toAdd))))) = φ y
  rw [evaluate_constants p he hd, hs]
  rfl

omit [Fintype (C →ₐ[K] K)]

/-- A natural retract of affine point groups yields a closed subgroup. -/
private theorem closed_of_retract {D G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffine D.X.left] [IsAffine G.X.left]
    (i : D.affinePointFunctor ⟶ G.affinePointFunctor)
    (r : G.affinePointFunctor ⟶ D.affinePointFunctor) (h : i ≫ r = 𝟙 _) :
    IsClosedSubgroup (AffinePointComparison.map i) := by
  have hi : AffinePointComparison.map i ≫ AffinePointComparison.map r = 𝟙 D := by
    apply AffinePointComparison.hom_ext D
    intro A x
    change (x ≫ (AffinePointComparison.map i).hom.hom) ≫
      (AffinePointComparison.map r).hom.hom = x ≫ 𝟙 D.X
    rw [AffinePointComparison.map_points, AffinePointComparison.map_points, Category.comp_id]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h A) x
  have heq : (AffinePointComparison.map i).hom.hom.left ≫
      (AffinePointComparison.map r).hom.hom.left = 𝟙 D.X.left :=
    congrArg (fun f => f.hom.hom.left) hi
  have : IsClosedImmersion ((AffinePointComparison.map i).hom.hom.left ≫
      (AffinePointComparison.map r).hom.hom.left) := by rw [heq]; infer_instance
  exact IsClosedImmersion.of_comp _ (AffinePointComparison.map r).hom.hom.left

local notation "k" => CommRingCat.of K

private def diagonalIso (Y : Type u) [AddCommGroup Y] :
    affinePointFunctor (Diagonalizable.groupScheme k Y).toGrp ≅ Diagonalizable.functor k Y :=
  NatIso.ofComponents (fun A => (Corepresented.affinePointsEquiv _
    (Diagonalizable.grpCorepresentation k Y) A).toGrpIso) (by
      intro A D f
      apply GrpCat.ext
      intro x
      exact Corepresented.affinePointsEquiv_naturality _
        (Diagonalizable.grpCorepresentation k Y) f x)

private theorem rank_lower [IsAlgClosed K] [Module.Finite K C] [Finite W]
    [Module.Finite ℤ X] [Module.Free ℤ X]
    (hp : ∀ w, (∀ z, p (ρ w z) = p z) ↔ w ∈ H)
    (ht : ∀ q : C →ₐ[K] K, ∃ w, ∀ z, q z = p (ρ w z))
    (G : GroupScheme (Spec k)) [IsAffine G.X.left]
    (a : G.affinePointFunctor ≅ pointFunctor ρ τ) :
    ↑(Module.finrank ℤ (normLattice τ H)) ≤ splitRank G := by
  have : Finite (C →ₐ[K] K) := Finite.of_surjective (fun w => p.comp (ρ w)) (by
    intro q
    obtain ⟨w, hw⟩ := ht q
    exact ⟨w, (AlgHom.ext hw).symm⟩)
  let _ := Fintype.ofFinite (C →ₐ[K] K)
  obtain ⟨d, hd, hd'⟩ := branchIdempotents (K := K) (C := C)
  obtain ⟨L, hLp, hL⟩ := weights ρ τ H p hp ht
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (normProjection τ H) LinearMap.id
    (normProjection_surjective τ H)
  have hr := retract ρ τ p hd hd' L hL s (by
    intro y
    rw [hLp]
    exact LinearMap.congr_fun hs y)
  let D := Diagonalizable.groupScheme k (normLattice τ H)
  let b := diagonalIso (K := K) (normLattice τ H)
  let i := b.hom ≫ insert ρ τ hd hd' L hL ≫ a.inv
  let r := a.hom ≫ evalNat ρ τ p ≫ Diagonalizable.restrict k s.toAddMonoidHom ≫ b.inv
  have hir : i ≫ r = 𝟙 _ := by
    simp only [i, r, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (evalNat ρ τ p), ← Category.assoc (insert ρ τ hd hd' L hL), hr]
    simp
  have : IsAffine D.toGrp.X.left := by
    change IsAffine (Spec _)
    infer_instance
  have hi := closed_of_retract (D := D.toGrp) i r hir
  let B := Module.Free.chooseBasis ℤ (normLattice τ H)
  let t := Diagonalizable.splitIso k B.equivFun.toAddEquiv
  rw [Module.finrank_eq_card_basis B, ← Nat.card_eq_fintype_card]
  exact card_le_splitRank _ _ (hi.iso_comp t.symm)

end Lower

omit [Fintype (C →ₐ[K] K)]

section Torsion

local notation "k₀" => CommAlgCat.of (CommRingCat.of K) K

/-- At invertible level the geometric sum is a unit if all residues are one. -/
private theorem eq_one_of_residues [IsAlgClosed K] [Module.Finite K C]
    {n : ℕ} (hn : (n : K) ≠ 0) (z : C) (hz : z ^ n = 1)
    (h : ∀ q : C →ₐ[K] K, q z = 1) : z = 1 := by
  let s := ∑ i ∈ Finset.range n, z ^ i
  have hn' : IsUnit (n : C) := by
    simpa using (isUnit_iff_ne_zero.mpr hn).map (algebraMap K C)
  have hs : IsNilpotent (s - (n : C)) := by
    apply StabilizerImageDichotomy.isNilpotent_of_forall_algHom (k := K)
    intro q
    simp [s, map_sum, h]
  have hu : IsUnit s := by
    simpa only [sub_add_cancel] using hs.isUnit_add_right_of_commute hn' (.all _ _)
  apply sub_eq_zero.mp
  apply hu.mul_right_inj.mp
  rw [mul_zero, show s * (z - 1) = z ^ n - 1 from geom_sum_mul z n, hz, sub_self]

private theorem eval_shift (χ : points ρ τ k₀) (w : W) (x : X) :
    evalChar ρ τ p k₀ χ (.ofAdd (τ w x)) =
      evalChar ρ τ (shift ρ w p) k₀ χ (.ofAdd x) := by
  apply Units.ext
  change evaluate p k₀ (χ.val (.ofAdd (τ w x)) : C ⊗[K] K) =
    evaluate (shift ρ w p) k₀ (χ.val (.ofAdd x) : C ⊗[K] K)
  rw [χ.property w x]
  let z := (χ.val (.ofAdd x) : C ⊗[K] K)
  change evaluate p k₀ (act ρ k₀ w z) = evaluate (shift ρ w p) k₀ z
  induction z using TensorProduct.inductionOn with
  | tmul c a => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem eval_eq_rid (q : C →ₐ[K] K) (z : C ⊗[K] K) :
    q (Algebra.TensorProduct.rid K K C z) = evaluate q k₀ z := by
  induction z using TensorProduct.inductionOn with
  | tmul c a =>
    rw [Algebra.TensorProduct.rid_tmul, map_smul, smul_eq_mul, evaluate_tmul]
    exact mul_comm _ _
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem detected [IsAlgClosed K] [Module.Finite K C]
    (ht : ∀ q : C →ₐ[K] K, ∃ w, ∀ z, q z = p (ρ w z))
    {n : ℕ} (hn : (n : K) ≠ 0) (χ : points ρ τ k₀) (hχ : χ ^ n = 1)
    (h : ∀ x : X, evalChar ρ τ p k₀ χ (.ofAdd x) = 1) : χ = 1 := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  apply Units.ext
  let e := Algebra.TensorProduct.rid K K C
  let z := (χ.val x : C ⊗[K] K)
  change z = 1
  apply e.injective
  rw [map_one]
  apply eq_one_of_residues hn
  · rw [← map_pow]
    have hz : z ^ n = 1 := by
      have hp : χ.val ^ n = 1 := congrArg Subtype.val hχ
      have hx := DFunLike.congr_fun hp x
      rw [MonoidHom.pow_apply] at hx
      exact congrArg Units.val hx
    rw [hz, map_one]
  · intro q
    obtain ⟨w, hw⟩ := ht q
    have hq : q = shift ρ w p := AlgHom.ext hw
    rw [hq, eval_eq_rid]
    have h' := h (τ w x.toAdd)
    rw [eval_shift] at h'
    exact congrArg Units.val h'

variable [Finite W]

private theorem eval_norm (hp : ∀ w, (∀ z, p (ρ w z) = p z) ↔ w ∈ H)
    (χ : points ρ τ k₀) (x : X) :
    evalChar ρ τ p k₀ χ (.ofAdd (latticeNorm τ H x)) =
      evalChar ρ τ p k₀ χ (.ofAdd x) ^ Nat.card H := by
  let _ := Fintype.ofFinite H
  have hf (w : H) : evalChar ρ τ p k₀ χ (.ofAdd (τ w x)) = evalChar ρ τ p k₀ χ (.ofAdd x) := by
    have heq : shift ρ w p = p := AlgHom.ext ((hp _).mpr w.property)
    rw [eval_shift, heq]
  rw [latticeNorm_apply, ofAdd_sum, map_prod]
  simp only [hf, Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

/-- Restrict evaluation at the chosen branch to the actual norm image. -/
private def onNorm : points ρ τ k₀ →* (Multiplicative (normLattice τ H) →* Kˣ) where
  toFun χ := (evalChar ρ τ p k₀ χ).comp
    (AddMonoidHom.toMultiplicative (normLattice τ H).subtype.toAddMonoidHom)
  map_one' := by rw [map_one]; rfl
  map_mul' χ ψ := by
    rw [map_mul]
    rfl

private theorem norm_detected [IsAlgClosed K] [Module.Finite K C]
    (hp : ∀ w, (∀ z, p (ρ w z) = p z) ↔ w ∈ H)
    (ht : ∀ q : C →ₐ[K] K, ∃ w, ∀ z, q z = p (ρ w z))
    (m : ℕ) (hn : ((Nat.card H * m + 1 : ℕ) : K) ≠ 0)
    (χ : points ρ τ k₀) (hχ : χ ^ (Nat.card H * m + 1) = 1)
    (h : onNorm ρ τ H p χ = 1) : χ = 1 := by
  apply detected ρ τ p ht hn χ hχ
  intro x
  have hx : evalChar ρ τ p k₀ χ (.ofAdd (latticeNorm τ H x)) = 1 :=
    DFunLike.congr_fun h (.ofAdd (normProjection τ H x))
  rw [eval_norm ρ τ H p hp] at hx
  have hpow := congrArg (evalChar ρ τ p k₀) hχ
  rw [map_pow, map_one] at hpow
  have hy := DFunLike.congr_fun hpow (.ofAdd x)
  rwa [MonoidHom.pow_apply, pow_succ, pow_mul, hx, one_pow, one_mul] at hy

end Torsion

section Count
open scoped CategoryTheory.MonObj

/-- One of the two levels `d+1` and `2d+1` is invertible, in any characteristic. -/
private theorem level (K : Type u) [Field K] (d : ℕ) (hd : 0 < d) :
    ∃ m : ℕ, 1 < d * m + 1 ∧ ((d * m + 1 : ℕ) : K) ≠ 0 := by
  by_cases h : ((d : K) + 1) = 0
  · refine ⟨2, by omega, ?_⟩
    push_cast
    intro h'
    apply one_ne_zero (α := K)
    linear_combination 2 * h - h'
  · exact ⟨1, by omega, by simpa⟩

private theorem count [IsAlgClosed K] {I J : Type u} [Finite I] [Finite J] {n : ℕ}
    (hn : 1 < n) (hn' : (n : K) ≠ 0) (f : (I → Kˣ) →* (J → Kˣ))
    (hf : ∀ x, x ^ n = 1 → f x = 1 → x = 1) : Nat.card I ≤ Nat.card J := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n : K) := ⟨hn'⟩
  let a : (I → rootsOfUnity n K) → I → Kˣ := fun x i => x i
  have ha (x : I → rootsOfUnity n K) : a x ^ n = 1 := by
    funext i
    exact (mem_rootsOfUnity _ _).mp (x i).property
  have hb (x : I → rootsOfUnity n K) : f (a x) ^ n = 1 := by rw [← map_pow, ha, map_one]
  let b : (I → rootsOfUnity n K) → J → rootsOfUnity n K := fun x j =>
    ⟨f (a x) j, (mem_rootsOfUnity _ _).mpr (congrFun (hb x) j)⟩
  have hi : Function.Injective b := by
    intro x y h
    have hxy : f (a x) = f (a y) := funext fun j => congrArg Subtype.val (congrFun h j)
    have hx : a x = a y := div_eq_one.mp (hf (a x / a y)
      (by rw [div_pow, ha, ha, div_one]) (by rw [map_div, hxy, div_self']))
    exact funext fun i => Subtype.ext (congrFun hx i)
  have h := Nat.card_le_card_of_injective b hi
  rwa [Nat.card_fun, Nat.card_fun, HasEnoughRootsOfUnity.natCard_rootsOfUnity,
    Nat.pow_le_pow_iff_right hn] at h

local notation "k" => CommRingCat.of K
local notation "k₀" => CommAlgCat.of (CommRingCat.of K) K

/-- Closed split subtori yield injections on the full group of field-valued points. -/
private theorem embed_points (G : GroupScheme (Spec k))
    (a : G.affinePointFunctor ≅ pointFunctor ρ τ)
    (I : Type u) [Finite I] (i : splitTorus (Spec k) I ⟶ G) (hi : IsClosedSubgroup i) :
    ∃ f : (I → Kˣ) →* points ρ τ k₀, Function.Injective f := by
  let e : (splitTorus (Spec k) I).affinePoints k₀ ≃* (I → Kˣ) :=
    splitTorus.affinePointsEquiv I ((algSpec k).obj (Opposite.op k₀)).hom
  let d : G.affinePoints k₀ ≃* points ρ τ k₀ := (a.app k₀).groupIsoToMulEquiv
  let j := affinePointsTarget (splitTorus (Spec k) I) i k₀
  have hj : Function.Injective j := by
    have : IsClosedImmersion i.hom.hom.left := hi
    have : Mono i.hom.hom := Over.mono_of_mono_left _
    exact fun _ _ h => (cancel_mono i.hom.hom).mp h
  exact ⟨d.toMonoidHom.comp (j.comp e.symm.toMonoidHom), d.injective.comp (hj.comp e.symm.injective)⟩

private theorem rank_upper [IsAlgClosed K] [Module.Finite K C] [Finite W]
    [Module.Finite ℤ X] [Module.Free ℤ X]
    (hp : ∀ w, (∀ z, p (ρ w z) = p z) ↔ w ∈ H)
    (ht : ∀ q : C →ₐ[K] K, ∃ w, ∀ z, q z = p (ρ w z))
    (G : GroupScheme (Spec k)) (a : G.affinePointFunctor ≅ pointFunctor ρ τ) :
    splitRank G ≤ ↑(Module.finrank ℤ (normLattice τ H)) := by
  refine iSup_le fun I => iSup_le fun _ => iSup_le fun i => iSup_le fun hi => ?_
  obtain ⟨f, hf⟩ := embed_points ρ τ G a I i hi
  obtain ⟨m, hm, hn⟩ := level K (Nat.card H) Nat.card_pos
  let B := Module.Free.chooseBasis ℤ (normLattice τ H)
  let d := Diagonalizable.charEquiv B.equivFun.toAddEquiv Kˣ
  rw [Module.finrank_eq_card_basis B, ← Nat.card_eq_fintype_card]
  apply Nat.cast_le.mpr
  apply count hm hn (d.toMonoidHom.comp ((onNorm ρ τ H p).comp f))
  intro x hx h
  apply hf
  rw [map_one]
  apply norm_detected ρ τ H p hp ht m hn
  · rw [← map_pow, hx, map_one]
  · apply d.injective
    rw [map_one]
    exact h

end Count

section ScalarExtension

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Algebra R K]

private def fibrePoint (b : B →ₐ[R] K) : K ⊗[R] B →ₐ[K] K :=
  Algebra.TensorProduct.lift (AlgHom.id K K) b fun _ _ => Commute.all _ _

private theorem fibrePoint_tmul (b : B →ₐ[R] K) (x : K) (z : B) :
    fibrePoint b (x ⊗ₜ[R] z) = x * b z := rfl

private theorem baseAction_tmul (σ : W →* (B →ₐ[R] B)) (w : W) (x : K) (z : B) :
    baseAction K σ w (x ⊗ₜ[R] z) = x ⊗ₜ[R] σ w z := rfl

private theorem fibre_stabilizer (σ : W →* (B →ₐ[R] B)) (b : B →ₐ[R] K)
    (hb : ∀ w, (∀ z, b (σ w z) = b z) ↔ w ∈ H) (w : W) :
    (∀ z, fibrePoint b (baseAction K σ w z) = fibrePoint b z) ↔ w ∈ H := by
  rw [← hb]
  constructor
  · intro h z
    simpa only [baseAction_tmul, fibrePoint_tmul, one_mul] using h (1 ⊗ₜ[R] z)
  · intro h z
    induction z using TensorProduct.inductionOn with
    | tmul x y => rw [baseAction_tmul, fibrePoint_tmul, fibrePoint_tmul, h]
    | add x y hx hy => simp only [map_add, hx, hy]

private theorem fibre_transitive (σ : W →* (B →ₐ[R] B)) (b : B →ₐ[R] K)
    (ht : ∀ q : B →ₐ[R] K, ∃ w, ∀ z, q z = b (σ w z))
    (q : K ⊗[R] B →ₐ[K] K) : ∃ w, ∀ z, q z = fibrePoint b (baseAction K σ w z) := by
  obtain ⟨w, hw⟩ := ht ((q.restrictScalars R).comp Algebra.TensorProduct.includeRight)
  refine ⟨w, fun z => ?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    have hy : q (1 ⊗ₜ[R] y) = b (σ w y) := hw y
    rw [baseAction_tmul, fibrePoint_tmul, ← hy, ← smul_eq_mul]
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => simp only [map_add, hx, hy]

end ScalarExtension

/-- The split rank of a transitive fixed Weil fibre equals the integral rank
of the stabilizer norm image. -/
theorem rank : RankStatement.{u,v} := by
  intro R _ K _ _ _ B _ _ _ X _ _ _ W _ _ ρ τ H p hp ht G _ a
  let b := a ≪≫ baseIso K ρ τ
  have hs := fibre_stabilizer H ρ p hp
  have ho := fibre_transitive ρ p ht
  exact le_antisymm (rank_upper _ τ H _ hs ho G b) (rank_lower _ τ H _ hs ho G b)

end Langlands.GroupScheme.FixedWeil
