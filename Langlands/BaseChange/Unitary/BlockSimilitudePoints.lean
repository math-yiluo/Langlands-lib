import Langlands.BaseChange.Unitary.BlockSimilitudeSchemes

/-! # Matrix coordinates on block similitudes over test schemes -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

universe u

namespace Langlands.Shimura.AlgebraInvolution

variable {R A D : Type u} [CommRing R] [Ring A] [Ring D] [Algebra R A] [Algebra R D]
  (σ : AlgebraInvolution R A) (τ : AlgebraInvolution R D)
  (f : A →ₐ[R] D) (hf : ∀ a, f (σ a) = τ (f a))

/-- For an equivariant algebra embedding, the unit component alone detects membership in
its image on similitudes. The inverse lifts by the similitude equation. -/
theorem mem_range_map_iff_of_injective (hi : Function.Injective f) (g : τ.similitudes) :
    g ∈ (σ.map τ f.toRingHom (RingHom.id R) hf f.commutes).range ↔
      (g.val.1 : D) ∈ Set.range f := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val.1.val, rfl⟩
  rintro ⟨x, hx⟩
  have he := (τ.mem_similitudes_iff g.val).mp g.property
  let y := σ x * algebraMap R A (g.val.2⁻¹ : Rˣ).val
  have hy : f y = (g.val.1⁻¹ : Dˣ).val := by
    apply Units.eq_inv_of_mul_eq_one_left
    unfold y
    rw [_root_.map_mul, hf, hx, f.commutes,
      ← mul_assoc, he, ← _root_.map_mul, Units.mul_inv, _root_.map_one]
  let a : Aˣ := ⟨x, y, hi (by rw [_root_.map_mul, hx, hy, Units.mul_inv, _root_.map_one]),
    hi (by rw [_root_.map_mul, hx, hy, Units.inv_mul, _root_.map_one])⟩
  refine ⟨⟨(a, g.val.2), (σ.mem_similitudes_iff _).mpr ?_⟩, ?_⟩
  · change x * σ x = algebraMap R A g.val.2.val
    apply hi
    rw [_root_.map_mul, hf, hx, f.commutes, he]
  · exact Subtype.ext (Prod.ext (Units.ext hx) (Units.ext rfl))

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.BaseChange.Unitary.AdjointPattern

open Shimura MatrixPattern GroupScheme Shimura.AlgebraInvolution.SchemeModel

variable {W : Type u} [Fintype W] [DecidableEq W] {bar : W → W} {n : ℕ}
  {R : Type u} [CommRing R] {E : W → Type u} [∀ w, CommRing (E w)]
  [∀ w, Algebra R (E w)] (p : AdjointPattern bar n)
  (c : ∀ w, E (bar w) →ₐ[R] E w)
  (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)
  {κ : W → Type u} [∀ w, Fintype (κ w)] (b : ∀ w, Module.Basis (κ w) R (E w))

local notation "R₀" => CommRingCat.of R
local notation "𝒜" T => (Opposite.unop (Functor.obj (algΓ R₀) T) : CommAlgCat R₀)

/-- Coordinates over an arbitrary test scheme take their entries in the coefficient
algebras tensored with its global sections. -/
def matrixPoints (T : Over (Spec R₀)) : (T ⟶ (p.group c hc b).X) ≃*
    (p.adjoint (R := 𝒜 T) (E := fun w => (𝒜 T) ⊗[R] E w) (baseChangePartnerConj bar c (𝒜 T))
      (baseChangePartnerConj_involutive bar c hc (𝒜 T))).similitudes :=
  (pointsEquiv (p.entryBasis b) (p.adjoint c hc) T).trans <|
    AlgebraInvolution.similitudesEquiv _ _ (piBaseChangeEquiv R E p.rel p.refl p.trans (𝒜 T))
      (piBaseChangeEquiv_antidiagonalPatternAdjoint bar c hc p.rel p.refl p.trans p.stable (𝒜 T))

variable {p} {q : AdjointPattern bar n}

private theorem inclusion_tensor (h : p ≤ q) (S : Type u) [CommRing S] [Algebra R S]
    (x : S ⊗[R] p.algebra R E) :
    piBaseChangeEquiv R E q.rel q.refl q.trans S
      (Algebra.TensorProduct.map (AlgHom.id S S) (inclusion h) x) =
    inclusion h (piBaseChangeEquiv R E p.rel p.refl p.trans S x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul s x =>
    apply Subtype.ext
    funext w i j
    rw [Algebra.TensorProduct.map_tmul, piBaseChangeEquiv_tmul_apply]
    exact (piBaseChangeEquiv_tmul_apply R E p.rel p.refl p.trans S s x w i j).symm

set_option maxHeartbeats 800000 in
/-- Matrix coordinates of the map induced by inclusion of supports. -/
theorem matrixPoints_inclusion (h : p ≤ q) {T : Over (Spec R₀)}
    (x : T ⟶ (p.group c hc b).X) :
    q.matrixPoints c hc b T (x ≫ (inclusionHom c hc b h).hom.hom) =
      (p.adjoint (R := 𝒜 T) (E := fun w => (𝒜 T) ⊗[R] E w) (baseChangePartnerConj bar c (𝒜 T))
        (baseChangePartnerConj_involutive bar c hc (𝒜 T))).map
        (q.adjoint (R := 𝒜 T) (E := fun w => (𝒜 T) ⊗[R] E w) (baseChangePartnerConj bar c (𝒜 T))
          (baseChangePartnerConj_involutive bar c hc (𝒜 T)))
        (inclusion (R := 𝒜 T) (E := fun w => (𝒜 T) ⊗[R] E w) h).toRingHom (RingHom.id _) (fun _ => rfl) (fun _ => rfl)
        (p.matrixPoints c hc b T x) := by
  unfold matrixPoints inclusionHom
  rw [MulEquiv.trans_apply]
  erw [mapHom_points (p.adjoint c hc) (q.adjoint c hc) (p.entryBasis b) (q.entryBasis b)
    (inclusion h) (fun _ => rfl) T x]
  exact Subtype.ext (Prod.ext (Units.ext (inclusion_tensor h (𝒜 T)
    (pointsEquiv (p.entryBasis b) (p.adjoint c hc) T x).val.1.val)) (Units.ext rfl))

set_option maxHeartbeats 800000 in
/-- The smaller support cuts out exactly the range, without extra inverse equations. -/
theorem mem_range_inclusionHom_iff (h : p ≤ q) {T : Over (Spec R₀)}
    (x : T ⟶ (q.group c hc b).X) :
    x ∈ (SubgroupFunctor.range (inclusionHom c hc b h)).carrier T ↔
      ∀ w i j, ¬p.rel w i j → (q.matrixPoints c hc b T x).val.1.val.val w i j = 0 := by
  let d := baseChangePartnerConj bar c (𝒜 T)
  let hd := baseChangePartnerConj_involutive bar c hc (𝒜 T)
  let f : p.algebra (𝒜 T) (fun w => (𝒜 T) ⊗[R] E w) →ₐ[𝒜 T]
      q.algebra (𝒜 T) (fun w => (𝒜 T) ⊗[R] E w) := inclusion h
  have hi : Function.Injective f := by
    intro x y he
    have he' := congrArg Subtype.val he
    exact Subtype.ext he'
  have hmem := AlgebraInvolution.mem_range_map_iff_of_injective (p.adjoint d hd) (q.adjoint d hd)
    f (fun _ => rfl) hi (q.matrixPoints c hc b T x)
  change (∃ y : T ⟶ (p.group c hc b).X, y ≫ (inclusionHom c hc b h).hom.hom = x) ↔ _
  rw [← mem_piSubalgebra (𝒜 T) (fun w => (𝒜 T) ⊗[R] E w) p.rel p.refl p.trans]
  constructor
  · rintro ⟨y, rfl⟩
    rw [matrixPoints_inclusion]
    exact (p.matrixPoints c hc b T y).val.1.val.property
  · intro hx
    obtain ⟨y, hy⟩ := hmem.mpr ⟨⟨_, hx⟩, rfl⟩
    refine ⟨(p.matrixPoints c hc b T).symm y, (q.matrixPoints c hc b T).injective ?_⟩
    rw [matrixPoints_inclusion, MulEquiv.apply_symm_apply]
    exact hy

variable (B : W → GeneralLinear.BlockShape n) (hB : ∀ w, B (bar w) = (B w).reverse)

private theorem diagonal_tensor_entry (S : Type u) [CommRing S] [Algebra R S]
    (x : S ⊗[R] (upper B hB).algebra R E) (w : W) (i : Fin n) :
    let t := diagonal bar n
    let a := upper B hB
    let f : a.algebra R E →ₐ[R] t.algebra R E := piDiagonalProjection (upper_antisymm B hB)
    (piBaseChangeEquiv R E t.rel t.refl t.trans S
      (Algebra.TensorProduct.map (AlgHom.id S S) f x)).val w i i =
      (piBaseChangeEquiv R E a.rel a.refl a.trans S x).val w i i := by
  intro t a f
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, map_add, Subalgebra.coe_add, Subalgebra.coe_add, Pi.add_apply,
      Pi.add_apply, Matrix.add_apply, Matrix.add_apply, hx, hy]
  | tmul s x =>
    rw [Algebra.TensorProduct.map_tmul, piBaseChangeEquiv_tmul_apply, piBaseChangeEquiv_tmul_apply]
    have he : (f x).val w i i = x.val w i i :=
      (piDiagonalProjection_apply (upper_antisymm B hB) x w i i).trans (ite_eq_left rfl)
    rw [he]
    rfl

omit [Fintype W] [DecidableEq W] in
private theorem diagonal_eq_one_iff {D : W → Type u} [∀ w, CommRing (D w)]
    [∀ w, Algebra R (D w)] (σ : AlgebraInvolution R ((diagonal bar n).algebra R D))
    (g : σ.similitudes) : g = 1 ↔ g.val.2 = 1 ∧ ∀ w i, g.val.1.val.val w i i = 1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ _ => Matrix.one_apply_eq _⟩
  · rintro ⟨h, hg⟩
    refine Subtype.ext (Prod.ext (Units.ext (Subtype.ext ?_)) h)
    funext w i j
    change g.val.1.val.val w i j = (1 : Matrix (Fin n) (Fin n) (D w)) i j
    by_cases hij : i = j
    · subst j
      exact (hg w i).trans (Matrix.one_apply_eq _).symm
    · exact (g.val.1.val.property w (Set.mem_univ w) i j hij).trans (Matrix.one_apply_ne hij).symm

set_option maxHeartbeats 1000000 in
/-- The diagonal kernel consists precisely of points of multiplier one and diagonal one. -/
theorem mem_range_unitriangularHom_iff {T : Over (Spec R₀)}
    (x : T ⟶ ((upper B hB).group c hc b).X) :
    x ∈ (SubgroupFunctor.range (unitriangularHom B hB c hc b)).carrier T ↔
      ((upper B hB).matrixPoints c hc b T x).val.2 = 1 ∧
      ∀ w i, ((upper B hB).matrixPoints c hc b T x).val.1.val.val w i i = 1 := by
  let e := (diagonal bar n).matrixPoints c hc b T
  rw [unitriangularHom, mem_range_kernelι_iff, ← e.injective.eq_iff, map_one,
    diagonal_eq_one_iff]
  unfold e matrixPoints diagonalHom
  rw [MulEquiv.trans_apply]
  erw [mapHom_points]
  refine and_congr Iff.rfl (forall_congr' fun w => forall_congr' fun i => ?_)
  exact iff_of_eq (congrArg (· = 1) (diagonal_tensor_entry B hB (𝒜 T)
    (pointsEquiv ((upper B hB).entryBasis b) ((upper B hB).adjoint c hc) T x).val.1.val w i))

end Langlands.BaseChange.Unitary.AdjointPattern
