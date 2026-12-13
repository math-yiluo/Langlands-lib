import Langlands.BaseChange.Unitary.BlockScalarSimilitude
import Langlands.BaseChange.Unitary.SplitBlockSimilitude
import Langlands.GroupScheme.RelativeLevi.BlockPointCenter

/-! # The centre of a split block similitude group -/

set_option autoImplicit false
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary.PartnerProjection

open GeneralLinear Shimura MatrixPattern GroupScheme Shimura.AlgebraInvolution.SchemeModel
  AdjointPattern

variable {W : Type u} [Fintype W] [DecidableEq W] {bar : W → W} {n : ℕ}
  {R : Type u} [CommRing R] {E : W → Type u} [∀ w, CommRing (E w)] [∀ w, Algebra R (E w)]
  {c : ∀ w, E (bar w) →ₐ[R] E w} (P : PartnerProjection c)
  (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)
  {κ : W → Type u} [∀ w, Fintype (κ w)] (b : ∀ w, Module.Basis (κ w) R (E w))
  (B : W → BlockShape n) (hB : ∀ w, B (bar w) = (B w).reverse)
  {m : ℕ} (hm : ∀ w, (B w).length = m)

local notation "R₀" => CommRingCat.of R
local notation "𝒜" T => (Opposite.unop (Functor.obj (algΓ R₀) T) : CommAlgCat R₀)
local notation "p₀" => diagonal bar m
local notation "q₀" => blocks B hB
local notation "ι₀" => blockScalarHom B hB hm c hc b

private theorem scalar_tensor (S : Type u) [CommRing S] [Algebra R S]
    (x : S ⊗[R] (p₀).algebra R E) :
    piBaseChangeEquiv R E (q₀).rel (q₀).refl (q₀).trans S
      (Algebra.TensorProduct.map (AlgHom.id S S) (blockScalar B hB hm) x) =
    blockScalar (E := fun w => S ⊗[R] E w) B hB hm
      (piBaseChangeEquiv R E (p₀).rel (p₀).refl (p₀).trans S x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul s x =>
    apply Subtype.ext
    funext w i j
    rw [Algebra.TensorProduct.map_tmul, piBaseChangeEquiv_tmul_apply]
    by_cases hij : i = j
    · subst j
      rw [blockScalar_diag, blockScalar_diag, piBaseChangeEquiv_tmul_apply]
      rfl
    · rw [blockScalar_off B hB hm _ w hij, blockScalar_off B hB hm _ w hij,
        TensorProduct.tmul_zero]

set_option maxHeartbeats 1000000 in
theorem splitPoints_blockScalar {T : Over (Spec R₀)} (x : T ⟶ ((p₀).group c hc b).X) :
    let y := P.splitPoints hc (q₀) b T (x ≫ (ι₀).hom.hom)
    let z := P.splitPoints hc (p₀) b T x
    y.1.val.val = Matrix.diagonal (fun i => z.1.val.val (label B hm P.index i)
      (label B hm P.index i)) ∧ y.2 = z.2 := by
  unfold splitPoints matrixPoints blockScalarHom
  simp only [MulEquiv.trans_apply]
  erw [mapHom_points ((p₀).adjoint c hc) ((q₀).adjoint c hc) ((p₀).entryBasis b)
    ((q₀).entryBasis b) (blockScalar B hB hm) (blockScalar_adjoint B hB hm c hc) T x]
  refine ⟨?_,rfl⟩
  ext i j
  let u := (pointsEquiv ((p₀).entryBasis b) ((p₀).adjoint c hc) T x).val.1.val
  change P.evaluate (𝒜 T) ((piBaseChangeEquiv R E (q₀).rel (q₀).refl (q₀).trans (𝒜 T)
    (Algebra.TensorProduct.map (AlgHom.id (𝒜 T) (𝒜 T)) (blockScalar B hB hm) u)).val P.index i j) = _
  rw [scalar_tensor]
  by_cases hij : i = j
  · subst j
    rw [blockScalar_diag, Matrix.diagonal_apply_eq]
    rfl
  · rw [blockScalar_off B hB hm _ _ hij, map_zero, Matrix.diagonal_apply_ne _ hij]

/-- Read the diagonal entries at chosen positions of a diagonal matrix unit. -/
def selectDiagonal {A : Type u} [CommRing A] (σ : Fin m → Fin n)
    (x : Matrix (Fin n) (Fin n) A) (y : Matrix (Fin n) (Fin n) A)
    (hx : ∀ i j, i ≠ j → x i j = 0) (hy : x * y = 1) :
    (subalgebra A A ((p₀).rel P.index) ((p₀).refl P.index) ((p₀).trans P.index))ˣ := by
  let a := fun i => x (σ i) (σ i)
  let b := fun i => y (σ i) (σ i)
  have he : x = Matrix.diagonal (fun i => x i i) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · rw [hx i j hij, Matrix.diagonal_apply_ne _ hij]
  have hab : a * b = 1 := by
    funext i
    rw [he] at hy
    simpa [Matrix.diagonal_mul] using congrArg (fun M => M (σ i) (σ i)) hy
  refine ⟨⟨Matrix.diagonal a, fun i j h => Matrix.diagonal_apply_ne _ h⟩,
    ⟨Matrix.diagonal b, fun i j h => Matrix.diagonal_apply_ne _ h⟩, ?_, ?_⟩
  · apply Subtype.ext
    exact (Matrix.diagonal_mul_diagonal a b).trans (by change Matrix.diagonal (a * b) = 1; rw [hab]; rfl)
  · apply Subtype.ext
    exact (Matrix.diagonal_mul_diagonal b a).trans (by change Matrix.diagonal (b * a) = 1; rw [mul_comm, hab]; rfl)

set_option maxHeartbeats 1500000 in
include P in
theorem range_blockScalar : SubgroupFunctor.range (ι₀) = center ((q₀).group c hc b) := by
  ext T x
  rw [(P.pointModel hc b B hB).mem_center_iff]
  let e := P.splitPoints hc (q₀) b T
  let e' := P.splitPoints hc (p₀) b T
  change (∃ z : T ⟶ ((p₀).group c hc b).X, z ≫ (ι₀).hom.hom = x) ↔
    (∀ (_ : Unit) i j, i ≠ j → (e x).1.val.val i j = 0) ∧
      ∀ (_ : Unit) i j, ((B P.index).coordinateBlock i).val = ((B P.index).coordinateBlock j).val →
        (e x).1.val.val i i = (e x).1.val.val j j
  constructor
  · rintro ⟨z,rfl⟩
    have he := (P.splitPoints_blockScalar hc b B hB hm z).1
    dsimp only [e]
    rw [he]
    refine ⟨fun _ i j hij => Matrix.diagonal_apply_ne _ hij, ?_⟩
    intro _ i j hij
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
      show label B hm P.index i = label B hm P.index j from Fin.ext hij]
  · rintro ⟨hx,hx'⟩
    let σ := Function.surjInv (label_surjective B hm P.index)
    let u := P.selectDiagonal σ (e x).1.val.val (e x).1.inv.val (hx ())
      (congrArg Subtype.val (e x).1.val_inv)
    obtain ⟨z,hz⟩ := e'.surjective (u, (e x).2)
    refine ⟨z, e.injective (Prod.ext (Units.ext (Subtype.ext ?_)) ?_)⟩
    · apply (P.splitPoints_blockScalar hc b B hB hm z).1.trans
      unfold e' at hz
      rw [hz]
      ext i j
      by_cases hij : i = j
      · subst j
        rw [Matrix.diagonal_apply_eq]
        change Matrix.diagonal (fun k => (e x).1.val.val (σ k) (σ k)) _ _ = _
        rw [Matrix.diagonal_apply_eq]
        exact hx' () _ _ (congrArg (@Fin.val m) (Function.surjInv_eq (label_surjective B hm P.index)
          (label B hm P.index i)))
      · rw [Matrix.diagonal_apply_ne _ hij, hx () i j hij]
    · exact (P.splitPoints_blockScalar hc b B hB hm z).2.trans (congrArg Prod.snd hz)

end Langlands.BaseChange.Unitary.PartnerProjection
