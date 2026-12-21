import Langlands.Endoscopy.Global.FactorProduct

/-! # The normalized global matching sum -/

noncomputable section

open Langlands.Global Langlands.Stabilization.Geometric Langlands.FiniteTensor
open scoped Classical

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F]

namespace PlaceMatching

variable {A B : PlaceTests F} {a : A.Source} {b : B.Target} (M : PlaceMatching a b)

abbrev Row (i : Block F) := ↥(M.family.atPlace i).regular

/-- Transversals for a block, using the product transversal at infinity. -/
def representatives : ∀ i, M.Row i → Finset (A.Points i)
  | none, q => InfiniteData.sources (A := A.infinite) (B := B.infinite)
      (L := fun w => M.locus (.inl w)) (fun w => M.classes (.inl w)) q
  | some p, q => (M.classes (.inr p) q).reps

/-- A coefficient in normalized orbital coordinates. -/
def weight : ∀ i, M.Row i → A.Points i → ℂ
  | none, q, x => InfiniteData.factor (A := A.infinite) (B := B.infinite)
      (L := fun w => M.locus (.inl w)) (fun w => M.factors (.inl w)) q x
  | some p, q, x => (M.factors (.inr p)).Δ q x

theorem row_sum (i : Block F) (q : M.Row i) :
    (M.family.atPlace i).row q = ∑ x ∈ M.representatives i q, M.weight i q x • a.orbital i x := by
  cases i with
  | none =>
    exact InfiniteData.row_eq_sum (A := A.infinite) (B := B.infinite)
      (L := fun w => M.locus (.inl w)) (a := fun w => a.atPlace (.inl w))
      (fun w => M.factors (.inl w)) a.joint (fun w => b.atPlace (.inl w)) b.joint
      (fun w => M.classes (.inl w)) q
  | some p =>
    exact LocalLocus.row_eq_sum (M.factors (.inr p)) (a.atPlace (.inr p))
      (b.atPlace (.inr p)) (M.classes (.inr p)) q

variable (V : Finset (Place F))

abbrev Rows := ∀ i : blocks V, M.Row i

/-- The tuples of rational conjugacy classes appearing in one global row. -/
def tuples (q : M.Rows V) : Finset (∀ i : blocks V, A.Points i) :=
  Fintype.piFinset fun i => M.representatives i (q i)

def coefficient (q : M.Rows V) (p : ∀ i : blocks V, A.Points i) : ℂ :=
  ∏ i : blocks V, M.weight i (q i) (p i)

/-- The matching sum as a single linear functional on all tests at `V`. -/
def matchingSum (q : M.Rows V) : A.At V →ₗ[ℂ] ℂ :=
  ∑ p ∈ M.tuples V q, M.coefficient V q p • a.family.orbitalAt (blocks V) p

private theorem expand {I : Type} [Fintype I] [DecidableEq I] {P X : I → Type} [∀ i, AddCommGroup (X i)]
    [∀ i, Module ℂ (X i)] (s : ∀ i, Finset (P i)) (w : ∀ i, P i → ℂ)
    (O : ∀ i, P i → X i →ₗ[ℂ] ℂ) :
    productFunctional (fun i => ∑ p ∈ s i, w i p • O i p) =
      ∑ p ∈ Fintype.piFinset s, (∏ i, w i (p i)) • productFunctional (fun i => O i (p i)) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simp only [LinearMap.compMultilinearMap_apply, productFunctional_tprod, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_univ_sum s (fun i p => w i p * O i p (x i))

theorem product_eq_sum (q : M.Rows V) :
    productFunctional (fun i : blocks V => (M.family.atPlace i).row (q i)) =
      M.matchingSum V q := by
  simp_rw [M.row_sum]
  exact expand (I := ↥(blocks V)) (X := fun i => A.Local i) (P := fun i => A.Points i)
    (fun i => M.representatives i (q i)) (fun i => M.weight i (q i)) (fun i => a.orbital i)

end PlaceMatching

namespace TransferData

variable {S : Setting F} {d : S.Datum} {Z : GlobalCentralTorus S.G} {R : Realization d}
  {ζ : Z.Character} {T : TransferSetup R ζ} (D : TransferData T) (V : Finset (Place F))

theorem isTransferAt_iff_sum (f : T.source.At V) (g : T.target.At V) :
    IsTransferAt D V f g ↔ D.exceptional ⊆ V ∧ ∀ q : D.matrix.Rows V,
      D.stable.family.orbitalAt (blocks V) (fun i => (q i).val) g =
        D.matrix.matchingSum V q f := by
  unfold IsTransferAt MatchingFamily.MatchesAt
  exact and_congr_right fun _ => forall_congr' fun q => by rw [D.matrix.product_eq_sum V q]; rfl

/-- A tuple of matching local pairs selects a row and source indices. -/
def rowOf (x : ∀ v, T.Pair v) : ∀ i, D.matrix.Row i
  | none => ⟨fun w => (x (.inl w)).q.val, fun w => (x (.inl w)).q.property⟩
  | some p => (x (.inr p)).q

def pointsOf (x : ∀ v, T.Pair v) : ∀ i, T.source.Points i
  | none => fun w => (x (.inl w)).p
  | some p => (x (.inr p)).p

theorem mem_tuples_iff (h : S.IsAdmissible V) (x : ∀ v, T.Pair v) :
    (fun i : blocks V => pointsOf x i) ∈ D.matrix.tuples V (fun i => D.rowOf x i) ↔
      ∀ v ∈ V, (x v).p ∈ (D.classes v (x v).q).reps := by
  rw [PlaceMatching.tuples, Fintype.mem_piFinset]
  have joint : pointsOf x none ∈ D.matrix.representatives none (D.rowOf x none) ↔
      ∀ w, (x (.inl w)).p ∈ (D.classes (.inl w) (x (.inl w)).q).reps := by
    exact Fintype.mem_piFinset
  constructor
  · rintro H (w | p) hv
    · exact joint.mp (H ⟨none, none_mem_blocks V⟩) w
    · exact H ⟨some p, (some_mem_blocks V p).mpr hv⟩
  · rintro H ⟨_ | p, hi⟩
    · exact joint.mpr fun w => H (.inl w) (h.infinite_mem w)
    · exact H (.inr p) ((some_mem_blocks V p).mp hi)

private theorem blocks_eq : blocks V = insert none (V.toRight.image some) := by
  ext i
  cases i <;> simp

theorem coefficient_eq (h : S.IsAdmissible V) (x : ∀ v, T.Pair v) :
    D.matrix.coefficient V (fun i => D.rowOf x i) (fun i => pointsOf x i) =
      (D.factorAt V x : ℂ) := by
  have hl : V.toLeft = Finset.univ := by ext w; simp [h.infinite_mem w]
  unfold PlaceMatching.coefficient factorAt
  rw [Finset.prod_coe_sort (f := fun i => D.matrix.weight i (D.rowOf x i) (pointsOf x i)),
    blocks_eq, Finset.prod_insert (by simp), Finset.prod_image (by exact Option.some_injective _ |>.injOn),
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight, hl, Units.val_mul, Units.coe_prod,
    Units.coe_prod]
  rfl

theorem Normalization.coefficient_eq_absolute {P : T.ProductFormula} {b : T.BasePoint}
    (n : D.Normalization P b) (h : S.IsAdmissible V) (c : T.BasePoint) (x : T.AdelicPair) :
    D.matrix.coefficient V (fun i => D.rowOf x.atPlace i) (fun i => pointsOf x.atPlace i) =
      ((P.absolute c x * (∏ᶠ v ∈ (V : Set (Place F))ᶜ, P.canonical v (x.atPlace v))⁻¹ : ℂˣ) : ℂ) := by
  rw [D.coefficient_eq V h, n.factorAt_eq V h c x]

end TransferData
end Langlands.Endoscopy.Global
