import Langlands.BaseChange.Unitary.AdjointPatternSplitting
import Langlands.BaseChange.Unitary.BlockSimilitudePoints

/-! # Scalar extension and points of a split adjoint pattern -/

set_option autoImplicit false
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary.PartnerProjection

open Shimura MatrixPattern Shimura.AlgebraInvolution.SchemeModel

variable {W : Type u} {bar : W → W} {n : ℕ} {R : Type u} [CommRing R]
  {E : W → Type u} [∀ w, CommRing (E w)] [∀ w, Algebra R (E w)]
  {c : ∀ w, E (bar w) →ₐ[R] E w} (P : PartnerProjection c)
  (S : Type u) [CommRing S] [Algebra R S]

/-- Evaluate the selected tensor factor over a test algebra. -/
def evaluate : S ⊗[R] E P.index →ₐ[S] S :=
  (Algebra.TensorProduct.rid R S S).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id S S) P.proj)

@[simp] theorem evaluate_tmul (s : S) (x : E P.index) :
    P.evaluate S (s ⊗ₜ[R] x) = P.proj x • s := rfl

variable [Fintype W] [DecidableEq W]

private theorem scalar_baseChange (x : ∀ w, S ⊗[R] E w) (w : W) :
    ((1 : S) ⊗ₜ[R] P.e w) * algebraMap S (S ⊗[R] E w) (P.evaluate S (x P.index)) =
      ((1 : S) ⊗ₜ[R] P.e w) * x w := by
  obtain ⟨y,rfl⟩ := (Algebra.TensorProduct.piRight R S S E).surjective x
  induction y using TensorProduct.inductionOn with
  | tmul s y =>
    change ((1 : S) ⊗ₜ[R] P.e w) * ((P.proj (y P.index) • s) ⊗ₜ[R] (1 : E w)) =
      ((1 : S) ⊗ₜ[R] P.e w) * (s ⊗ₜ[R] y w)
    rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, P.scalar]
  | add x y hx hy =>
    simpa only [map_add, Pi.add_apply, mul_add] using congrArg₂ (· + ·) hx hy

/-- The selected idempotent and projection after an arbitrary scalar extension. -/
def baseChange : PartnerProjection (E := fun w => S ⊗[R] E w) (bar := bar) (baseChangePartnerConj bar c S) where
  index := P.index
  proj := P.evaluate S
  e w := (1 : S) ⊗ₜ[R] P.e w
  proj_e := by rw [evaluate_tmul, P.proj_e, one_smul]
  off w hw := by rw [P.off w hw, TensorProduct.tmul_zero]
  exchange w := by
    change (1 : S) ⊗ₜ[R] c w (P.e (bar w)) = 1 - (1 : S) ⊗ₜ[R] P.e w
    rw [P.exchange, TensorProduct.tmul_sub]; rfl
  scalar := P.scalar_baseChange S

variable (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)
  (p : AdjointPattern bar n) {κ : W → Type u} [∀ w, Fintype (κ w)]
  (b : ∀ w, Module.Basis (κ w) R (E w))

local notation "R₀" => CommRingCat.of R
local notation "𝒜" T => (Opposite.unop (Functor.obj (algΓ R₀) T) : CommAlgCat R₀)

/-- The projected supported matrix unit and multiplier of a test point. -/
def splitPoints (T : Over (Spec R₀)) : (T ⟶ (p.group c hc b).X) ≃*
    ((P.baseChange (𝒜 T)).selected p)ˣ × (𝒜 T)ˣ :=
  (p.matrixPoints c hc b T).trans <|
    (P.baseChange (𝒜 T)).equiv p (baseChangePartnerConj_involutive bar c hc (𝒜 T))

private theorem evaluate_entry_map {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (x : A ⊗[R] p.algebra R E) (i j : Fin n) :
    P.evaluate B ((piBaseChangeEquiv R E p.rel p.refl p.trans B
      (AlgebraInvolution.changeCoefficients f.hom x)).val P.index i j) =
    f (P.evaluate A ((piBaseChangeEquiv R E p.rel p.refl p.trans A x).val P.index i j)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    change P.evaluate B ((piBaseChangeEquiv R E p.rel p.refl p.trans B
      (f a ⊗ₜ[R] x)).val P.index i j) = _
    rw [piBaseChangeEquiv_tmul_apply, piBaseChangeEquiv_tmul_apply, evaluate_tmul, evaluate_tmul]
    exact (f.hom.toLinearMap.map_smul _ _).symm
  | add x y hx hy =>
    simp only [map_add, Subalgebra.coe_add, Pi.add_apply, Matrix.add_apply, hx, hy]

set_option maxHeartbeats 600000 in
theorem splitPoints_entry {T T' : Over (Spec R₀)} (a : T' ⟶ T) (x : T ⟶ (p.group c hc b).X)
    (i j : Fin n) :
    (P.splitPoints hc p b T' (a ≫ x)).1.val.val i j =
      a.left.appTop ((P.splitPoints hc p b T x).1.val.val i j) := by
  change P.evaluate (𝒜 T') ((piBaseChangeEquiv R E p.rel p.refl p.trans (𝒜 T')
    (pointsEquiv (p.entryBasis b) (p.adjoint c hc) T' (a ≫ x)).val.1.val).val P.index i j) = _
  rw [pointsEquiv_naturality (p.entryBasis b) (p.adjoint c hc) a x]
  exact P.evaluate_entry_map p ((algΓ R₀).map a).unop
    (pointsEquiv (p.entryBasis b) (p.adjoint c hc) T x).val.1.val i j

set_option maxHeartbeats 600000 in
theorem splitPoints_scalar {T T' : Over (Spec R₀)} (a : T' ⟶ T) (x : T ⟶ (p.group c hc b).X) :
    (P.splitPoints hc p b T' (a ≫ x)).2.val = a.left.appTop (P.splitPoints hc p b T x).2.val := by
  change (pointsEquiv (p.entryBasis b) (p.adjoint c hc) T' (a ≫ x)).val.2.val = _
  rw [pointsEquiv_naturality (p.entryBasis b) (p.adjoint c hc) a x]
  rfl

open AdjointPattern Langlands.GroupScheme


set_option maxHeartbeats 800000 in
theorem mem_diagonal {T : Over (Spec (CommRingCat.of R))} (x : T ⟶ (p.group c hc b).X) :
    x ∈ (SubgroupFunctor.range (inclusionHom c hc b (diagonal_le p))).carrier T ↔
      ∀ i j, i ≠ j → (P.splitPoints hc p b T x).1.val.val i j = 0 := by
  rw [mem_range_inclusionHom_iff]
  exact (P.baseChange (𝒜 T)).diagonal_iff p (baseChangePartnerConj_involutive bar c hc (𝒜 T))
    (p.matrixPoints c hc b T x)

variable (B : W → GeneralLinear.BlockShape n) (hB : ∀ w, B (bar w) = (B w).reverse)

set_option maxHeartbeats 800000 in
theorem mem_upper {T : Over (Spec (CommRingCat.of R))} (x : T ⟶ ((blocks B hB).group c hc b).X) :
    x ∈ (SubgroupFunctor.range (inclusionHom c hc b (upper_le_blocks B hB))).carrier T ↔
      ∀ i j, j < i → (P.splitPoints hc (blocks B hB) b T x).1.val.val i j = 0 := by
  rw [mem_range_inclusionHom_iff]
  let y := (blocks B hB).matrixPoints c hc b T x
  refine Iff.trans ?_ ((P.baseChange (𝒜 T)).upper_iff (blocks B hB)
    (baseChangePartnerConj_involutive bar c hc (𝒜 T)) y)
  constructor
  · exact fun h w i j hij => h w i j (fun h' => hij.not_ge h'.2)
  · intro h w i j hij
    by_cases hle : i ≤ j
    · exact y.val.1.val.property w (Set.mem_univ w) i j (fun hs => hij ⟨hs, hle⟩)
    · exact h w i j (lt_of_not_ge hle)

set_option maxHeartbeats 800000 in
theorem mem_unitriangular {T : Over (Spec (CommRingCat.of R))} (x : T ⟶ ((upper B hB).group c hc b).X) :
    x ∈ (SubgroupFunctor.range (unitriangularHom B hB c hc b)).carrier T ↔
      (P.splitPoints hc (upper B hB) b T x).2 = 1 ∧
      ∀ i, (P.splitPoints hc (upper B hB) b T x).1.val.val i i = 1 := by
  rw [mem_range_unitriangularHom_iff]
  let y := (upper B hB).matrixPoints c hc b T x
  have hu : ∀ w i j, j < i → y.val.1.val.val w i j = 0 := fun w i j hij =>
    y.val.1.val.property w (Set.mem_univ w) i j (fun h => hij.not_ge h.2)
  exact and_congr_right fun hm => (P.baseChange (𝒜 T)).diagonal_one_iff (upper B hB)
    (baseChangePartnerConj_involutive bar c hc (𝒜 T)) y hu hm

set_option maxHeartbeats 800000 in
theorem splitPoints_inclusion {T : Over (Spec (CommRingCat.of R))} {p q : AdjointPattern bar n} (h : p ≤ q)
    (x : T ⟶ (p.group c hc b).X) :
    let y := P.splitPoints hc q b T (x ≫ (inclusionHom c hc b h).hom.hom)
    y.1.val.val = (P.splitPoints hc p b T x).1.val.val ∧ y.2 = (P.splitPoints hc p b T x).2 := by
  unfold splitPoints
  simp only [MulEquiv.trans_apply, matrixPoints_inclusion]
  exact ⟨rfl,rfl⟩

end Langlands.BaseChange.Unitary.PartnerProjection
