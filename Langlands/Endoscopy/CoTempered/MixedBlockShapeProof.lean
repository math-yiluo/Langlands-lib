import Langlands.Endoscopy.CoTempered.MixedBlockShape
import Langlands.Endoscopy.CoTempered.MixedScalarCoordinates
import Langlands.Endoscopy.CoTempered.ShapeParityProof
import Langlands.Endoscopy.Parameter.ArthurColumns

/-! # Proof of the shape `φ₀ ⊠ S₂` of a mixed tensor block -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation
open Matrix

universe u v

namespace MixedBlockShape

section Constituents
variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The number of Jordan–Hölder constituents, counted with multiplicity, is the length of
the chosen composition series. -/
theorem card_weilConstituents (A : ContinuousObjects.{u,v} G) :
    Multiset.card (weilConstituents A) = seriesLength A := by
  classical
  let c : Fin (seriesLength A) → IrreducibleBasis.{u,v} G :=
    fun i => basisOf (continuousFiltrationGraded A (series A) i) (series_hasSimpleFactors A i)
  have hc : (coefficients A).mapRange Int.toNat rfl = ∑ i, Finsupp.single (c i) 1 := by
    ext x
    rw [Finsupp.mapRange_apply, coefficients, seriesSum, Finsupp.finsetSum_apply,
      Finsupp.finsetSum_apply]
    simp only [Langlands.VirtualRepresentation.generator, Finsupp.single_apply]
    rw [Finset.sum_boole, Finset.sum_boole, Int.toNat_natCast]
    simp only [c, Nat.cast_id]
  rw [weilConstituents, hc, map_sum]
  simp [Finsupp.toMultiset_single]

/-- A matrix representation whose Weil constituents form a single class is irreducible. -/
theorem isIrreducible_of_matrixConstituents {n : ℕ} (r : G →* ComplexGL n)
    {b : IrreducibleBasis.{u,0} G} (h : matrixConstituents r = {b}) :
    (matrixObject r).IsIrreducible := by
  unfold matrixConstituents at h
  split at h
  · rename_i cont
    let A : ContinuousObjects.{u,0} G := ⟨matrixObject r, cont⟩
    have hlen : seriesLength A = 1 := by
      rw [← card_weilConstituents A]
      exact (congrArg Multiset.card h).trans (Multiset.card_singleton b)
    have hs : HasCompositionSeriesLength A.val.obj (seriesLength A) :=
      ⟨series A, series_hasSimpleFactors A⟩
    rw [hlen] at hs
    obtain ⟨s, hs⟩ := hs
    have hcov := (LengthCriterionProof.hasSimpleFactors_iff_covBy s).mp hs 0
    rw [show (0 : Fin 1).castSucc = 0 from rfl, show (0 : Fin 1).succ = Fin.last 1 from rfl,
      s.subrepresentation_zero, s.subrepresentation_last] at hcov
    exact isSimpleOrder_iff_isAtom_top.mpr (bot_covBy_iff.mp hcov)
  · exact absurd h.symm (Multiset.singleton_ne_zero b)

end Constituents

section Bounded
variable {G : Type u} [Group G]

/-- A homomorphism whose matrices are a fixed continuous function of the matrices of a
homomorphism with bounded image has bounded image. -/
theorem boundedOnWeil_of_continuous {m n : ℕ} (φ : G →* ComplexGL m) (ψ : G →* ComplexGL n)
    (Q : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin m) (Fin m) ℂ) (hQ : Continuous Q)
    (hb : BoundedOnWeil ψ) (he : ∀ w, Q (ψ w).val = (φ w).val) : BoundedOnWeil φ := by
  let q := fun x : ComplexGL n => (Q x.val, MulOpposite.op (Q (x⁻¹).val))
  have hq : Continuous q :=
    (hQ.comp Units.continuous_val).prodMk
      (MulOpposite.continuous_op.comp (hQ.comp (Units.continuous_val.comp continuous_inv)))
  have hc := Units.isClosedEmbedding_embedProduct.isCompact_preimage (hb.image hq)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro _ ⟨w, rfl⟩
  refine ⟨ψ w, subset_closure (Set.mem_range_self w), ?_⟩
  change (Q (ψ w).val, MulOpposite.op (Q ((ψ w)⁻¹).val)) =
    ((φ w).val, MulOpposite.op ((φ w)⁻¹).val)
  rw [← map_inv, he, he, map_inv]

end Bounded

section Arthur

/-- The eigenvalues of the torus element `arthurTorus` on the monomial basis. -/
def weight (n : ℕ+) (s : Fin n) : ℂ := (2 : ℂ) ^ ((n : ℕ) - 1 - s.val) / 2 ^ s.val

theorem weight_injective (n : ℕ+) : Function.Injective (weight n) := by
  intro r s hrs
  unfold weight at hrs
  rw [div_eq_div_iff (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero), ← pow_add,
    ← pow_add] at hrs
  have h2 : (2 : ℕ) ^ ((n : ℕ) - 1 - r.val + s.val) = 2 ^ ((n : ℕ) - 1 - s.val + r.val) := by
    exact_mod_cast hrs
  have h3 := Nat.pow_right_injective le_rfl h2
  apply Fin.ext
  have hr := r.isLt
  have hs := s.isLt
  omega

theorem torus_eq (n : ℕ+) :
    (GlobalGL.arthurHom n GlobalGL.arthurTorus).val = diagonal (weight n) := by
  ext r s
  rw [GlobalGL.arthurHom_apply, GlobalGL.arthurEntry_torus, diagonal_apply]
  by_cases hrs : r = s
  · subst hrs
    simp [weight]
  · simp [hrs]

/-- A subspace stable under `S_n` contains the basis vector `e_k` as soon as it contains a
vector with nonzero `k`-th coordinate. -/
theorem single_mem {n : ℕ+} {U : Submodule ℂ (Fin n → ℂ)}
    (hU : ∀ d : SL₂, ∀ v ∈ U, (GlobalGL.arthurHom n d).val *ᵥ v ∈ U)
    {v : Fin n → ℂ} (hv : v ∈ U) {k : Fin n} (hk : v k ≠ 0) : Pi.single k 1 ∈ U := by
  have step : ∀ w ∈ U, ∀ c : ℂ, (fun l => (weight n l - c) * w l) ∈ U := by
    intro w hw c
    have h1 := hU GlobalGL.arthurTorus w hw
    rw [torus_eq] at h1
    have h2 := U.sub_mem h1 (U.smul_mem c hw)
    convert h2 using 1
    funext l
    simp [mulVec_diagonal, sub_mul]
  have prod : ∀ s : Finset (Fin n),
      (fun l => (∏ i ∈ s, (weight n l - weight n i)) * v l) ∈ U := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hv
    | insert i s hi ih =>
      convert step _ ih (weight n i) using 1
      funext l
      rw [Finset.prod_insert hi]
      ring
  have hw := prod (Finset.univ.erase k)
  have hc : ∏ i ∈ Finset.univ.erase k, (weight n k - weight n i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hi) (weight_injective n h).symm
  have he : (fun l => (∏ i ∈ Finset.univ.erase k, (weight n l - weight n i)) * v l) =
      ((∏ i ∈ Finset.univ.erase k, (weight n k - weight n i)) * v k) • Pi.single k 1 := by
    funext l
    by_cases hl : l = k
    · rw [hl]
      simp
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩) (sub_self _)]
      simp [hl]
  rw [he] at hw
  have := U.smul_mem ((∏ i ∈ Finset.univ.erase k, (weight n k - weight n i)) * v k)⁻¹ hw
  rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hc hk), one_smul] at this

/-- The symmetric power `S_n` of the standard representation of `SL₂(ℂ)`, in the matrices
`GlobalGL.arthurHom n`, is irreducible. -/
theorem arthur_irreducible (n : ℕ+) (U : Submodule ℂ (Fin n → ℂ))
    (hU : ∀ d : SL₂, ∀ v ∈ U, (GlobalGL.arthurHom n d).val *ᵥ v ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases h0 : U = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv0
  have ek := single_mem hU hv hk
  let N : SL₂ := ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩
  let L : SL₂ := ⟨!![1, 0; 1, 1], by simp [det_fin_two]⟩
  have e0 : Pi.single (⟨0, n.pos⟩ : Fin n) 1 ∈ U := by
    refine single_mem hU (hU N _ ek) ?_
    rw [mulVec_single_one, col_apply, GlobalGL.arthurHom_apply]
    simp [GlobalGL.arthurEntry, N, Polynomial.coeff_zero_eq_eval_zero]
  have hall : ∀ i : Fin n, Pi.single i 1 ∈ U := by
    intro i
    refine single_mem hU (hU L _ e0) ?_
    rw [mulVec_single_one, col_apply, GlobalGL.arthurHom_apply]
    have hi := i.isLt
    have hc : ((n : ℕ) - 1).choose i.val ≠ 0 := (Nat.choose_pos (by omega)).ne'
    simpa [GlobalGL.arthurEntry, L, Polynomial.coeff_one_add_X_pow] using hc
  rw [eq_top_iff, ← (Pi.basisFun ℂ (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [Pi.basisFun_apply]
  exact hall i

end Arthur

section Span

/-- A subspace stable under a family of matrices spanning all matrices is `⊥` or `⊤`. -/
theorem eq_bot_or_top_of_span {k : ℕ} {ι : Type*} (f : ι → Matrix (Fin k) (Fin k) ℂ)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) (U : Submodule ℂ (Fin k → ℂ))
    (hU : ∀ i, ∀ v ∈ U, f i *ᵥ v ∈ U) : U = ⊥ ∨ U = ⊤ := by
  have key (M : Matrix (Fin k) (Fin k) ℂ) : ∀ x ∈ U, M *ᵥ x ∈ U := by
    let K : Submodule ℂ (Matrix (Fin k) (Fin k) ℂ) :=
      { carrier := {M | ∀ x ∈ U, M *ᵥ x ∈ U}
        add_mem' := by
          intro M M' hM hM' x hx
          rw [add_mulVec]
          exact U.add_mem (hM x hx) (hM' x hx)
        zero_mem' := by
          intro x _
          rw [zero_mulVec]
          exact U.zero_mem
        smul_mem' := by
          intro c M hM x hx
          rw [smul_mulVec]
          exact U.smul_mem c (hM x hx) }
    have hle : Submodule.span ℂ (Set.range f) ≤ K := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩ x hx
      exact hU i x hx
    rw [hspan] at hle
    exact hle (Submodule.mem_top (x := M))
  by_cases hU0 : U = ⊥
  · exact Or.inl hU0
  · right
    obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
    rw [eq_top_iff]
    intro y _
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx0
    let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun a b => if b = i then y a * (x i)⁻¹ else 0
    have hM : M *ᵥ x = y := by
      ext a
      simp [M, mulVec, dotProduct, ite_mul, hi]
    rw [← hM]
    exact key M x hxU

/-- The matrices of `S_n` span all matrices. -/
theorem arthur_span (n : ℕ+) :
    Submodule.span ℂ (Set.range fun d : SL₂ => (GlobalGL.arthurHom n d).val) = ⊤ := by
  have : Representation.IsIrreducible (LinearAlgebra.matrixAction (GlobalGL.arthurHom n)) :=
    ShapeParity.isIrreducible_of_submodule n.pos (GlobalGL.arthurHom n) (arthur_irreducible n)
  exact LinearAlgebra.matrix_span_eq_top_of_irreducible (GlobalGL.arthurHom n)

/-- The matrices of an irreducible matrix representation span all matrices. -/
theorem span_of_isIrreducible {G : Type u} [Group G] {h : ℕ} (r : G →* ComplexGL h)
    (hr : (matrixObject r).IsIrreducible) :
    Submodule.span ℂ (Set.range fun w => (r w).val) = ⊤ := by
  have : Representation.IsIrreducible (LinearAlgebra.matrixAction r) := hr
  exact LinearAlgebra.matrix_span_eq_top_of_irreducible r

end Span

section Base
variable {W : Type u} [Group W] [TopologicalSpace W]

/-- On a parameter trivial on the Deligne `SL₂`, the Weil–Deligne restriction is the
restriction to the Weil group. -/
theorem wdWeil_eq_of_trivial [IsTopologicalGroup W] {N : ℕ} (ν : WeilNorm W)
    (φ : LRep nonarchimedean W N) (ht : ∀ y : SL₂, φ.val (1, y) = 1) :
    wdWeil ν φ = φ.val.comp (MonoidHom.inl W SL₂) := by
  refine MonoidHom.ext fun w => ?_
  change φ.val (w, ν.diagonal w) = φ.val (w, 1)
  rw [show ((w, ν.diagonal w) : W × SL₂) = (w, 1) * (1, ν.diagonal w) by simp, map_mul, ht,
    mul_one]

theorem blockRep_bounded {h : ℕ} (τ : LRep nonarchimedean W h) (ht : TemperedL τ) (a : ℕ+) :
    BoundedOnWeil (aWeil (GlobalGL.blockRep a τ).val) := by
  have hs : BoundedOnWeil (fun _ : W => GlobalGL.arthurHom a 1) := by
    rw [BoundedOnWeil, Set.range_const, closure_singleton]
    exact isCompact_singleton
  exact boundedOnWeil_tensor ht hs

/-- The swapped block with value `τ(w,c) ⊗ S_a(d)` at `((w,d),c)`.
If `τ` is trivial on the Deligne `SL₂`, this is `τ|_W ⊠ S_a ⊠ S_1` with trivial Arthur action. -/
def baseRep {h : ℕ} (τ : LRep nonarchimedean W h) (ht : TemperedL τ) (a : ℕ+) :
    ARep nonarchimedean W (h * a) :=
  swapRep ⟨(GlobalGL.blockRep a τ).val, (GlobalGL.blockRep a τ).property, blockRep_bounded τ ht a⟩

theorem baseRep_apply {h : ℕ} (τ : LRep nonarchimedean W h) (ht : TemperedL τ) (a : ℕ+)
    (w : W) (d c : SL₂) :
    (baseRep τ ht a).val ((w, d), c) = tensorGL (τ.val (w, c), GlobalGL.arthurHom a d) := rfl

theorem baseRep_irreducible {h : ℕ} (τ : LRep nonarchimedean W h) (ht : TemperedL τ) (a : ℕ+)
    (hirr : (matrixObject (τ.val.comp (MonoidHom.inl W SL₂))).IsIrreducible) :
    ∀ U : Submodule ℂ (Fin (h * a) → ℂ),
      (∀ g, ∀ v ∈ U, ((baseRep τ ht a).val g).val *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤ := by
  intro U hU
  refine eq_bot_or_top_of_span (fun g => ((baseRep τ ht a).val g).val) ?_ U hU
  have hspan := ShapeParity.span_tensorMatrix (span_of_isIrreducible _ hirr) (arthur_span a)
  rw [eq_top_iff, ← hspan]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨w, rfl⟩, _, ⟨d, rfl⟩, rfl⟩
  exact ⟨((w, d), 1), rfl⟩

end Base

section Block
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- A parameter conjugate to `arthurBlock τ a b` bounds the Weil image of `τ`. -/
theorem tempered_of_simConj {h : ℕ} (τ : LRep nonarchimedean (weilSubgroup F E) h)
    (a b : ℕ+) {n : ℕ} (A : ARep nonarchimedean (weilSubgroup F E) n)
    (hA : SimConj (fun t => (A.val t).val) (arthurBlock τ a b)) : TemperedL τ := by
  obtain ⟨e, P, hP⟩ := hA
  let j : Fin h → Fin n := fun i => e ((i, ⟨0, a.pos⟩), ⟨0, b.pos⟩)
  have hone (c : ℕ+) (x y : Fin c) :
      GlobalGL.arthurEntry c 1 x y = if x = y then 1 else 0 := by
    rw [← GlobalGL.arthurHom_apply, map_one, Units.val_one, Matrix.one_apply]
  let Pm : Matrix (Fin n) (Fin n) ℂ := P
  let Pinv : Matrix (Fin n) (Fin n) ℂ := (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)
  have hQ : Continuous fun M : Matrix (Fin n) (Fin n) ℂ => (Pm * M * Pinv).submatrix j j :=
    ((continuous_const.mul continuous_id).mul continuous_const).matrix_submatrix j j
  apply boundedOnWeil_of_continuous (τ.val.comp (MonoidHom.inl _ SL₂))
    (A.val.comp ((MonoidHom.inl _ SL₂).comp (MonoidHom.inl _ SL₂)))
    (fun M => (Pm * M * Pinv).submatrix j j) hQ A.property.2
  intro w
  have h1 := hP ((w, 1), 1)
  dsimp only at h1
  have h2 : Pm * (A.val ((w, 1), 1)).val * Pinv =
      reindex e e (arthurBlock τ a b ((w, 1), 1)) := by
    change (P : Matrix (Fin n) (Fin n) ℂ) * (A.val ((w, 1), 1)).val *
      ((P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = _
    rw [h1, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  ext i k
  change (Pm * (A.val ((w, 1), 1)).val * Pinv).submatrix j j i k = (τ.val (w, 1)).val i k
  rw [h2]
  change arthurBlock τ a b ((w, 1), 1) (e.symm (j i)) (e.symm (j k)) = _
  simp only [j, Equiv.symm_apply_apply]
  simp [arthurBlock, hone]

/-- The standard representation of the Arthur `SL₂` has the matrices of `SL₂`. -/
theorem planeRep_true_val (x : ASource nonarchimedean (weilSubgroup F E)) :
    ((Index.planeRep (weilSubgroup F E) true).val x).val = (x.2 : Matrix (Fin 2) (Fin 2) ℂ) :=
  rfl

theorem trace_arthurHom_two (c : SL₂) :
    trace (GlobalGL.arthurHom 2 c).val = trace (c : Matrix (Fin 2) (Fin 2) ℂ) := by
  show ∑ i : Fin 2, GlobalGL.arthurEntry 2 c i i = ∑ i : Fin 2, (c : Matrix (Fin 2) (Fin 2) ℂ) i i
  simp [Fin.sum_univ_two, GlobalGL.arthurEntry]

end Block

end MixedBlockShape

open MixedBlockShape in
/-- `MixedBlockShapeStatement`: a block conjugate to `τ ⊠ S_a ⊠ S₂`, with `τ` trivial on the
Deligne `SL₂` and irreducible on the Weil group, has the shape `φ₀ ⊠ S₂` with
`φ₀ = τ ⊠ S_a`. -/
theorem mixedBlockShape : MixedBlockShapeStatement.{u} := by
  intro p _ F E h τ b hτ hτc a n A hA
  have hirr : (matrixObject (τ.val.comp (MonoidHom.inl _ SL₂))).IsIrreducible := by
    rw [wdWeil_eq_of_trivial (artinNorm F E) τ hτ] at hτc
    exact isIrreducible_of_matrixConstituents _ hτc
  have hh : 0 < h := by
    have h0 := rank_pos_of_isIrreducible _ hirr
    have hr : (matrixObject (τ.val.comp (MonoidHom.inl _ SL₂))).rank = h :=
      Module.finrank_fin_fun ℂ
    omega
  have ht : TemperedL τ := tempered_of_simConj τ a 2 A hA
  refine ⟨⟨h * a, Nat.mul_pos hh a.pos, baseRep τ ht a, ?_, baseRep_irreducible τ ht a hirr, ?_⟩⟩
  · intro c
    change tensorGL (τ.val (1, c), GlobalGL.arthurHom a 1) = 1
    rw [hτ c, map_one]
    exact map_one tensorGL
  · intro w d c
    refine (hA.trace_eq ((w, d), c)).trans ?_
    rw [trace_arthurBlock, baseRep_apply, planeRep_true_val, trace_arthurHom_two]
    change _ = trace (tensorMatrix (τ.val (w, c)).val (GlobalGL.arthurHom a d).val) * _
    rw [ShapeParity.trace_tensorMatrix,
      show τ.val (w, c) = τ.val (w, 1) by
        rw [show ((w, c) : weilSubgroup F E × SL₂) = (w, 1) * (1, c) by simp, map_mul, hτ c,
          mul_one]]

end Langlands.Endoscopy.CoTempered
