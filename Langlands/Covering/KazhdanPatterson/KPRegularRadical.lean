import Langlands.Covering.KazhdanPatterson.KPFieldPairing
import Langlands.BaseChange.KappaTrivialCentralizerRestrictionProof
import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Mathlib.RingTheory.Etale.Field

/-! # The radical of the adjusted commutator on regular tori -/

noncomputable section

namespace Langlands.KazhdanPatterson.KPCommutatorData

open GeneralLinear (BlockShape)
open BaseChange Module JacquetLanglands

variable {F A : Type} [Field F] [CommGroup A] {H : Fˣ →* Fˣ →* A}
  (D : KPCommutatorData H) {r n : ℕ}

private theorem conjugate_blocks {R : Type} [CommRing R] [Algebra F R]
    (b : Basis (Fin r) F R) (u : Rˣ) {m : ℕ} (E : Fin m → Type)
    [∀ i, Field (E i)] [∀ i, Algebra F (E i)] [∀ i, FiniteDimensional F (E i)]
    (e : R ≃ₐ[F] ∀ i, E i) :
    ∃ (B : BlockShape r) (K : Fin B.length → Type) (_ : ∀ i, Field (K i))
      (_ : ∀ i, Algebra F (K i)) (_ : ∀ i, FiniteDimensional F (K i))
      (c : ∀ i, Basis (Fin (B.size i)) F (K i)) (x : ∀ i, (K i)ˣ) (z : GeneralLinear r F),
      z * Units.map (Algebra.leftMulMatrix b).toMonoidHom u * z⁻¹ =
        B.leviEmbedding F (fun i => multiplicationMatrix (c i) (x i)) := by
  classical
  have hsum : ∑ i, finrank F (E i) = r := by
    rw [← finrank_pi_fintype, ← e.toLinearEquiv.finrank_eq, finrank_eq_card_basis b, Fintype.card_fin]
  let B : BlockShape r := ⟨m, fun i => finrank F (E i), fun _ => finrank_pos, hsum⟩
  let c (i : Fin m) : Basis (Fin (B.size i)) F (E i) := Module.finBasis F (E i)
  let x (i : Fin m) : (E i)ˣ := Units.map ((Pi.evalMonoidHom E i).comp e.toMonoidHom) u
  let d := ((Pi.basis c).reindex B.indexEquiv).map e.symm.toLinearEquiv
  let z : GeneralLinear r F :=
    ⟨d.toMatrix b, b.toMatrix d, d.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip d⟩
  refine ⟨B, E, inferInstance, inferInstance, inferInstance, c, x, z, ?_⟩
  apply Units.ext
  change d.toMatrix b * Algebra.leftMulMatrix b (u : R) * b.toMatrix d = _
  have he : d.toMatrix b * Algebra.leftMulMatrix b (u : R) * b.toMatrix d =
      Algebra.leftMulMatrix d (u : R) := by simp [Algebra.leftMulMatrix_apply]
  rw [he]
  apply Matrix.ext
  intro p q
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective p
  obtain ⟨⟨j, l⟩, rfl⟩ := B.indexEquiv.surjective q
  rw [Algebra.leftMulMatrix_eq_repr_mul, Basis.map_repr, Basis.map_apply,
    LinearEquiv.trans_apply, Basis.repr_reindex_apply, Basis.reindex_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Pi.basis_repr, Pi.basis_apply]
  change (c i).repr ((e ((u : R) * e.symm (Pi.single j (c j l)))) i) a = _
  rw [map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply]
  by_cases hij : i = j
  · subst j
    rw [Pi.single_eq_same]
    refine Eq.trans ?_ (B.leviEmbedding_apply_same F
      (fun i => multiplicationMatrix (c i) (x i)) i a l).symm
    exact (Algebra.leftMulMatrix_eq_repr_mul (c i) (x i : E i) a l).symm
  · rw [Pi.single_eq_of_ne hij, mul_zero, map_zero, Finsupp.zero_apply]
    exact (B.leviEmbedding_apply_ne F (fun i => multiplicationMatrix (c i) (x i)) a l hij).symm

private theorem root_of_blocks (hr : 0 < r)
    (hfield : ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] (a : Eˣ),
      (∀ b, D.fieldPairing E a b = 1) → ∃ w : Eˣ, w ^ n = a)
    (B : BlockShape r) (E : Fin B.length → Type) [∀ i, Field (E i)]
    [∀ i, Algebra F (E i)] [∀ i, FiniteDimensional F (E i)]
    (c : ∀ i, Basis (Fin (B.size i)) F (E i)) (x : ∀ i, (E i)ˣ)
    (h : ∀ y, Commute (B.leviEmbedding F (fun i => multiplicationMatrix (c i) (x i))) y →
      D.adjusted (B.leviEmbedding F (fun i => multiplicationMatrix (c i) (x i))) y = 1) :
    ∃ w : GeneralLinear r F, w ^ n = B.leviEmbedding F (fun i => multiplicationMatrix (c i) (x i)) := by
  have hx (i : Fin B.length) : ∃ w : (E i)ˣ, w ^ n = x i := by
    apply hfield (E i)
    intro b
    let y : ∀ j, (E j)ˣ := Pi.mulSingle i b
    have hc : Commute (fun j => multiplicationMatrix (c j) (x j) : B.Levi F)
        (fun j => multiplicationMatrix (c j) (y j)) := by
      show _ * _ = _ * _
      funext j
      exact ((Commute.all (x j) (y j)).map (Units.map (Algebra.leftMulMatrix (c j)).toMonoidHom)).eq
    have he := h _ (hc.map (B.leviEmbedding F))
    rw [D.blocks hr, Finset.prod_eq_single i] at he
    · simpa only [← D.fieldPairing_apply, y, Pi.mulSingle_eq_same] using he
    · intro j _ hj
      rw [← D.fieldPairing_apply, show y j = 1 by simp [y, hj], map_one]
    · simp
  choose w hw using hx
  refine ⟨B.leviEmbedding F (fun i => multiplicationMatrix (c i) (w i)), ?_⟩
  rw [← map_pow]
  congr 1
  funext i
  rw [Pi.pow_apply, ← hw i]
  exact (map_pow (Units.map (Algebra.leftMulMatrix (c i)).toMonoidHom) (w i) n).symm

/-- For regular semisimple matrices, nondegeneracy on finite field extensions
suffices to detect powers by the adjusted commutator on the centralizer. -/
theorem regular_root (hr : 0 < r)
    (hfield : ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] (a : Eˣ),
      (∀ b, D.fieldPairing E a b = 1) → ∃ w : Eˣ, w ^ n = a)
    (g : GeneralLinear r F) (hg : IsRegularSemisimple g)
    (h : ∀ y, Commute g y → D.adjusted g y = 1) :
    ∃ w : GeneralLinear r F, w ^ n = g := by
  classical
  let p := g.val.charpoly
  obtain ⟨b, hb⟩ := exists_basis_leftMulMatrix_root g.val hg
  have hu : IsUnit (AdjoinRoot.root p) := by
    have hmat : IsUnit (Algebra.leftMulMatrix b (AdjoinRoot.root p)) := hb.symm ▸ g.isUnit
    rwa [Algebra.leftMulMatrix_apply, LinearMap.isUnit_toMatrix_iff, Algebra.lmul_isUnit_iff] at hmat
  have he := (regularMatrixCentralizerAlgebra F r g.val hg).1
  obtain ⟨I, hI, L, hL, hFL, e, hf⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod F (AdjoinRoot p)).mp he
  let : Fintype I := Fintype.ofFinite I
  let _ (i : I) : Module.Finite F (L i) := (hf i).1
  obtain ⟨B, E, _, _, _, c, x, z, hz⟩ := conjugate_blocks b hu.unit _
    (e.trans (AlgEquiv.piCongrLeft' F L (Fintype.equivFin I)))
  rw [show Units.map (Algebra.leftMulMatrix b).toMonoidHom hu.unit = g from Units.ext hb] at hz
  have hc : ∀ y, Commute (z * g * z⁻¹) y → D.adjusted (z * g * z⁻¹) y = 1 := by
    intro y hy
    have heq : z⁻¹ * (z * g * z⁻¹) * (z⁻¹)⁻¹ = g := by group
    have hy' := hy.conj z⁻¹
    rw [heq] at hy'
    rw [← D.conj z⁻¹ hy, heq, h _ hy']
  rw [hz] at hc
  obtain ⟨w, hw⟩ := D.root_of_blocks hr hfield B E c x hc
  refine ⟨z⁻¹ * w * (z⁻¹)⁻¹, ?_⟩
  rw [conj_pow, hw, ← hz]
  group

end Langlands.KazhdanPatterson.KPCommutatorData
