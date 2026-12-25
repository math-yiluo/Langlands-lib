import Langlands.Endoscopy.Archimedean.ImaginarySupport
import Langlands.Endoscopy.Archimedean.PaleyWienerBasis
import Langlands.Endoscopy.Archimedean.EllipticCoordinatesProof

/-! # Reading the support of entire families on unitary twists -/

noncomputable section

namespace Langlands.Endoscopy.Archimedean.PW

universe l x i b c z j a t

namespace Blocks.Coordinates

open scoped InnerProductSpace

variable {X V I J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {D : Blocks X V} (a : D.Coordinates I) (b : D.Coordinates J)

/-- Pairing with an orthogonal basis vector reads its coordinate. -/
private theorem inner_eq (i : I) (v : V) :
    ⟪a.basis i, v⟫_ℂ = ⟪a.basis i, a.basis i⟫_ℂ * a.basis.repr v i := by
  classical
  have h : innerₛₗ ℂ (a.basis i) = ⟪a.basis i, a.basis i⟫_ℂ • a.basis.coord i := by
    apply a.basis.ext
    intro k
    change ⟪a.basis i, a.basis k⟫_ℂ = ⟪a.basis i, a.basis i⟫_ℂ * a.basis.repr (a.basis k) i
    rw [Module.Basis.repr_self_apply]
    by_cases e : k = i
    · simp [e]
    · simp [e, a.perp i k (Ne.symm e)]
  exact DFunLike.congr_fun h v

/-- Only vectors of the same block occur in the expansion of a basis vector
of a second compatible basis. -/
private theorem label_eq (j : J) (i : I) (hi : i ∈ (a.basis.repr (b.basis j)).support) :
    a.label i = b.label j := by
  by_contra hn
  have h := D.perp _ _ hn _ (a.mem i) _ (b.mem j)
  rw [a.inner_eq] at h
  exact (mul_ne_zero (inner_self_ne_zero.mpr (a.basis.ne_zero i))
    (Finsupp.mem_support_iff.mp hi)) h

/-- A finite set of indices in one block has at most `D.width` elements,
since the corresponding vectors are linearly independent. -/
private theorem card_le (s : Finset I) (x : X) (hs : ∀ i ∈ s, a.label i = x) :
    s.card ≤ D.width := by
  let _ := D.finite x
  let v : ↥s → D.subspace x := fun i => ⟨a.basis i, by rw [← hs i i.property]; exact a.mem i⟩
  have hi : LinearIndependent ℂ v := LinearIndependent.of_comp (D.subspace x).subtype
    (a.basis.linearIndependent.comp (fun i : s => i.val) Subtype.val_injective)
  simpa using hi.fintype_card_le_finrank.trans (D.rank_le x)

/-- Each block contains finitely many vectors of a compatible basis. -/
theorem finite_label (ξ : X) : {i | a.label i = ξ}.Finite := by
  by_contra h
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq h (D.width + 1)
  have hle := a.card_le s ξ fun _ hi => hs hi
  omega

/-- A nonzero value on a vector of the second basis is a nonzero value on a
vector of the first basis in the same block. -/
private theorem nonzero_in_block (F : V →ₗ[ℂ] (Parameter D.dim → ℂ)) (w : Parameter D.dim)
    (j : J) (h : F (b.basis j) w ≠ 0) : ∃ i, a.label i = b.label j ∧ F (a.basis i) w ≠ 0 := by
  by_contra! e
  apply h
  rw [← a.basis.linearCombination_repr (b.basis j), Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_eq_zero fun i hi => by rw [e i (a.label_eq b j i hi), smul_zero]

/-- A block row of a Paley–Wiener family is nonzero exactly when some vector
of the second basis in that block has a nonzero value at an imaginary point. -/
theorem imaginary_support (ξ : X) (f : a.data.Space) :
    (∃ i, a.label i = ξ ∧ ∃ w, a.data.read f i w ≠ 0) ↔
    ∃ j, b.label j = ξ ∧ ∃ w : imaginary D.dim,
      a.extend (a.data.read f) (b.basis j) w.val ≠ 0 := by
  let F := a.extend (a.data.read f)
  have he (i : I) : F (a.basis i) = a.data.read f i := by
    unfold F extend
    erw [Module.Basis.constr_basis]
  constructor
  · rintro ⟨i, rfl, w, hw⟩
    have hn : ∃ z : imaginary D.dim, F (a.basis i) z.val ≠ 0 := by
      by_contra! h
      obtain ⟨r, hr⟩ := (show ∃ r, a.data.read f ∈ a.data.stage r from f.2)
      have hd : Differentiable ℂ (F (a.basis i)) := by rw [he]; exact hr.1 i
      have hz : F (a.basis i) = 0 := entire_ext_imaginary hd (differentiable_const _) h
      apply hw
      rw [← he, hz]
      rfl
    obtain ⟨z, hz⟩ := hn
    obtain ⟨j, hj, h⟩ := b.nonzero_in_block a F z.val i hz
    exact ⟨j, hj, z, h⟩
  · rintro ⟨j, rfl, z, hz⟩
    obtain ⟨i, hi, h⟩ := a.nonzero_in_block b F z.val j hz
    rw [he] at h
    exact ⟨i, hi, z.val, h⟩

end Blocks.Coordinates

namespace Levi
open CompactTransfer Characters

theorem imaginarySupport : ImaginarySupportStatement.{l,x,i,b,c,z,j,a,t} := by
  intro L _ X C J B Δ μ E _ _ Φ
  have eq (a : L) (ξ : (C a).LocalType) (f : E) :=
    (C a).coord.imaginary_support (B a) ξ (Φ f a)
  refine ⟨eq, fun hμ hX => ?_⟩
  let R (δ : Δ) (x : X) := ∃ a j, μ a j = δ ∧ (C a).ambient ((B a).label j) = x
  refine ⟨⟨R, ?_, ?_, ?_, ?_⟩, fun _ _ => Iff.rfl⟩
  · intro δ
    have fin := Set.finite_iUnion fun a =>
      (hμ a δ).image (fun j => (C a).ambient ((B a).label j))
    apply fin.subset
    rintro x ⟨a, j, hj, hx⟩
    exact Set.mem_iUnion.mpr ⟨a, j, hj, hx⟩
  · intro x
    have fin := Set.finite_iUnion fun a =>
      (hX a x).biUnion fun ξ _ => ((B a).finite_label ξ).image (μ a)
    apply fin.subset
    rintro δ ⟨a, j, hj, hx⟩
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_biUnion hx ⟨j, rfl, hj⟩⟩
  · rintro f ⟨a, i, w⟩ h
    obtain ⟨j, hj, z, hz⟩ := (eq a ((C a).coord.label i) f).mp ⟨i, rfl, w, h⟩
    exact ⟨⟨a, j, z⟩, ⟨a, j, rfl, congrArg (C a).ambient hj⟩, hz⟩
  · rintro f ⟨a, j, z⟩ h
    obtain ⟨i, hi, w, hw⟩ := (eq a ((B a).label j) f).mpr ⟨j, rfl, z, h⟩
    exact ⟨⟨a, i, w⟩, ⟨a, j, rfl, congrArg (C a).ambient hi.symm⟩, hw⟩

end Levi
end Langlands.Endoscopy.Archimedean.PW
