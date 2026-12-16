import Langlands.Endoscopy.Real.SplitBinaryCentralizerStatement
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Component groups for stable sections of the split binary group -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Packet Multiplicative

universe u

namespace SplitBinary

variable {Γ : Type u} [Group Γ]

private theorem character (φ : OrthogonalSection 0 (1 : Γ →* ℤˣ)) (hs : φ.Stable) :
    ∃ χ : Γ →* ℂˣ, ∀ γ, (χ γ) ^ 2 = 1 ∧
      sourceMatrix (1 : ℂ) (φ.toFull γ) = binaryDiagonal (χ γ) := by
  obtain ⟨e, he⟩ := binary ℂ 1 1 (by simp)
  let L : Γ →* dual 0 := MonoidHom.mk' (fun γ => (φ.val γ).left) (by
    intro γ δ
    rw [map_mul, SemidirectProduct.mul_left]
    change _ * dualAction 0 1 _ = _
    rw [map_one]
    rfl)
  refine ⟨e.symm.toMonoidHom.comp L, fun γ => ?_⟩
  change (e.symm (L γ)) ^ 2 = 1 ∧ sourceMatrix (1 : ℂ) (φ.toFull γ) = binaryDiagonal (e.symm (L γ))
  constructor
  · rw [← map_pow, show (L γ) ^ 2 = 1 from (split_binary_stable φ).mp hs γ, map_one]
  · have h : φ.toFull γ = (L γ).val := by
      change (L γ).val * component 0 (1 : ℂˣ) 1 = _
      rw [map_one, mul_one]
    rw [h, ← (he (e.symm (L γ))).1, e.apply_symm_apply]

private theorem scalar_eq (t : ℂˣ) (ht : t ^ 2 = 1) :
    binaryDiagonal t = Matrix.scalar (Index 0) t.val := by
  have hinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right (by rw [← sq, ht])
  rw [binaryDiagonal, Matrix.scalar_apply, hinv]
  congr 1
  funext i
  cases i <;> rfl

variable (ρ : Γ →* full 0 (1 : ℂˣ))

private theorem full_eq_top (χ : Γ →* ℂˣ)
    (hχ : ∀ γ, (χ γ) ^ 2 = 1 ∧ sourceMatrix (1 : ℂ) (ρ γ) = binaryDiagonal (χ γ)) :
    fullParameterCentralizer ρ = ⊤ := by
  obtain ⟨_, _, _, hinj, hmul, _⟩ := sourceStatement ℂ 0 1 ℂ 1 (by simp)
  apply (Subgroup.eq_top_iff' _).mpr
  intro g
  rw [Subgroup.mem_centralizer_iff, Set.forall_mem_range]
  intro γ
  apply hinj
  rw [hmul, hmul, (hχ γ).2, scalar_eq _ (hχ γ).1]
  exact (Matrix.scalar_commute (χ γ).val (fun _ => Commute.all _ _) _).eq

private theorem infinite_dual : Infinite (dual 0) := by
  obtain ⟨e, _⟩ := binary ℂ 1 1 (by simp)
  apply Infinite.of_injective (fun n : ℕ =>
    e (Units.mk0 ((n : ℂ) + 1) (Nat.cast_add_one_ne_zero n)))
  intro a b h
  simpa using congrArg Units.val (e.injective h)

private theorem trivial_special_labels : Subsingleton (binaryFamily.SOEven binary_even) := by
  obtain ⟨E, _⟩ := (evenComparison binaryFamily binary_even).1
  constructor
  intro x y
  apply E.injective
  apply Subtype.ext
  apply ofAdd.injective
  apply binary_bijective.injective
  exact congrArg ofAdd ((E x).property.trans (E y).property.symm)

private theorem projection_surjective (ht : fullParameterCentralizer ρ = ⊤) :
    Function.Surjective (binaryProjection ρ) := by
  let a := MulEquiv.ofBijective _ (assemble_bijective 0 (1 : ℂˣ))
  have hc : Function.Surjective (parameterComponent ρ) := by
    intro s
    refine ⟨⟨a ⟨1, s⟩, (Subgroup.eq_top_iff' _).mp ht _⟩, ?_⟩
    change (a.symm (a ⟨1, s⟩)).right = s
    rw [a.symm_apply_apply]
  exact (MulEquiv.ofBijective _ binary_bijective).symm.surjective.comp
    (binarySigns.symm.surjective.comp hc)

private theorem projection_eq_one_iff (g : fullParameterCentralizer ρ) :
    binaryProjection ρ g = 1 ↔ g.val ∈ dual 0 := by
  let a := MulEquiv.ofBijective _ (assemble_bijective 0 (1 : ℂˣ))
  have hd : (det 0 (1 : ℂˣ) g.val).val = ((parameterComponent ρ g : ℤ) : ℂ) := by
    have h := det_assemble (a.symm g.val)
    rw [show assemble 0 (1 : ℂˣ) (a.symm g.val) = g.val from a.apply_symm_apply _] at h
    exact h
  change (MulEquiv.ofBijective _ binary_bijective).symm
    (binarySigns.symm (parameterComponent ρ g)) = 1 ↔ g.val ∈ special 0 (1 : ℂˣ)
  rw [MulEquiv.map_eq_one_iff, MulEquiv.map_eq_one_iff, mem_special_iff, matrix_det, hd]
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    apply Units.ext
    apply Int.cast_injective (α := ℂ)
    rw [h, Units.val_one, Int.cast_one]

private theorem component_iff (ht : fullParameterCentralizer ρ = ⊤)
    (g : fullParameterCentralizer ρ) :
    g.val ∈ dual 0 ↔ sourceMatrix (1 : ℂ) g.val ∈
      connectedComponentIn (Set.range (fun h : fullParameterCentralizer ρ =>
        sourceMatrix (1 : ℂ) h.val)) 1 := by
  let S := Set.range (fun h : dual 0 => sourceMatrix (1 : ℂ) h.val)
  let T := Set.range (fun h : fullParameterCentralizer ρ => sourceMatrix (1 : ℂ) h.val)
  have hST : S ⊆ T := by
    rintro _ ⟨h, rfl⟩
    exact ⟨⟨h.val, (Subgroup.eq_top_iff' _).mp ht _⟩, rfl⟩
  have h1 : 1 ∈ S := by
    obtain ⟨e, he⟩ := binary ℂ 1 1 (by simp)
    refine ⟨e 1, (he 1).1.trans ?_⟩
    rw [scalar_eq _ (by simp), Units.val_one, map_one]
  constructor
  · intro hg
    exact binary_connected.isPreconnected.subset_connectedComponentIn h1 hST ⟨⟨g.val, hg⟩, rfl⟩
  · intro hg
    obtain ⟨_, _, _, _, _, hdet, _⟩ := sourceStatement ℂ 0 1 ℂ 1 (by simp)
    have hd (x : full 0 (1 : ℂˣ)) : (sourceMatrix (1 : ℂ) x).det = (det 0 1 x).val := hdet x
    have hsign : Set.MapsTo Matrix.det T ({1, -1} : Set ℂ) := by
      rintro _ ⟨h, rfl⟩
      rw [hd]
      exact det_eq_one_or_neg_one h.val
    have hf : ({1, -1} : Set ℂ).Finite := (Set.finite_singleton _).insert _
    have hc := isPreconnected_connectedComponentIn.constant_of_mapsTo (f := Matrix.det)
      hf.isDiscrete continuous_id.matrix_det.continuousOn
      (hsign.mono_left (connectedComponentIn_subset T 1))
      hg (mem_connectedComponentIn (hST h1))
    rw [hd, Matrix.det_one] at hc
    exact (mem_special_iff g.val).mpr ((matrix_det g.val).trans hc)

end SplitBinary

open SplitBinary

/-- In the stable split binary case the special centralizer is the entire torus,
and the two determinant signs give precisely the components of the full centralizer. -/
theorem splitBinaryCentralizer : SplitBinaryCentralizerStatement.{u} := by
  intro Γ _ φ hs
  obtain ⟨χ, hχ⟩ := character φ hs
  have ht := full_eq_top φ.toFull χ hχ
  have hsp : specialParameterCentralizer φ.toFull = ⊤ := by
    rw [specialParameterCentralizer, ht, Subgroup.comap_top]
  refine ⟨⟨χ, hχ⟩, ht, hsp, ?_, trivial_special_labels, projection_surjective _ ht, fun g => ?_⟩
  · rw [hsp]
    let _ := infinite_dual
    exact Infinite.of_injective Subgroup.topEquiv.symm Subgroup.topEquiv.symm.injective
  · have hk := projection_eq_one_iff _ g
    exact ⟨hk, hk.trans (component_iff _ ht g)⟩

end Langlands.Endoscopy.Real
