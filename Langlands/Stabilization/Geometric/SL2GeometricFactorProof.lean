import Langlands.Stabilization.Geometric.SL2GeometricFactor
import Langlands.GroupScheme.Reductive.TitsIndexSplitRankProof
import Langlands.GroupScheme.SpecialLinearSimplyConnected
import Langlands.GroupScheme.SimplyConnected.SemisimpleFieldExtensionProof

/-! # Computation of the splitting places and Weyl factor for split SL₂ -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open SpecialLinear.BinaryUpper

universe u

namespace Langlands.Stabilization.Geometric

section Height

variable {B S : Scheme.{u}} {M G : GroupScheme B}

private theorem relative_of_subsingleton (i : M ⟶ G)
    (hG : Subsingleton (rationalCharacters G)) (x : HeightSpace M) :
    x ∈ relativeHeight i := by
  rw [relativeHeight, LinearMap.mem_ker]
  ext χ
  rw [hG.elim χ 0, map_zero, map_zero]

/-- Bijective base change on the Levi characters and trivial characters of
the new ambient group suffice for bijectivity on relative heights. -/
theorem projectRelative_bijective_of_character_baseChange
    (b : S ⟶ B) (i : M ⟶ G)
    (hM : Function.Bijective (rationalCharacters.baseChange (G := M) b))
    (hG : Subsingleton (rationalCharacters ((GroupScheme.baseChange b).obj G))) :
    Function.Bijective (projectRelative b i) := by
  constructor
  · intro x y h
    apply Subtype.ext
    ext χ
    obtain ⟨ψ, rfl⟩ := hM.2 χ
    exact congrArg (fun z : relativeHeight i => z.val ψ) h
  · intro x
    let e := AddEquiv.ofBijective (rationalCharacters.baseChange (G := M) b) hM
    refine ⟨⟨x.val.comp e.symm.toAddMonoidHom,
      relative_of_subsingleton _ hG _⟩, ?_⟩
    apply Subtype.ext
    ext χ
    change x.val (e.symm (e χ)) = x.val χ
    rw [e.symm_apply_apply]

end Height

theorem sl2_projectRelative_bijective (F K : Type u) [Field F] [Field K] [Algebra F K] :
    Function.Bijective (projectRelative (algebraBaseMap F K)
      (diagonalInclusion (CommRingCat.of F))) := by
  apply projectRelative_bijective_of_character_baseChange
  · have ht := Diagonalizable.isSplitTorus (CommRingCat.of F)
      (AddEquiv.refl DiagonalLattice.{u})
    exact IsSplitTorus.characterLattice_baseChange_bijective (algebraBaseMap F K) _ ht
  · have hg := (SpecialLinear.isSimplyConnected (Fin 2) F).isSemisimple
    exact (isSemisimpleFieldExtension F K _ hg).subsingleton_rationalCharacters

theorem sl2_geometricPlaces (F : Type u) [Field F] [NumberField F] (V : Finset (Place F)) :
    geometricPlaces V (diagonalInclusion (CommRingCat.of F)) =
      V.filter (fun v => v.isRight) := by
  ext v
  rw [mem_geometricPlaces, Finset.mem_filter, and_iff_left (sl2_projectRelative_bijective F
    (AtPlace F v))]

section Normalizer

variable {A : Type u} [CommRing A]

theorem mem_sl2Diagonal_iff (g : Matrix.SpecialLinearGroup (Fin 2) A) :
    g ∈ sl2Diagonal A ↔ g 0 1 = 0 ∧ g 1 0 = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h, k⟩
    let a : subgroup A := ⟨g, k⟩
    exact ⟨diagonalUnit a, diagonalMatrix_diagonalUnit a h⟩

theorem weylMatrix_mem_sl2Normalizer :
    weylMatrix (A := A) ∈ Subgroup.normalizer (sl2Diagonal A) := by
  rw [Subgroup.mem_normalizer_iff]
  intro g
  rw [mem_sl2Diagonal_iff, mem_sl2Diagonal_iff, weylMatrix_conj]
  simp [and_comm]

private theorem mul_weyl_mem (g : Matrix.SpecialLinearGroup (Fin 2) A)
    (h : g 0 0 = 0) (k : g 1 1 = 0) : g * weylMatrix ∈ sl2Diagonal A := by
  rw [mem_sl2Diagonal_iff, Matrix.SpecialLinearGroup.coe_mul]
  simp [Matrix.mul_apply, Fin.sum_univ_two, weylMatrix, h, k]

variable {F : Type u} [Field F] [CharZero F]

private theorem sl2_normalizer_entries (g : Matrix.SpecialLinearGroup (Fin 2) F)
    (hg : g ∈ Subgroup.normalizer (sl2Diagonal F)) :
    (g 0 0 = 0 ∧ g 1 1 = 0) ∨ (g 0 1 = 0 ∧ g 1 0 = 0) := by
  let t : Fˣ := Units.mk0 2 (by norm_num)
  have hd : diagonalMatrix t ∈ sl2Diagonal F := ⟨t, rfl⟩
  obtain ⟨h, k⟩ := (mem_sl2Diagonal_iff _).mp
    ((Subgroup.mem_normalizer_iff.mp hg _).mp hd)
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at h k
  simp [Matrix.mul_apply, Fin.sum_univ_two, diagonalMatrix, t] at h k
  have hab : g 0 0 * g 0 1 = 0 := by linear_combination 2 / 3 * h
  have hcd : g 1 0 * g 1 1 = 0 := by linear_combination -2 / 3 * k
  have hdet := g.property
  rw [Matrix.det_fin_two] at hdet
  rcases mul_eq_zero.mp hab with ha | hb <;> rcases mul_eq_zero.mp hcd with hc | hd'
  · simp [ha, hc] at hdet
  · exact .inl ⟨ha, hd'⟩
  · exact .inr ⟨hb, hc⟩
  · simp [hb, hd'] at hdet

theorem sl2_normalizer_map (g : Matrix.SpecialLinearGroup (Fin 2) F)
    (hg : g ∈ Subgroup.normalizer (sl2Diagonal F)) (f : F →+* A) :
    Matrix.SpecialLinearGroup.map f g ∈ Subgroup.normalizer (sl2Diagonal A) := by
  have h0 : ∀ i j, g i j = 0 → (Matrix.SpecialLinearGroup.map f g) i j = 0 := by
    intro i j h
    change f (g i j) = 0
    rw [h, map_zero]
  rcases sl2_normalizer_entries g hg with ⟨ha, hd⟩ | ⟨hb, hc⟩
  · have hm := (sl2Diagonal A).le_normalizer (mul_weyl_mem _ (h0 _ _ ha) (h0 _ _ hd))
    let N : Subgroup (Matrix.SpecialLinearGroup (Fin 2) A) :=
      Subgroup.normalizer (sl2Diagonal A)
    simpa using N.mul_mem hm (N.inv_mem (weylMatrix_mem_sl2Normalizer (A := A)))
  · exact (sl2Diagonal A).le_normalizer
      ((mem_sl2Diagonal_iff _).mpr ⟨h0 _ _ hb, h0 _ _ hc⟩)

theorem sl2WeylOrder_eq_two : sl2WeylOrder F = 2 := by
  rw [sl2WeylOrder, Subgroup.relIndex_eq_two_iff_exists_notMem_and]
  refine ⟨weylMatrix, weylMatrix_mem_sl2Normalizer, ?_, ?_⟩
  · rw [mem_sl2Diagonal_iff]
    simp [weylMatrix]
  · intro g hg
    rcases sl2_normalizer_entries g hg with ⟨ha, hd⟩ | h
    · exact .inl (mul_weyl_mem g ha hd)
    · exact .inr ((mem_sl2Diagonal_iff g).mpr h)

end Normalizer

theorem sl2GeometricFactor : SL2GeometricFactor.{u} := by
  intro F _ _ V
  refine ⟨sl2_geometricPlaces F V, fun g hg A _ _ =>
    sl2_normalizer_map g hg (algebraMap F A), sl2WeylOrder_eq_two, ?_⟩
  rw [sl2WeylOrder_eq_two]
  norm_num

end Langlands.Stabilization.Geometric
