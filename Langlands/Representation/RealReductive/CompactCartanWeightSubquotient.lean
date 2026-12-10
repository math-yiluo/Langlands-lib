import Langlands.Representation.RealReductive.CompactCartanExteriorWeights
import Mathlib.Algebra.BigOperators.Ring.List

/-! # Compact Cartan weights in subquotients -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

universe u v w s

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type w} [AddCommGroup V] [Module ℂ V] {W : Type s} [AddCommGroup W] [Module ℂ W]

section

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

private def separatingVector (η ν : H →ₗ[ℝ] ℂ) : H := by
  classical
  exact if h : ∃ X, η X ≠ ν X then h.choose else 0

private theorem separatingVector_spec {η ν : H →ₗ[ℝ] ℂ} (h : η ≠ ν) :
    η (separatingVector η ν) ≠ ν (separatingVector η ν) := by
  classical
  have hex : ∃ X, η X ≠ ν X := by
    by_contra hn
    push Not at hn
    exact h (LinearMap.ext hn)
  rw [separatingVector, dite_eq_left hex]
  exact hex.choose_spec

/-- The product of normalized linear factors which fixes the weight `η`
and kills the weights in `l`, provided `l` omits `η`. -/
def weightFilter (a : H → Module.End ℂ V) (η : H →ₗ[ℝ] ℂ)
    (l : List (H →ₗ[ℝ] ℂ)) : Module.End ℂ V :=
  (l.map fun ν =>
    let X := separatingVector η ν
    (η X - ν X)⁻¹ • (a X - ν X • 1)).prod

private theorem weightFilter_apply (a : H → Module.End ℂ V)
    (η μ : H →ₗ[ℝ] ℂ) (l : List (H →ₗ[ℝ] ℂ)) (x : V)
    (hx : ∀ X, a X x = μ X • x) :
    weightFilter a η l x =
      (l.map fun ν =>
        let X := separatingVector η ν
        (η X - ν X)⁻¹ * (μ X - ν X)).prod • x := by
  induction l with
  | nil => simp [weightFilter]
  | cons ν l ih =>
    let X := separatingVector η ν
    change ((η X - ν X)⁻¹ • (a X - ν X • 1)) (weightFilter a η l x) = _
    rw [ih, map_smul]
    simp only [List.map_cons, List.prod_cons, LinearMap.smul_apply, LinearMap.sub_apply,
      Module.End.one_apply, hx, ← sub_smul, smul_smul]
    congr 1
    ring

private theorem weightFilter_fixes (a : H → Module.End ℂ V)
    (η : H →ₗ[ℝ] ℂ) (l : List (H →ₗ[ℝ] ℂ)) (hη : η ∉ l) (x : V)
    (hx : ∀ X, a X x = η X • x) :
    weightFilter a η l x = x := by
  rw [weightFilter_apply a η η l x hx, List.prod_eq_one, one_smul]
  intro c hc
  obtain ⟨ν, hν, rfl⟩ := List.mem_map.mp hc
  have hne : η ≠ ν := fun h => hη (h ▸ hν)
  exact inv_mul_cancel₀ (sub_ne_zero.mpr (separatingVector_spec hne))

private theorem weightFilter_kills (a : H → Module.End ℂ V)
    (η μ : H →ₗ[ℝ] ℂ) (l : List (H →ₗ[ℝ] ℂ)) (hμ : μ ∈ l) (x : V)
    (hx : ∀ X, a X x = μ X • x) :
    weightFilter a η l x = 0 := by
  rw [weightFilter_apply a η μ l x hx, List.prod_eq_zero, zero_smul]
  exact List.mem_map.mpr ⟨μ, hμ, by simp⟩

private theorem weightFilter_intertwines (a : H → Module.End ℂ V)
    (b : H → Module.End ℂ W) (p : V →ₗ[ℂ] W)
    (hp : ∀ X x, p (a X x) = b X (p x))
    (η : H →ₗ[ℝ] ℂ) (l : List (H →ₗ[ℝ] ℂ)) (x : V) :
    p (weightFilter a η l x) = weightFilter b η l (p x) := by
  induction l with
  | nil => simp [weightFilter]
  | cons ν l ih =>
    simp only [weightFilter, List.map_cons, List.prod_cons, Module.End.mul_apply] at ih ⊢
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply, map_smul,
      map_sub, hp, ih]

end

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

/-- In a subquotient of a module with a finite compact Cartan weight basis,
the inherited weight spaces span the carrier. Each weight space is the image
of the intersection of the submodule with the span of basis vectors of that
weight. -/
theorem compactCartanWeightSpaces_of_subquotient
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ V) (wt : ι → 𝔱 →ₗ[ℝ] ℂ)
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hb : ∀ i, b i ∈ R.compactCartanWeightSpace d (wt i))
    {S : Submodule ℂ V}
    (hS : ∀ (X : 𝔱) (x : V), x ∈ S →
      d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) x ∈ S)
    {e : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W}
    (p : S →ₗ[ℂ] W) (hp : Function.Surjective p)
    (he : ∀ (X : 𝔱) (x : S),
      p ⟨d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) x, hS X x x.2⟩ =
        e ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) (p x)) :
    (⨆ i, R.compactCartanWeightSpace e (wt i)) = ⊤ ∧
      ∀ η, R.compactCartanWeightSpace e η =
        ((Submodule.span ℂ (b '' {i | wt i = η})).comap S.subtype).map p := by
  classical
  let a (X : 𝔱) := d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))
  let aS (X : 𝔱) := (a X).restrict (hS X)
  let aW (X : 𝔱) := e ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))
  let weights := Finset.univ.image wt
  let P (η) := weightFilter a η (weights.erase η).toList
  let PS (η) := weightFilter aS η (weights.erase η).toList
  have hsub (η) (x : S) : (PS η x : V) = P η x :=
    weightFilter_intertwines aS a S.subtype (fun _ _ => rfl) η _ x
  have hmem (i : ι) : wt i ∈ weights := Finset.mem_image_of_mem wt (Finset.mem_univ i)
  have hP (η) (i : ι) : P η (b i) = if wt i = η then b i else 0 := by
    split_ifs with h
    · subst η
      exact weightFilter_fixes a (wt i) _ (by simp) _ ((R.mem_compactCartanWeightSpace).mp (hb i))
    · exact weightFilter_kills a η (wt i) _
        (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨h, hmem i⟩)) _
        ((R.mem_compactCartanWeightSpace).mp (hb i))
  have hPmem (η) (x : V) : P η x ∈ Submodule.span ℂ (b '' {i | wt i = η}) := by
    have hle : (⊤ : Submodule ℂ V) ≤
        (Submodule.span ℂ (b '' {i | wt i = η})).comap (P η) := by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change P η (b i) ∈ Submodule.span ℂ (b '' {i | wt i = η})
      rw [hP]
      split_ifs with h
      · exact Submodule.subset_span ⟨i, h, rfl⟩
      · exact Submodule.zero_mem _
    exact hle (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ V))
  have hPSmem (η) (x : S) :
      PS η x ∈ (Submodule.span ℂ (b '' {i | wt i = η})).comap S.subtype := by
    change (PS η x : V) ∈ Submodule.span ℂ (b '' {i | wt i = η})
    rw [hsub]
    exact hPmem η x
  have hweight (η) : Submodule.span ℂ (b '' {i | wt i = η}) ≤
      R.compactCartanWeightSpace d η := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact (show wt i = η from hi) ▸ hb i
  have himage (η) : ((Submodule.span ℂ (b '' {i | wt i = η})).comap S.subtype).map p ≤
      R.compactCartanWeightSpace e η := by
    rintro _ ⟨x, hx, rfl⟩
    have hw := (R.mem_compactCartanWeightSpace).mp (hweight η hx)
    apply (R.mem_compactCartanWeightSpace).mpr
    intro X
    change aW X (p x) = _
    rw [← (show p (aS X x) = aW X (p x) from he X x),
      show aS X x = η X • x from Subtype.ext (hw X), map_smul]
  constructor
  · have hsum : (∑ η ∈ weights, P η) = 1 := by
      apply b.ext
      intro i
      simp only [LinearMap.sum_apply, Module.End.one_apply, hP]
      rw [Finset.sum_eq_single_of_mem (wt i) (hmem i) (fun η _ h => ite_eq_right (Ne.symm h))]
      simp
    apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := hp y
    have hsumS : (∑ η ∈ weights, PS η x) = x := by
      apply Subtype.ext
      change S.subtype (∑ η ∈ weights, PS η x) = (x : V)
      rw [map_sum]
      change (∑ η ∈ weights, (PS η x : V)) = (x : V)
      simp_rw [hsub]
      rw [← LinearMap.sum_apply, hsum, Module.End.one_apply]
    rw [← hsumS, map_sum]
    apply Submodule.sum_mem
    intro η hη
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hη
    apply le_iSup (fun j => R.compactCartanWeightSpace e (wt j)) i
    apply himage (wt i)
    exact ⟨PS (wt i) x, hPSmem (wt i) x, rfl⟩
  · intro η
    refine le_antisymm ?_ (himage η)
    intro y hy
    obtain ⟨x, rfl⟩ := hp y
    refine ⟨PS η x, hPSmem η x, ?_⟩
    change p (weightFilter aS η (weights.erase η).toList x) = p x
    rw [weightFilter_intertwines aS aW p he]
    exact weightFilter_fixes aW η _ (by simp) _ ((R.mem_compactCartanWeightSpace).mp hy)

end Langlands.RealReductive.RealReductiveGroup
