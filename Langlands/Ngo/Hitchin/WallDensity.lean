import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Smooth
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import WeilConjectures.Mathlib.AlgebraicGeometry.Noetherian
import WeilConjectures.Mathlib.Topology.LocallyClosed
import WeilConjectures.Mathlib.Topology.Sober

/-! # Generic smoothness from density along walls -/

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology

universe u w

namespace Langlands.Ngo.Hitchin

private theorem exists_generization_in_locallyClosed {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {S : Set Y} (hs : IsLocallyClosed S) {y : Y} (hy : y ∈ closure S) :
    ∃ z ∈ S, z ⤳ y := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  let V : Y.Opens := U
  have : IsAffine V.toScheme := hU
  have : IsNoetherian V.toScheme := {}
  let v : V.toScheme := ⟨y, hyU⟩
  have hv : v ∈ closure (V.ι ⁻¹' S) := V.ι.isOpenMap.preimage_closure_subset_closure_preimage hy
  obtain ⟨w, hw, hwv⟩ := Set.mem_iUnion₂.mp
    ((hs.preimage V.ι.continuous).closure_subset_iUnion_closure_singleton hv)
  exact ⟨V.ι w, hw, (specializes_iff_mem_closure.mpr hwv).map V.ι.continuous⟩

private theorem eq_or_eq_of_dim_le_one {Y : Scheme.{u}} (hd : topologicalKrullDim Y ≤ 1)
    {x y z : Y} (hxy : x ⤳ y) (hyz : y ⤳ z) : x = y ∨ y = z := by
  let _ : PartialOrder Y := specializationOrder Y
  rw [topologicalKrullDim_eq_krullDim_specializationOrder] at hd
  rcases Order.krullDim_le_one_iff.mp hd y with h | h
  · exact .inr (le_antisymm (h (show z ≤ y from hyz)) hyz)
  · exact .inl (le_antisymm (h (show y ≤ x from hxy)) hxy)

private theorem eq_or_eq_over_generic {Y Z B : Scheme.{u}} (h : Y ⟶ Z) [IsFinite h]
    (p : Z ⟶ B) [SmoothOfRelativeDimension 1 p]
    {x y z : Y} (hxy : x ⤳ y) (hyz : y ⤳ z) (hz : (h ≫ p) z ∈ genericPoints B) :
    x = y ∨ y = z := by
  let b := (h ≫ p) z
  have hf (u : Y) (hu : u ⤳ z) : h u ∈ p ⁻¹' {b} :=
    mem_genericPoints_iff_forall_specializes.mp hz _ (hu.map (h ≫ p).continuous)
  let v (u : Y) (hu : u ⤳ z) : p.fiber b := (p.fiberHomeo b).symm ⟨h u, hf u hu⟩
  have hv (u : Y) (hu : u ⤳ z) : p.fiberι b (v u hu) = h u :=
    p.fiberι_fiberHomeo_symm _ _
  have hsm : SmoothOfRelativeDimension 1 (p.fiberToSpecResidueField b) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.snd _ _))
  have hdim : topologicalKrullDim (p.fiber b) ≤ 1 := by
    exact_mod_cast @topologicalKrullDim_le_of_smoothOfRelativeDimension _ _ _
      (p.fiberToSpecResidueField b) 1 hsm
  have h₁ : v x (hxy.trans hyz) ⤳ v y hyz := by
    rw [← (p.fiberι b).isEmbedding.isInducing.specializes_iff, hv x (hxy.trans hyz), hv y hyz]
    exact hxy.map h.continuous
  have h₂ : v y hyz ⤳ v z specializes_rfl := by
    rw [← (p.fiberι b).isEmbedding.isInducing.specializes_iff, hv y hyz, hv z specializes_rfl]
    exact hyz.map h.continuous
  rcases eq_or_eq_of_dim_le_one hdim h₁ h₂ with he | he
  · exact .inl (h.eq_of_specializes_of_apply_eq hxy (by rw [← hv x (hxy.trans hyz), he, hv y hyz]))
  · exact .inr (h.eq_of_specializes_of_apply_eq hyz (by rw [← hv y hyz, he, hv z specializes_rfl]))

/-- For a finite cover of a family of smooth curves, smoothness off the walls and
on a dense subset of each wall implies smoothness above every generic parameter. -/
theorem smoothAtGeneric_of_wallDensity {Y Z B T : Scheme.{u}} [IsLocallyNoetherian B]
    (h : Y ⟶ Z) [IsFinite h] (p : Z ⟶ B) [SmoothOfRelativeDimension 1 p]
    [Smooth p] (a : Y ⟶ T) (ha : IsOpenMap a) {I : Type w} (W : I → Set T)
    (hc : ∀ i, IsClosed (W i)) (hd : ∀ i, Dense (W i)ᶜ)
    (hoff : ∀ y : Y, (∀ i, a y ∉ W i) → y ∈ (h ≫ p).smoothLocus)
    (hon : ∀ i (V : Y.Opens) (y : Y), y ∈ V → a y ∈ W i →
      ∃ z : Y, z ∈ V ∧ a z ∈ W i ∧ z ∈ (h ≫ p).smoothLocus)
    (y : Y) (hy : (h ≫ p) y ∈ genericPoints B) : y ∈ (h ≫ p).smoothLocus := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (h ≫ p)
  by_cases hh : ∀ i, a y ∉ W i
  · exact hoff y hh
  push Not at hh
  obtain ⟨i, hi⟩ := hh
  let S := a ⁻¹' W i
  have hs : IsClosed S := (hc i).preimage a.continuous
  let U := (h ≫ p).smoothLocus
  have hy' : y ∈ closure ((U : Set Y) ∩ S) := by
    refine mem_closure_iff.mpr fun V hV hyV => ?_
    obtain ⟨z, hzV, hzi, hz⟩ := hon i ⟨V, hV⟩ y hyV hi
    exact ⟨z, hzV, hz, hzi⟩
  obtain ⟨z, ⟨hz, hzi⟩, hzy⟩ := exists_generization_in_locallyClosed
    (U.isOpen.isLocallyClosed.inter hs.isLocallyClosed) hy'
  have hz' : z ∈ closure Sᶜ := (hd i).preimage ha z
  obtain ⟨x, hx, hxz⟩ := exists_generization_in_locallyClosed hs.isOpen_compl.isLocallyClosed hz'
  rcases eq_or_eq_over_generic h p hxz hzy hy with h₁ | h₂
  · exact (hx (h₁.symm ▸ hzi)).elim
  · exact h₂ ▸ hz

end Langlands.Ngo.Hitchin
