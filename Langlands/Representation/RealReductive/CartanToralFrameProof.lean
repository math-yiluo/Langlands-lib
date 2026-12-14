import Langlands.Representation.RealReductive.CartanToralFrameStatement
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dual.Basis

open Module Langlands.LinearAlgebra.WeightedBasis
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
namespace Langlands.RealReductive

universe u v

private theorem adapted_dual {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ι κ : Type} (r : ι → Dual ℂ V) (m : κ → Dual ℂ V)
    (sep : ∀ z, (∀ i, r i z = 0) → (∀ k, m k z = 0) → z = 0) :
    ∃ (c : Basis (Fin (finrank ℂ V)) ℂ V) (s : Fin (finrank ℂ V) → ι ⊕ κ),
      (∀ i k, s i = .inl k → ∀ j, r k (c j) = if j = i then 1 else 0) ∧
      (∀ i k, s i = .inr k → (∀ l, r l (c i) = 0) ∧
        ∀ j, m k (c j) = if j = i then 1 else 0) := by
  classical
  let S := Set.range r ∪ Set.range m
  have hS : Submodule.span ℂ S = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    by_contra! h
    exact hz (sep z (fun i => h _ (.inl ⟨i,rfl⟩)) (fun k => h _ (.inr ⟨k,rfl⟩)))
  obtain ⟨a, ha, hsp, hli⟩ := exists_linearIndependent ℂ (Set.range r)
  obtain ⟨b, hb, hab, hs, hi⟩ := exists_linearIndepOn_id_extension
    (show LinearIndepOn ℂ id a from hli) (ha.trans (Set.subset_union_left (t := Set.range m)))
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : b → Dual ℂ V)) := by
    rw [Subtype.range_coe, ← hS]
    exact Submodule.span_le.mpr hs
  let d : Basis b ℂ (Dual ℂ V) := Basis.mk hi htop
  let : Fintype b := FiniteDimensional.fintypeBasisIndex d
  let c := d.dualBasis.map (Module.evalEquiv ℂ V).symm
  let e := (finBasis ℂ V).indexEquiv c
  let C := c.reindex e.symm
  have dual (i j) : (e i).val (C j) = if j = i then 1 else 0 := by
    rw [show (e i).val = d (e i) by simp [d]]
    simp [C, c, Finsupp.single_apply, eq_comm]
  have aux (i) : ∃ t : ι ⊕ κ, (∀ k, t = .inl k → r k = (e i).val) ∧
      (∀ k, t = .inr k → (e i).val ∉ a ∧ m k = (e i).val) := by
    by_cases h : (e i).val ∈ Set.range r
    · obtain ⟨k,hk⟩ := h
      exact ⟨.inl k, by simp [hk], by simp⟩
    · obtain ⟨k,hk⟩ := (hb (e i).property).resolve_left h
      exact ⟨.inr k, by simp, by simp [hk, show (e i).val ∉ a from mt (@ha _) h]⟩
  choose s h using aux
  refine ⟨C, s, fun i k hk j => by rw [(h i).1 k hk, dual], ?_⟩
  intro i k hk
  obtain ⟨hna, he⟩ := (h i).2 k hk
  refine ⟨?_, fun j => by rw [he, dual]⟩
  have hker : Submodule.span ℂ a ≤ LinearMap.ker (Dual.eval ℂ V (C i)) := by
    apply Submodule.span_le.mpr
    intro f hf
    obtain ⟨j,hj⟩ := e.surjective ⟨f,hab hf⟩
    have hne : i ≠ j := by
      rintro rfl
      exact hna (by rw [hj]; exact hf)
    change f (C i) = 0
    simpa only [hj, ite_eq_right hne] using dual j i
  rw [hsp] at hker
  exact fun l => hker (Submodule.subset_span (Set.mem_range_self l))

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Choose root and central rows adapted to the toral tangent space. -/
theorem cartanToralFrame
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : CartanToralFrameStatement R := by
  intro h hh B κ μ L H ι τ hμ
  constructor
  · let r : ι → Dual ℂ H := fun i => (B.b.coord i).comp
      (((LieAlgebra.ad ℂ L).toLinearMap.flip (B.b i)).comp H.subtype)
    have hr (i : ι) (x : H) : ⁅(x : L), B.b i⁆ = r i x • B.b i := by
      obtain ⟨U, V, hu⟩ := R.exists_cartan_parts_of_mem_zeroRootSpace hh x.property
      have he : ⁅(x : L), B.b i⁆ = (B.root i U + Complex.I * B.root i V) • B.b i := by
        rw [hu, show Complex.I ⊗ₜ[ℝ] (V : R.lieAlgebra) =
          Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (V : R.lieAlgebra)) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], add_lie,
          smul_lie (R := ℂ) Complex.I (1 ⊗ₜ[ℝ] (V : R.lieAlgebra) : L) (B.b i),
          (R.mem_cartanRootSpace h).mp (B.mem i) U,
          (R.mem_cartanRootSpace h).mp (B.mem i) V, smul_smul, add_smul]
      change _ = B.b.repr ⁅(x : L), B.b i⁆ i • B.b i
      simp [he]
    have hc (z : H) (hz : ∀ i, r i z = 0) : (z : L) ∈ LieAlgebra.center ℂ L := by
      rw [← LieAlgebra.self_module_ker_eq_center, ← LieAlgebra.ad_ker_eq_self_module_ker,
        LieHom.mem_ker]
      apply B.b.ext
      intro i
      rw [LieAlgebra.ad_apply, hr, hz, zero_smul, LinearMap.zero_apply]
    obtain ⟨c,s,hs,hs'⟩ := adapted_dual r (fun k => (μ k).comp H.subtype)
      (fun z hz h' => Subtype.ext (hμ _ (hc z hz) h'))
    refine ⟨c,s,?_,fun i k hk => ⟨hc _ (hs' i k hk).1,(hs' i k hk).2⟩⟩
    intro i k hk j
    rw [hr,hs i k hk j]
    split <;> simp
  · intro f T hT x hx i
    have hb : B.b i ∈ Fge B.b (f ∘ B.root) ((f ∘ B.root) i) := basis_mem_supp B.b le_rfl
    have ht := hT.mapsTo_fgt ((B.graded f).lie_mem_fgt_left hx hb)
    rw [zero_add] at ht
    exact ht i (lt_irrefl _)

end Langlands.RealReductive
