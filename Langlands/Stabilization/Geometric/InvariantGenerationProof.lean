import Langlands.Stabilization.Geometric.InvariantGeneration

/-! # Projecting the ordinary expansion to one stable semisimple part -/

open Langlands.Global Filter
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

namespace OrbitalLevis.Level

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}
    {L : OrbitalLevis A} (W : L.WeylOrders) (Y : L.Level S)
    (p : A.ζ.Part A.V)

private theorem row_mem (B : A.Enlargement S) (h : B.EllipticInputs)
    (r : A.Z.unramifiedClasses A.V S → ℂ) (μ : A.D.Γ)
    (hne : B.row r μ ≠ 0) : μ ∈ A.D.Γell := by
  by_contra hn
  apply hne
  apply finsum_mem_eq_zero_of_forall_eq_zero
  intro k _
  have hzero : B.C.aEll (B.I.product μ k) = 0 := by
    by_contra hne'
    exact hn (h.2 μ k (h.1.1 _ hne').1)
  rw [hzero, zero_mul]

private theorem full_mem (h : Y.full.EllipticInputs) (γ : A.D.Γ)
    (hn : Y.fullRow γ ≠ 0) : γ ∈ A.D.Γell :=
  row_mem Y.full h (Y.full.P.unramifiedOrbital Y.unit) γ hn

private theorem off_domain (h : Y.full.EllipticInputs ∧ ∀ i, (Y.sub i).EllipticInputs)
    (γ : A.D.Γ) (hn : γ ∉ L.Γ) : Y.fullRow γ + Y.properRow W γ = 0 := by
  have hf : Y.fullRow γ = 0 := by
    by_contra ne
    exact hn (Or.inl (full_mem Y h.1 γ ne))
  rw [hf, zero_add]
  apply finsum_eq_zero_of_forall_eq_zero
  intro i
  refine mul_eq_zero.mpr (Or.inr ?_)
  apply finsum_eq_zero_of_forall_eq_zero
  intro μ
  by_contra hne
  exact hn (Or.inr ⟨i, μ, row_mem (Y.sub i) (h.2 i) (Y.r i) μ (right_ne_zero_of_mul hne),
    left_ne_zero_of_mul hne⟩)

private theorem finite_induced (i : L.Index) (hr : (L.levi i).RestrictionLaws)
    (hf : {j | (⟨p, j⟩ : A.D.Γ) ∈ L.Γ}.Finite) (he : (Y.sub i).EllipticInputs) :
    (Function.support (Y.induced i p)).Finite := by
  refine (hf.biUnion (t := fun j => Function.support ((L.levi i).resΓ ⟨p, j⟩))
    (fun j _ => hr.1 ⟨p, j⟩)).subset ?_
  intro μ hμ
  change (Y.sub i).row (Y.r i) μ • (L.levi i).indΓ μ p ≠ 0 at hμ
  have hn : (Y.sub i).row (Y.r i) μ ≠ 0 := fun h => hμ (by rw [h, zero_smul])
  have hv : ∃ j, (L.levi i).resΓ ⟨p, j⟩ μ ≠ 0 := by
    by_contra! h
    have hz : (L.levi i).indΓ μ p = 0 := by
      apply (A.D.A p).repr.injective
      rw [map_zero]
      exact Finsupp.ext fun j => h j
    exact hμ (by rw [hz, smul_zero])
  obtain ⟨j, hj⟩ := hv
  exact Set.mem_biUnion (Or.inr ⟨i, μ, row_mem (Y.sub i) he (Y.r i) μ hn, hj⟩ :
    (⟨p, j⟩ : A.D.Γ) ∈ L.Γ) hj

private theorem sum_in {J U : Type*} [AddCommGroup U] [Module ℂ U]
    {P : Submodule ℂ U} (f : J → U) (hf : (Function.support f).Finite)
    (h : ∀ j, f j ∈ P) : (∑ᶠ j, f j) ∈ P := by
  rw [finsum_eq_sum_of_support_subset _ hf.coe_toFinset.ge]
  exact P.sum_mem fun j _ => h j

private theorem coord_sum {J U : Type*} [AddCommGroup U] [Module ℂ U]
    (c : U →ₗ[ℂ] ℂ) (f : J → U) (hf : (Function.support f).Finite) :
    c (∑ᶠ j, f j) = ∑ᶠ j, c (f j) :=
  c.toAddMonoidHom.map_finsum hf

private theorem smul_support {J U : Type*} [AddCommGroup U] [Module ℂ U]
    (a : J → ℂ) (x : J → U) (h : (Function.support a).Finite) :
    (Function.support fun j => a j • x j).Finite := by
  refine h.subset ?_
  intro j hj he
  exact hj (by simp only [he, zero_smul])

private theorem block_mem (he : Y.full.EllipticInputs ∧ ∀ i, (Y.sub i).EllipticInputs)
    (hf : (Function.support fun j => Y.fullRow ⟨p, j⟩).Finite)
    (hi : ∀ i, (Function.support (Y.induced i p)).Finite) :
    Y.block W p ∈ Submodule.span ℂ (L.ordinaryGenerators p) := by
  let P := Submodule.span ℂ (L.ordinaryGenerators p)
  have := L.finite
  apply P.add_mem
  · apply sum_in _ (smul_support _ (A.D.A p) hf)
    intro j
    by_cases h : Y.fullRow ⟨p, j⟩ = 0
    · rw [h, zero_smul]
      exact P.zero_mem
    exact P.smul_mem _ (Submodule.subset_span (s := L.ordinaryGenerators p)
      (Or.inl ⟨j, full_mem Y he.1 _ h, rfl⟩))
  · apply sum_in _ (Set.toFinite _)
    intro i
    apply P.smul_mem
    apply sum_in _ (hi i)
    intro μ
    unfold induced
    by_cases h : (Y.sub i).row (Y.r i) μ = 0
    · rw [h, zero_smul]
      exact P.zero_mem
    exact P.smul_mem _ (Submodule.subset_span (s := L.ordinaryGenerators p)
      (Or.inr ⟨i, μ, row_mem (Y.sub i) (he.2 i) (Y.r i) μ h, rfl⟩))

private theorem block_coord (hf : (Function.support fun j => Y.fullRow ⟨p, j⟩).Finite)
    (hi : ∀ i, (Function.support (Y.induced i p)).Finite) (j : A.D.gamma p) :
    (A.D.A p).repr (Y.block W p) j = Y.fullRow ⟨p, j⟩ + Y.properRow W ⟨p, j⟩ := by
  have := L.finite
  let c := (A.D.A p).coord j
  change c (Y.block W p) = _
  rw [block, map_add, coord_sum _ _ (smul_support _ (A.D.A p) hf),
    coord_sum _ _ (Set.toFinite _)]
  congr 1
  · rw [finsum_eq_single _ j]
    · simp [c, Module.Basis.coord_apply]
    intro j' hj'
    simp [c, Module.Basis.coord_apply, hj']
  · apply finsum_congr
    intro i
    rw [map_smul, smul_eq_mul, coord_sum _ _ (hi i)]
    congr 1
    apply finsum_congr
    intro μ
    rw [induced, map_smul, smul_eq_mul, mul_comm]
    rfl

private theorem fixed (hr : ∀ i, (L.levi i).RestrictionLaws)
    (hfin : {j | (⟨p, j⟩ : A.D.Γ) ∈ L.Γ}.Finite)
    (he : Y.full.EllipticInputs ∧ ∀ i, (Y.sub i).EllipticInputs) :
    (Function.support fun j => Y.fullRow ⟨p, j⟩).Finite ∧
    (∀ i, (Function.support (Y.induced i p)).Finite) ∧
    Y.block W p ∈ Submodule.span ℂ (L.ordinaryGenerators p) ∧
    ∀ j, (A.D.A p).repr (Y.block W p) j = Y.fullRow ⟨p, j⟩ + Y.properRow W ⟨p, j⟩ := by
  have hf : (Function.support fun j => Y.fullRow ⟨p, j⟩).Finite :=
    hfin.subset fun _ hn => Or.inl (full_mem Y he.1 _ hn)
  have hi := fun i => finite_induced Y p i (hr i) hfin (he.2 i)
  exact ⟨hf, hi, block_mem W Y p he hf hi, block_coord W Y p hf hi⟩

end OrbitalLevis.Level

open OrbitalLevis.Level

/-- The fixed-level coordinate formula and the assertion for all sufficiently
large enlargements follow from ordinary support and adjoint restriction. -/
theorem invariantGeneration : InvariantGenerationStatement.{u,v,w,r} := by
  intro F _ _ _ A L W hr
  refine ⟨fun Y p => fixed W Y p hr, ?_⟩
  intro X hfin he hform
  have hsupp : ∀ γ, A.C.a γ ≠ 0 → γ ∈ L.Γ := by
    intro γ hγ
    obtain ⟨S, hS, heS, hfS⟩ :=
      ((eventually_finset_atTop_subset A.V).and (he.and (hform γ))).exists
    by_contra hn
    exact hγ ((hfS hS).2.2.trans (off_domain W (X S hS) (heS hS) γ hn))
  have hb : ∀ p, ∀ᶠ S in atTop, ∀ h : A.V ⊆ S,
      A.C.invariantBlocks .orbital p = (X S h).block W p := by
    intro p
    have hall : ∀ᶠ S in atTop, ∀ j ∈ {j | (⟨p, j⟩ : A.D.Γ) ∈ L.Γ},
        ∀ h : A.V ⊆ S, (X S h).FormulaAt W ⟨p, j⟩ :=
      (eventually_all_finite (hfin p)).mpr fun j _ => hform ⟨p, j⟩
    refine (he.and hall).mono ?_
    intro S hS h
    apply (A.D.A p).repr.injective
    rw [CoefficientFamilies.invariantBlocks, LinearEquiv.apply_symm_apply]
    apply Finsupp.ext
    intro j
    rw [(fixed W (X S h) p hr (hfin p) (hS.1 h)).2.2.2 j]
    by_cases hj : (⟨p, j⟩ : A.D.Γ) ∈ L.Γ
    · exact (hS.2 j hj h).2.2
    rw [off_domain W (X S h) (hS.1 h) _ hj]
    by_contra hn
    exact hj (hsupp ⟨p, j⟩ hn)
  refine ⟨hsupp, ?_, hb⟩
  intro p
  obtain ⟨S, hS, heS, hbS⟩ :=
    ((eventually_finset_atTop_subset A.V).and (he.and (hb p))).exists
  rw [hbS hS]
  exact (fixed W (X S hS) p hr (hfin p) (heS hS)).2.2.1

end Langlands.Stabilization.Geometric
