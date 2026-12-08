import Langlands.Global.FiniteAdelicLatticeIntersection
import Langlands.Global.SimilitudeCongruenceTransport
import Mathlib.RingTheory.Flat.Equalizer

/-! # Transport of finite adelic similitude Lie lattices -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Global

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]

local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B

private theorem baseChange_ker_eq {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (f : V →ₗ[ℚ] W) :
    (LinearMap.ker f).baseChange Af = LinearMap.ker (f.baseChange Af) :=
  (Module.Flat.ker_lTensor_eq Af Af f).symm

omit [Module.Finite ℚ B] in
private abbrev scalarLine : Submodule ℚ B := LinearMap.range (Algebra.linearMap ℚ B)

omit [Module.Finite ℚ B] in
private theorem scalarLine_baseChange :
    (scalarLine (B := B)).baseChange Af = LinearMap.range (Algebra.linearMap Af Bf) := by
  rw [Submodule.baseChange_eq_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    refine ⟨algebraMap ℚ Af q, ?_⟩
    change algebraMap Af Bf (algebraMap ℚ Af q) = (1 : Af) ⊗ₜ[ℚ] algebraMap ℚ B q
    rw [← IsScalarTower.algebraMap_apply ℚ Af Bf]
    exact ((Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf).commutes q).symm
  · rintro _ ⟨r, rfl⟩
    have h : ((1 : Af) ⊗ₜ[ℚ] (1 : B)) ∈ Submodule.span Af
        ((scalarLine (B := B)).map (TensorProduct.mk ℚ Af B 1) : Set Bf) :=
      Submodule.subset_span ⟨1, ⟨1, _root_.map_one (algebraMap ℚ B)⟩, rfl⟩
    change algebraMap Af Bf r ∈ _
    rw [Algebra.TensorProduct.algebraMap_apply]
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_self,
      RingHom.id_apply] using Submodule.smul_mem _ r h

omit [Module.Finite ℚ B] in
private abbrev lieEquation (σ : AlgebraInvolution ℚ B) :
    B →ₗ[ℚ] (B ⧸ scalarLine (B := B)) :=
  (scalarLine (B := B)).mkQ.comp (LinearMap.id + σ.linear)

omit [Module.Finite ℚ B] in
private theorem lieAlgebra_eq_ker (σ : AlgebraInvolution ℚ B) :
    σ.lieAlgebra = LinearMap.ker (lieEquation σ) := by
  apply Submodule.ext
  intro x
  change (∃ q : ℚ, x + σ x = algebraMap ℚ B q) ↔
    (scalarLine (B := B)).mkQ (x + σ x) = 0
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact ⟨fun ⟨q, h⟩ => ⟨q, h.symm⟩, fun ⟨q, h⟩ => ⟨q, h.symm⟩⟩

omit [Module.Finite ℚ B] in
private theorem mem_baseChange_lieAlgebra_iff (σ : AlgebraInvolution ℚ B) (x : Bf) :
    x ∈ σ.lieAlgebra.baseChange Af ↔ ∃ r : Af, x + σ.baseChange Af x = algebraMap Af Bf r := by
  rw [lieAlgebra_eq_ker, baseChange_ker_eq, LinearMap.mem_ker, lieEquation, LinearMap.baseChange_comp,
    LinearMap.comp_apply, LinearMap.baseChange_add, LinearMap.baseChange_id, LinearMap.add_apply,
    LinearMap.id_apply]
  change (scalarLine (B := B)).mkQ.baseChange Af (x + σ.baseChange Af x) = 0 ↔ _
  rw [← LinearMap.mem_ker, ← baseChange_ker_eq, Submodule.ker_mkQ, scalarLine_baseChange]
  exact ⟨fun ⟨r, h⟩ => ⟨r, h.symm⟩, fun ⟨r, h⟩ => ⟨r, h.symm⟩⟩

omit [Module.Finite ℚ B] in
private theorem scaledLattice_isLattice (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : 0 < N) : Submodule.IsLattice ℚ (scaledLattice Λ N) := by
  let L := Λ.toAddSubgroup.toIntSubmodule
  let f : B →ₗ[ℚ] B := LinearMap.lsmul ℚ B (N : ℚ)
  have h : (scaledLattice Λ N : Set B) = f '' (Λ : Set B) := by
    ext x
    change (∃ y : B, y ∈ L ∧ (N : ℤ) • y = x) ↔ ∃ y : B, y ∈ L ∧ (N : ℚ) • y = x
    simp only [Nat.cast_smul_eq_nsmul]
  refine ⟨((Submodule.fg_iff_addSubgroup_fg L).mpr hfg).map _, ?_⟩
  rw [h, ← Submodule.map_span, hspan, Submodule.map_top]
  apply LinearMap.range_eq_top.mpr
  intro x
  refine ⟨(N : ℚ)⁻¹ • x, ?_⟩
  change (N : ℚ) • ((N : ℚ)⁻¹ • x) = x
  rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_smul]

omit [Module.Finite ℚ B] in
theorem congruenceLieLattice_fg (σ : AlgebraInvolution ℚ B) (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : 0 < N) : (σ.congruenceLieLattice Λ N).FG := by
  let : Submodule.IsLattice ℚ (scaledLattice Λ N) := scaledLattice_isLattice Λ hfg hspan hN
  exact (inf_restrictScalars_fg_span (scaledLattice Λ N) σ.lieAlgebra).1

private theorem congruenceLieLattice_closure (σ : AlgebraInvolution ℚ B) (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : 0 < N) :
    finiteAdelicClosure (σ.congruenceLieLattice Λ N : Set B) =
      finiteAdelicClosure (scaledLattice Λ N : Set B) ∩ (σ.lieAlgebra.baseChange Af : Set Bf) := by
  let : Submodule.IsLattice ℚ (scaledLattice Λ N) := scaledLattice_isLattice Λ hfg hspan hN
  rw [congruenceLieLattice, finiteAdelicClosure_inf_restrictScalars]
  congr 1
  ext x
  change σ.lieAlgebra.mkQ.baseChange Af x = 0 ↔ x ∈ σ.lieAlgebra.baseChange Af
  rw [← LinearMap.mem_ker, ← baseChange_ker_eq, Submodule.ker_mkQ]

/-- An involution-intertwining finite adelic algebra equivalence carries the
completion of the congruence Lie lattice to that of the transported order. -/
theorem congruenceLieLattice_closure_image_transportedOrder (σ σ' : AlgebraInvolution ℚ B)
    (e : Bf ≃ₐ[Af] Bf)
    (he : ∀ x, e (σ'.baseChange Af x) = σ.baseChange Af (e x))
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : 0 < N) :
    e '' finiteAdelicClosure (σ'.congruenceLieLattice Λ N : Set B) =
      finiteAdelicClosure (σ.congruenceLieLattice (transportedOrder e Λ) N : Set B) := by
  obtain ⟨hfg', hspan', _⟩ := transportedOrder_lattice e Λ hfg hspan
  rw [congruenceLieLattice_closure σ' Λ hfg hspan hN, Set.image_inter e.injective,
    congruenceLieLattice_closure σ _ hfg' hspan' hN, scaledClosure_transportedOrder e Λ hfg hspan]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨r, hr⟩ := (mem_baseChange_lieAlgebra_iff σ' y).mp hy
    refine (mem_baseChange_lieAlgebra_iff σ _).mpr ⟨r, ?_⟩
    have h := congrArg e hr
    rwa [_root_.map_add, he, e.commutes] at h
  · intro hx
    refine ⟨e.symm x, (mem_baseChange_lieAlgebra_iff σ' _).mpr ?_, e.apply_symm_apply x⟩
    obtain ⟨r, hr⟩ := (mem_baseChange_lieAlgebra_iff σ _).mp hx
    refine ⟨r, e.injective ?_⟩
    rwa [_root_.map_add, he, e.apply_symm_apply, e.commutes]

end Langlands.Shimura.AlgebraInvolution
