import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Compact-finite functionals on Harish-Chandra vectors

In an admissible Hilbert representation with unitary compact action, a functional
on the Harish-Chandra space factoring through a finite-dimensional compact
quotient is represented by a Harish-Chandra vector.
-/

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Linear functionals vanishing on a compact-stable subspace of finite
codimension in the Harish-Chandra space are given by Hilbert inner products. -/
def CompactFiniteFunctionalsStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (π : HilbertRepresentation.{v, w} G),
    let X : Submodule ℂ π.Space := harishChandraSpace R π.toFrechet
    IsAdmissibleLC π.action R.maximalCompact →
    (∀ (k : R.maximalCompact) (x y : π.Space),
      ⟪π.action (k : G) x, π.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ) →
    ∀ (U : Submodule ℂ X),
      (∀ (k : R.maximalCompact) (x : X), x ∈ U →
        harishChandraKAction R π.toFrechet k x ∈ U) →
      FiniteDimensional ℂ (X ⧸ U) →
      ∀ (ℓ : X →ₗ[ℂ] ℂ), U ≤ LinearMap.ker ℓ →
        ∃ y : X, ∀ x : X, @inner ℂ π.Space _ y.val x.val = ℓ x

theorem compactFiniteFunctionals : CompactFiniteFunctionalsStatement.{u, v, w} R := by
  intro π
  dsimp only
  let X : Submodule ℂ π.Space := harishChandraSpace R π.toFrechet
  intro hadm hUnitary U hU hFinite ℓ hℓ
  let L := (U.map X.subtype).topologicalClosure
  have hClosed : IsClosed (L : Set π.Space) := Submodule.isClosed_topologicalClosure _
  let Lperp : Submodule ℂ π.Space := Lᗮ
  let : CompleteSpace ↥Lperp := L.isClosed_orthogonal.completeSpace_coe
  let p := Lperp.orthogonalProjectionOnto
  let f : X →ₗ[ℂ] Lperp := p.toLinearMap.comp X.subtype
  have hKer : LinearMap.ker f = U := by
    have hpKer : p.ker = L :=
      (Submodule.ker_orthogonalProjectionOnto (K := Lperp)).trans
        ((Submodule.orthogonal_orthogonal_eq_closure L).trans
          hClosed.submodule_topologicalClosure_eq)
    change p.ker.comap X.subtype = U
    rw [hpKer]
    exact topologicalClosure_map_comap_eq hadm
      (isHarishChandraModuleOf_harishChandra R π.toFrechet) U hU
  let : FiniteDimensional ℂ (X ⧸ LinearMap.ker f) := hKer.symm ▸ hFinite
  let : FiniteDimensional ℂ (LinearMap.range f) :=
    FiniteDimensional.of_surjective _ (f.quotKerEquivRange.surjective)
  have hp : Function.Surjective p := fun y =>
    ⟨y.val, Lperp.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  have hDenseX : DenseRange (X.subtype : X → π.Space) := by
    change Dense (Set.range (Subtype.val : ↥(X : Set π.Space) → π.Space))
    rw [Subtype.range_val]
    exact dense_harishChandraSpace R π.toFrechet
  have hDense : DenseRange f := hp.denseRange.comp hDenseX p.continuous
  have hRange : LinearMap.range f = ⊤ := by
    rw [← (Submodule.closed_of_finiteDimensional (LinearMap.range f)).submodule_topologicalClosure_eq]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mp hDense
  have hf : Function.Surjective f := LinearMap.range_eq_top.mp hRange
  let e := f.quotKerEquivOfSurjective hf
  let : FiniteDimensional ℂ Lperp := FiniteDimensional.of_surjective _ e.surjective
  let ℓ' := ((LinearMap.ker f).liftQ ℓ (hKer.trans_le hℓ)).comp e.symm.toLinearMap
  obtain ⟨y, hy⟩ := (InnerProductSpace.toDual ℂ Lperp).surjective ℓ'.toContinuousLinearMap
  have hK (k : R.maximalCompact) (z : π.Space) (hz : z ∈ L) :
      π.action (k : G) z ∈ L := by
    have hle : U.map X.subtype ≤ L.comap (π.action (k : G)).toLinearMap := by
      rintro _ ⟨x, hx, rfl⟩
      change π.action (k : G) x.val ∈ L
      have heq : (harishChandraKAction R π.toFrechet k x).val =
          π.action (k : G) x.val :=
        (isHarishChandraModuleOf_harishChandra R π.toFrechet).1 k x
      rw [← heq]
      exact Submodule.le_topologicalClosure _ ⟨_, hU k x hx, rfl⟩
    exact (U.map X.subtype).topologicalClosure_minimal hle
      (hClosed.preimage (π.action (k : G)).continuous) hz
  have hOrthK (k : R.maximalCompact) (z : π.Space) (hz : z ∈ Lᗮ) :
      π.action (k : G) z ∈ Lᗮ := by
    apply (L.mem_orthogonal' _).mpr
    intro x hx
    have hx' : π.action ((k : G)⁻¹) x ∈ L := by
      simpa only [Subgroup.coe_inv] using hK k⁻¹ x hx
    have heq : π.action (k : G) (π.action ((k : G)⁻¹) x) = x := by
      change (π.action (k : G) * π.action ((k : G)⁻¹)) x = x
      rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    have h := hUnitary k z (π.action ((k : G)⁻¹) x)
    rw [heq] at h
    exact h.trans (L.inner_left_of_mem_orthogonal hx' hz)
  have hyHC : (y : π.Space) ∈ X := by
    change (y : π.Space) ∈ harishChandraSpace R π.toFrechet
    rw [harishChandraSpace_eq_kFiniteVectors R π.toFrechet hadm]
    let S := Submodule.span ℂ (Set.range fun k : R.maximalCompact => π.action (k : G) y.val)
    have hS : S ≤ Lᗮ := Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hOrthK k _ y.2)
    change FiniteDimensional ℂ S
    exact FiniteDimensional.of_injective _ (Submodule.inclusion_injective hS)
  refine ⟨⟨y.val, hyHC⟩, ?_⟩
  intro x
  change X at x
  calc
    ⟪(y : π.Space), (x.val : π.Space)⟫_ℂ = ⟪y, f x⟫_ℂ :=
      (Lperp.inner_orthogonalProjectionOnto_eq_of_mem_left y x.val).symm
    _ = ℓ' (f x) := congrArg (fun δ => δ (f x)) hy
    _ = ℓ x := by
      change (LinearMap.ker f).liftQ ℓ (hKer.trans_le hℓ) (e.symm (f x)) = ℓ x
      rw [show e.symm (f x) = Submodule.Quotient.mk (p := f.ker) x from
        f.quotKerEquivOfSurjective_symm_apply hf x, Submodule.liftQ_apply]

end Langlands.RealReductive
