import Langlands.Stabilization.Ordinary.Spectral.KernelRank
import Langlands.Stabilization.Ordinary.Spectral.PlaceKernels
import Langlands.TraceFormula.Ordinary.Products
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # Level kernels by restriction of finite local types -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 200000

open Filter Finset CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.TraceFormula.Ordinary Langlands.Archimedean Langlands.FiniteVectors
open scoped Classical CompactlySupported CategoryTheory.MonObj Topology Pointwise

namespace Langlands.Stabilization.Ordinary.Spectral.KernelRank

private theorem closed {Y : Type*} [Group Y] [TopologicalSpace Y] [T2Space Y]
    [IsTopologicalGroup Y] (X : Subgroup Y) [LocallyCompactSpace X] : IsClosed (X : Set Y) := by
  obtain ⟨s,hc,hs⟩ := exists_compact_mem_nhds (1 : X)
  rw [Topology.IsInducing.subtypeVal.nhds_eq_comap] at hs
  obtain ⟨U,hU,hsub⟩ := mem_comap.mp hs
  apply X.isClosed_of_isLocallyClosedAt X.one_mem
  refine isLocallyClosedAt_iff_exists_isClosed_eventuallyEqSet.mpr
    ⟨_, (hc.image continuous_subtype_val).isClosed, ?_⟩
  filter_upwards [hU] with y hy
  apply propext
  constructor
  · intro h
    exact ⟨⟨y,h⟩, hsub (show (⟨y,h⟩ : X) ∈ Subtype.val ⁻¹' U from hy), rfl⟩
  · rintro ⟨z,_,rfl⟩
    exact z.property

section Products

variable {V : Type*} [Fintype V] {G : V → Type*} [∀ v, Group (G v)]
    (X : Subgroup (∀ v, G v)) (K : Subgroup X) (H : ∀ v, Subgroup (G v))

theorem finite_product (f : ∀ v, G v → ℂ)
    (hk : ∀ x : K, ∀ v, x.val.val v ∈ H v)
    (hf : ∀ v, IsFiniteVector (left (H v)) (f v)) :
    IsFiniteVector (left K) (fun x : X => ∏ v, f v (x.val v)) := by
  let p (v : V) := fun x : X => x.val v
  let W (v : V) := (orbitSpan (left (H v)) (f v)).map (LinearMap.funLeft ℂ ℂ (p v))
  have fg (s : Finset V) : (∏ v ∈ s, W v).FG := by
    induction s using Finset.induction_on with
    | empty => rw [prod_empty, Submodule.one_eq_span]; exact Submodule.fg_span_singleton _
    | @insert v s hv ih =>
      rw [prod_insert hv]
      exact ((Module.Finite.iff_fg.mp (hf v)).map _).mul ih
  let : FiniteDimensional ℂ (∏ v, W v : Submodule ℂ (X → ℂ)) := Module.Finite.iff_fg.mpr (fg univ)
  apply Submodule.finiteDimensional_of_le (S₂ := ∏ v, W v)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k,rfl⟩
  let g (v : V) := fun x : X => f v ((k.val.val v)⁻¹ * x.val v)
  have hm (v) : g v ∈ W v :=
    ⟨_,action_mem_orbitSpan (left (H v)) ⟨_,hk k v⟩ (f v),rfl⟩
  have hp (s : Finset V) : (∏ v ∈ s, g v) ∈ ∏ v ∈ s, W v := by
    induction s using Finset.induction_on with
    | empty => rw [prod_empty, prod_empty]; exact Submodule.one_le.mp le_rfl
    | @insert v s hv ih =>
      rw [prod_insert hv, prod_insert hv]
      exact Submodule.mul_mem_mul (hm v) ih
  have h : left K k (fun x : X => ∏ v, f v (x.val v)) = ∏ v, g v := by
    funext x
    rw [prod_apply]
    rfl
  change left K k (fun x : X => ∏ v, f v (x.val v)) ∈ ∏ v, W v
  rw [h]
  exact hp univ

variable [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)]
    [LocallyCompactSpace X]

/-- Restrict the elementary kernel to a locally compact subgroup of the product. -/
def restrict (f : ∀ v, C_c(G v, ℂ)) : C_c(X, ℂ) where
  toFun x := ∏ v, f v (x.val v)
  continuous_toFun := continuous_finsetProd _ fun v _ =>
    (f v).continuous.comp ((continuous_apply v).comp continuous_subtype_val)
  hasCompactSupport' := by
    have h : HasCompactSupport (fun x : ∀ v, G v => ∏ v, f v (x v)) :=
      (isCompact_univ_pi (fun v => (f v).hasCompactSupport)).of_isClosed_subset
        (isClosed_tsupport _) (tsupport_piTensor_subset fun v => (f v : G v → ℂ))
    exact h.comp_isClosedEmbedding (closed X).isClosedEmbedding_subtypeVal

end Products

open CentralDatum.Level CentralFibre
attribute [local instance] Measures.haar secondCountableDomain

variable {F : Type} [Field F] [NumberField F] {B : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine B.X.left] [LocallyOfFiniteType B.X.hom] {A : CentralDatum F B}
    {L : A.Level} (m : L.Measures)

def pure (f : ∀ v : L.V, C_c(PlaceGroupPoints F B v.val, ℂ)) : C_c(L.Domain, ℂ) :=
  letI := m.lc
  restrict (localDomain L.V A.Z) f

/-- The subgroup and local types may be chosen separately for each kernel. -/
structure LocalTypes (f : ∀ v : L.V, C_c(PlaceGroupPoints F B v.val, ℂ)) where
  K : Subgroup L.Domain
  H : ∀ v : L.V, Subgroup (PlaceGroupPoints F B v.val)
  contained : ∀ x : K, ∀ v, x.val.val v ∈ H v
  finite : ∀ v, IsFiniteVector (left (H v)) (f v : PlaceGroupPoints F B v.val → ℂ)
  admissible : ∀ π : L.Unitary.{0},
    IsAdmissibleGKModule (linearRepresentation ((UnitaryOrbit.action π.val.model).comp K.subtype))
  lift : ∀ b : C_c(L.Domain, ℂ), ∃ g : A.D.normOne, A.project g =
    extend L.V A.Z L.K A.ζ (CentralLift.project m.dz L.character (outerProduct m (pure m f) b))

variable {m}

def LocalTypes.level {f : ∀ v : L.V, C_c(PlaceGroupPoints F B v.val, ℂ)}
    (P : LocalTypes m f) (hi : m.dg.IsInvInvariant) : LevelKernel m where
  kernel := pure m f
  invariant := hi
  finite π := KernelRank.finite P.K (pure m f) m.dg π.val
    (finite_product _ P.K P.H (fun v => (f v : PlaceGroupPoints F B v.val → ℂ))
      P.contained P.finite) (P.admissible π)
  lift := P.lift

end Langlands.Stabilization.Ordinary.Spectral.KernelRank

#check Langlands.Stabilization.Ordinary.Spectral.KernelRank.LocalTypes.level
