import Langlands.Endoscopy.SimultaneousTransferQuotient
import Langlands.Endoscopy.Weighted.OrbitalGermProof
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Support

/-! # Geometric distributions on topological orbital quotients -/

noncomputable section
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm Filter
open scoped Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer

universe u v w

/-- Orbital data together with the topology and function realization of the raw tests. -/
structure ArchOrbital where
  tests : Tests.{u,v}
  [topology : TopologicalSpace tests.Test]
  [addGroup : IsTopologicalAddGroup tests.Test]
  [smul : ContinuousSMul ℂ tests.Test]
  X : Type w
  [points : TopologicalSpace X]
  value : tests.Test →ₗ[ℂ] X → ℂ

attribute [instance] ArchOrbital.topology ArchOrbital.addGroup ArchOrbital.smul ArchOrbital.points

namespace ArchOrbital
variable (A : ArchOrbital.{u,v,w})

/-- The quotient by **all** the specified orbital evaluations, with the quotient topology. -/
abbrev Q := A.tests.Q

/-- The continuous orbital projection. -/
def proj : A.tests.Test →L[ℂ] A.Q := A.tests.kernel.mkQL

theorem proj_open : IsOpenMap A.proj := A.tests.kernel.isOpenMap_mkQ

theorem proj_surjective : Function.Surjective A.proj := A.tests.kernel.mkQ_surjective

theorem continuous_iff {Y : Type*} [TopologicalSpace Y] (T : A.Q → Y) :
    Continuous T ↔ Continuous (T ∘ A.proj) := A.tests.kernel.isQuotientMap_mkQL.continuous_iff

/-- Tests whose topological support misses `S`. This requires neighborhood vanishing. -/
def away (S : Set A.X) : Submodule ℂ A.tests.Test where
  carrier := {f | Disjoint (tsupport (A.value f)) S}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred, map_add]
    exact Disjoint.mono_left (tsupport_add _ _) (disjoint_sup_left.mpr ⟨hf, hg⟩)
  smul_mem' a f hf := by
    rw [Set.mem_ofPred, map_smul]
    exact Disjoint.mono_left (tsupport_smul_subset_right (fun _ => a) _) hf

/-- The subspace of the continuous dual with prescribed support on the test space. -/
def supported (S : Set A.X) : Submodule ℂ (A.Q →L[ℂ] ℂ) where
  carrier := {δ | ∀ f ∈ A.away S, δ (A.proj f) = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro δ ε hd he f hf
    rw [add_apply, hd f hf, he f hf, add_zero]
  smul_mem' := by
    intro a δ hd f hf
    rw [smul_apply, hd f hf, smul_zero]

theorem supported_mono {S T : Set A.X} (h : S ⊆ T) : A.supported S ≤ A.supported T := by
  intro δ hδ f hf
  exact hδ f (Disjoint.mono_right h hf)

@[simp] theorem supported_empty : A.supported ∅ = ⊥ := by
  apply eq_bot_iff.mpr
  intro δ hδ
  change δ = 0
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := A.proj_surjective x
  exact hδ f (show Disjoint (tsupport (A.value f)) ∅ by simp)

/-- A geometric functional is supported on a finite union of the specified orbits.
For an auxiliary extension use inverse images of orbits downstairs. -/
def geometric {ι : Type*} (orbit : ι → Set A.X) : Submodule ℂ (A.Q →L[ℂ] ℂ) where
  carrier := {δ | ∃ s : Set ι, s.Finite ∧ δ ∈ A.supported (⋃ i ∈ s, orbit i)}
  zero_mem' := ⟨∅, Set.finite_empty, (A.supported _).zero_mem⟩
  add_mem' := by
    rintro δ ε ⟨s, hs, hδ⟩ ⟨t, ht, hε⟩
    refine ⟨s ∪ t, hs.union ht, (A.supported _).add_mem ?_ ?_⟩
    · exact A.supported_mono (Set.biUnion_subset_biUnion_left Set.subset_union_left) hδ
    · exact A.supported_mono (Set.biUnion_subset_biUnion_left Set.subset_union_right) hε
  smul_mem' := by
    rintro a δ ⟨s, hs, hδ⟩
    exact ⟨s, hs, (A.supported _).smul_mem a hδ⟩

/-- Simultaneous finite orbit support and the condition on semisimple parts.
`S` is the preimage of the prescribed classes under the semisimple part map. -/
def geomAt {ι : Type*} (orbit : ι → Set A.X) (S : Set A.X) :=
  A.geometric orbit ⊓ A.supported S

theorem geomAt_eq {ι : Type*} (orbit : ι → Set A.X) (S : Set A.X)
    (h : ∃ s : Set ι, s.Finite ∧ S ⊆ ⋃ i ∈ s, orbit i) :
    A.geomAt orbit S = A.supported S := by
  obtain ⟨s, hs, hS⟩ := h
  exact inf_eq_right.mpr fun δ hδ => ⟨s, hs, A.supported_mono hS hδ⟩

/-- Close the image of the tests supported off `S` in the orbital quotient. -/
def germKernel (S : Set A.X) : Submodule ℂ A.Q :=
  ((A.away S).map A.tests.classOf).topologicalClosure

abbrev Local (S : Set A.X) := A.Q ⧸ A.germKernel S

def localize (S : Set A.X) : A.Q →L[ℂ] A.Local S := (A.germKernel S).mkQL

theorem mem_supported_iff {S : Set A.X} {δ : A.Q →L[ℂ] ℂ} :
    δ ∈ A.supported S ↔ A.germKernel S ≤ δ.ker := by
  constructor
  · intro h
    refine Submodule.topologicalClosure_minimal _ ?_ δ.isClosed_ker
    rintro _ ⟨f, hf, rfl⟩
    exact h f hf
  · intro h f hf
    exact h (Submodule.le_topologicalClosure _ ⟨f, hf, rfl⟩)

/-- The continuous dual of the local quotient is precisely the supported subspace. -/
def supportedEquiv (S : Set A.X) : (A.Local S →L[ℂ] ℂ) ≃ₗ[ℂ] A.supported S where
  toFun D := ⟨D.comp (A.localize S), (A.mem_supported_iff).mpr (by
    intro x hx
    change D ((A.germKernel S).mkQ x) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero])⟩
  invFun δ := (A.germKernel S).liftQL δ.val (A.mem_supported_iff.mp δ.property)
  left_inv D := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := (A.germKernel S).mkQ_surjective x
    rfl
  right_inv δ := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    rfl
  map_add' D D' := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    rfl
  map_smul' c D := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    rfl

@[simp] theorem supportedEquiv_apply (S : Set A.X) (D : A.Local S →L[ℂ] ℂ) (x : A.Q) :
    (A.supportedEquiv S D).val x = D (A.localize S x) := rfl

/-- Conditions for cutting off around `S` in the filter `L` of regular indices.
The multiplier on the test points is one near `S`. Its orbital multiplier
vanishes outside the specified set of regular indices. -/
structure Cutoffs (S : Set A.X) (L : Filter A.tests.Index) : Prop where
  avoids : ∀ f ∈ A.away S, ∀ᶠ i in L, A.tests.orbital i f = 0
  cut : ∀ U ∈ L, ∃ (m : A.X → ℂ) (b : A.tests.Index → ℂ),
    (∀ x ∈ S, ∀ᶠ y in 𝓝 x, m y = 1) ∧ Function.support b ⊆ U ∧
    ∀ f : A.tests.Test, ∃ g : A.tests.Test, (∀ x, A.value g x = m x * A.value f x) ∧
      ∀ i, A.tests.orbital i g = b i * A.tests.orbital i f

variable {A} {S : Set A.X} {L : Filter A.tests.Index}

theorem Cutoffs.map_away (h : A.Cutoffs S L) :
    (A.away S).map A.tests.classOf = vanishing A.tests L := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    exact h.avoids f hf
  · intro q hq
    obtain ⟨f, rfl⟩ := A.proj_surjective q
    obtain ⟨m, b, hm, hb, hmul⟩ := h.cut {i | A.tests.orbital i f = 0} hq
    obtain ⟨g, hg, hc⟩ := hmul f
    refine ⟨f - g, ?_, ?_⟩
    · apply Set.disjoint_left.mpr
      intro x hx hS
      refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
      filter_upwards [hm x hS] with y hy
      rw [map_sub, Pi.sub_apply, hg, hy, one_mul, sub_self]
      rfl
    · apply (A.tests.classOf_eq_iff (f - g) f).mpr
      intro i
      rw [map_sub, hc]
      by_cases hi : b i = 0
      · rw [hi, zero_mul, sub_zero]
      · rw [show A.tests.orbital i f = 0 from hb hi, mul_zero, sub_zero]

theorem Cutoffs.germKernel_eq (h : A.Cutoffs S L) :
    A.germKernel S = (vanishing A.tests L).topologicalClosure := by
  rw [germKernel, h.map_away]

variable {B : ArchOrbital.{u,v,w}} {R : Set B.X} {L' : Filter B.tests.Index}

/-- Continuous maps preserving vanishing of regular orbital germs descend to local tests. -/
theorem Cutoffs.maps_kernel (h : A.Cutoffs S L) (k : B.Cutoffs R L')
    (T : A.Q →L[ℂ] B.Q) (hv : ∀ q ∈ vanishing A.tests L, T q ∈ vanishing B.tests L') :
    A.germKernel S ≤ (B.germKernel R).comap T.toLinearMap := by
  rw [h.germKernel_eq, k.germKernel_eq]
  refine Submodule.topologicalClosure_minimal _ (fun q hq =>
    Submodule.le_topologicalClosure _ (hv q hq)) ?_
  exact (Submodule.isClosed_topologicalClosure _).preimage T.continuous

/-- Test transfer or restriction on the localized quotients. -/
def localMap (T : A.Q →L[ℂ] B.Q) (h : A.germKernel S ≤ (B.germKernel R).comap T.toLinearMap) :
    A.Local S →L[ℂ] B.Local R :=
  (A.germKernel S).liftQL ((B.localize R).comp T) (by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h hx))

/-- Transpose of a map that descends to localized tests, in fixed Haar coordinates. -/
def transpose (T : A.Q →L[ℂ] B.Q) (h : A.germKernel S ≤ (B.germKernel R).comap T.toLinearMap) :
    B.supported R →ₗ[ℂ] A.supported S where
  toFun δ := ⟨δ.val.comp T, A.mem_supported_iff.mpr fun _ hx =>
    B.mem_supported_iff.mp δ.property (h hx)⟩
  map_add' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl
  map_smul' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl

theorem transpose_local (T : A.Q →L[ℂ] B.Q)
    (h : A.germKernel S ≤ (B.germKernel R).comap T.toLinearMap) (δ : B.Local R →L[ℂ] ℂ) :
    transpose T h (B.supportedEquiv R δ) = A.supportedEquiv S (δ.comp (localMap T h)) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  rfl

/-- Transfer by transposition, using only regular matching near the prescribed support,
continuity, and detection on the strongly ambient-regular locus. -/
def transferGeom (h : A.Cutoffs S L) (k : B.Cutoffs R L') (T : A.Q →L[ℂ] B.Q)
    {m : Matching A.tests B.tests} (ht : m.IsTransfer T.toLinearMap)
    (hn : RowsNear m L L') (hd : Detects B.tests L' m.regular) :
    B.supported R →ₗ[ℂ] A.supported S :=
  transpose T (h.maps_kernel k T (fun _ => hn.transfer_vanishing ht hd))

@[simp] theorem transferGeom_apply (h : A.Cutoffs S L) (k : B.Cutoffs R L') (T : A.Q →L[ℂ] B.Q)
    {m : Matching A.tests B.tests} (ht : m.IsTransfer T.toLinearMap)
    (hn : RowsNear m L L') (hd : Detects B.tests L' m.regular) (δ : B.supported R) (x : A.Q) :
    (transferGeom h k T ht hn hd δ).val x = δ.val (T x) := rfl

/-- A support-compatible transpose restricts to the finite-orbit spaces if the source
support is covered by finitely many orbits. The target distribution already has finite
orbit support by definition. -/
def transposeGeom {ι κ : Type*} (a : ι → Set A.X) (b : κ → Set B.X)
    (hS : ∃ s : Set ι, s.Finite ∧ S ⊆ ⋃ i ∈ s, a i)
    (T : A.Q →L[ℂ] B.Q) (h : A.germKernel S ≤ (B.germKernel R).comap T.toLinearMap) :
    B.geomAt b R →ₗ[ℂ] A.geomAt a S where
  toFun δ := ⟨δ.val.comp T, by
    rw [A.geomAt_eq a S hS]
    exact (transpose T h ⟨δ.val, δ.property.2⟩).property⟩
  map_add' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl
  map_smul' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl

/-- For restriction to a Levi, sufficiently regular Levi evaluations agree with the
ambient evaluations up to a scalar. This suffices to descend restriction and hence
to induce on supported distributions. -/
theorem Cutoffs.restrict_kernel (h : A.Cutoffs S L) (k : B.Cutoffs R L')
    (T : A.Q →L[ℂ] B.Q) (V : Set B.tests.Index) (hd : Detects B.tests L' V)
    (near : ∀ U ∈ L, ∀ᶠ j in L', j ∈ V → ∃ i ∈ U, ∃ c : ℂ,
      ∀ q : A.Q, B.tests.eval j (T q) = c * A.tests.eval i q) :
    A.germKernel S ≤ (B.germKernel R).comap T.toLinearMap := by
  apply h.maps_kernel k T
  intro q hq
  apply hd
  filter_upwards [near {i | A.tests.eval i q = 0} hq] with j hj hjV
  obtain ⟨i, hi, c, hc⟩ := hj hjV
  rw [hc q, show A.tests.eval i q = 0 from hi, mul_zero]

end ArchOrbital
end Langlands.Endoscopy.GeometricTransfer
