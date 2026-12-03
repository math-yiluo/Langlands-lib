import Langlands.Covering.KazhdanPatterson.GenuineSmooth
import Langlands.Covering.KazhdanPatterson.LocalSplitTopology
import Langlands.HarmonicAnalysis.GeneralScalarHaarScalingProof
import Langlands.Representation.Whittaker.MirabolicPairingRigidityElementary

/-! # Second countability of covers with an open local splitting, and Schur's lemma -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Set Topology TopologicalSpace
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

namespace LocalSplitData

variable {E G : Type*} [Group E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {π : E →* G} (D : LocalSplitData π)

/-- The topology of an open local splitting is second countable when the base group is second
countable, the projection is surjective and its kernel is countable: countably many translates
of the lifted open subgroup cover the group. -/
theorem secondCountableTopology [SecondCountableTopology G] [Countable π.ker]
    (hπ : Function.Surjective π) : @SecondCountableTopology E D.topology := by
  let : TopologicalSpace E := D.topology
  have : IsTopologicalGroup E := D.isTopologicalGroup
  have : SecondCountableTopology D.base :=
    inferInstanceAs (SecondCountableTopology {x : G // x ∈ (D.base : Set G)})
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense G
  have : Countable S := hSc.to_subtype
  let x : S × π.ker → E := fun p => Function.surjInv hπ p.1 * p.2
  have hemb : ∀ p, IsOpenEmbedding fun u => x p * D.lift u := fun p =>
    (Homeomorph.mulLeft (x p)).isOpenEmbedding.comp D.isOpenEmbedding_lift
  have : ∀ p, SecondCountableTopology (range fun u => x p * D.lift u) := fun p =>
    (hemb p).isEmbedding.toHomeomorph.symm.secondCountableTopology
  refine secondCountableTopology_of_countable_cover (fun p => (hemb p).isOpen_range) ?_
  refine eq_univ_of_forall fun e => mem_iUnion.mpr ?_
  have hV : IsOpen {g : G | (π e)⁻¹ * g ∈ (D.base : Set G)} :=
    D.base.isOpen.preimage (continuous_const.mul continuous_id)
  obtain ⟨s, hsS, hsV⟩ := hSd.exists_mem_open hV ⟨π e, by simp⟩
  have hsV' : (π e)⁻¹ * s ∈ D.base := hsV
  let u : D.base := ⟨s⁻¹ * π e, by
    have h := D.base.inv_mem hsV'
    rwa [mul_inv_rev, inv_inv] at h⟩
  have hs : π (Function.surjInv hπ s) = s := Function.surjInv_eq hπ s
  let k := (Function.surjInv hπ s)⁻¹ * e * (D.lift u)⁻¹
  have hk : k ∈ π.ker := by
    rw [MonoidHom.mem_ker]
    simp only [k, map_mul, map_inv, hs, D.projects u, u]
    group
  refine ⟨(⟨s, hsS⟩, ⟨k, hk⟩), u, ?_⟩
  simp only [x, k]
  group

end LocalSplitData

/-- General linear groups over second countable topological rings are second countable. -/
theorem generalLinearGroup_secondCountableTopology (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [SecondCountableTopology R] (m : ℕ) :
    SecondCountableTopology (GeneralLinear m R) := by
  have : SecondCountableTopology (Matrix (Fin m) (Fin m) R) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin m → R))
  have : SecondCountableTopology (Matrix (Fin m) (Fin m) R)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type*} [CommGroup A] [Countable A] {m : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear m F) A) (D : LocalSplitData (projection σ))

/-- A central extension of `GL_m(F)` by a countable group, with the topology of an open local
splitting, is second countable. -/
theorem localSplit_secondCountableTopology :
    @SecondCountableTopology σ.Extension D.topology := by
  have : SecondCountableTopology F :=
    HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  have : SecondCountableTopology (GeneralLinear m F) :=
    generalLinearGroup_secondCountableTopology F m
  have : Countable (projection σ).ker := by
    rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection]
    exact Set.countable_range _ |>.to_subtype
  exact D.secondCountableTopology (NormalizedTwoCocycle.Extension.projection_surjective σ)

/-- An irreducible smooth complex representation of such a cover has countable dimension. -/
theorem localSplit_rank_le_aleph0 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ σ.Extension V)
    (hρ : letI : TopologicalSpace σ.Extension := D.topology; IsSmooth ρ)
    (hirr : ρ.IsIrreducible) : Module.rank ℂ V ≤ Cardinal.aleph0 := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have : SecondCountableTopology σ.Extension := localSplit_secondCountableTopology σ D
  exact Whittaker.MirabolicRigidity.rank_le_aleph0 ρ hρ hirr

end Langlands.KazhdanPatterson
