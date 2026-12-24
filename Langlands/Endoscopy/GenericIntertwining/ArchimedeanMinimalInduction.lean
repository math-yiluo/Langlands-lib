import Langlands.Endoscopy.GenericIntertwining.ArchimedeanModels
import Langlands.Representation.Archimedean.CompactUnitaryFiniteVectors
import Langlands.Representation.RealReductive.MinimalParabolicZeroLeviCompact
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.FiniteCentralCoverLieEquiv
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof
import Langlands.Representation.RealReductive.BasicRepresentation

/-! # Inducing data for minimal parabolic pairs -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory _root_.InnerProductSpace

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}

/-- Every minimal pair is cuspidal. Its entire zero Levi algebra lies in the
compact subalgebra. -/
theorem cuspidal_of_minimal (hP : P.IsMinimal) : P.IsCuspidal := by
  obtain ⟨_, ht⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := ℝ)
    (L := P.zeroLeviLieAlgebra)
  refine ⟨_, ht, fun X _ => ?_⟩
  apply (R.mem_realKAlgebra_iff_exp_smul).mpr
  intro t
  let Y := t • X
  have hY : ((Y : R.lieAlgebra) : 𝔸) ∈ P.zeroLevi.lieAlgebra :=
    P.mem_zeroLevi_lieAlgebra.mpr ⟨Y.val.property, Y.property⟩
  let Z : P.zeroLevi.lieAlgebra := ⟨_, hY⟩
  have he : R.exp (t • (X : R.lieAlgebra)) = (P.zeroLevi.exp Z : G) := by
    apply R.toUnits_injective
    rw [← P.zeroLevi_toUnits_apply, R.toUnits_exp, P.zeroLevi.toUnits_exp]
    rfl
  rw [he]
  exact P.mem_maximalCompact_of_mem_zeroLeviSubgroup hP (P.zeroLevi.exp Z).property

/-- Compactness gives admissibility and square integrability for the inducing data. -/
theorem discreteSeries_of_minimal (hP : P.IsMinimal) (hu : σ.IsUnitary)
    (hi : σ.IsIrreducible) : P.zeroLevi.IsIrreducibleDiscreteSeries σ := by
  let := P.compactSpace_zeroLeviSubgroup hP
  let := P.zeroLevi.t2Space
  let : MeasurableSpace P.zeroLeviSubgroup := borel _
  let : BorelSpace P.zeroLeviSubgroup := ⟨rfl⟩
  have : FiniteDimensional ℂ σ.Space :=
    Langlands.Archimedean.finiteDimensional_of_compact_unitary_irreducible σ.action Measure.haar
      σ.continuous_action (fun g x => by
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hu g x x, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]) hi
  let : CompactSpace P.zeroLevi.zeroGroup := isCompact_iff_compactSpace.mp
    P.zeroLevi.isClosed_zeroGroup.isCompact
  let : MeasurableSpace P.zeroLevi.zeroGroup := borel _
  let : BorelSpace P.zeroLevi.zeroGroup := ⟨rfl⟩
  refine ⟨hi, fun _ _ _ => inferInstance, ‹MeasurableSpace P.zeroLevi.zeroGroup›,
    ‹BorelSpace P.zeroLevi.zeroGroup›, Measure.haar, inferInstance, fun g => hu g, ?_⟩
  intro v _ w _
  exact (continuous_coefficient P.zeroLevi σ v w).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem dense_smooth (R : RealReductiveGroup 𝔸 G) (π : FrechetRepresentation.{v,b} G) :
    Dense (smoothVectorsFrechet R π : Set π.Space) := by
  intro v
  have hv : v ∈ (harishChandraSpace R π).topologicalClosure := by
    rw [topologicalClosure_harishChandraSpace]
    exact Submodule.mem_top
  exact closure_mono (s := (harishChandraSpace R π : Set π.Space)) (fun _ hx => hx.2) hv

/-- Nonvanishing of the restriction to the smooth inducing model. -/
def NonzeroOnSmooth (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,b} G)
    (ℓ : π.Space →L[ℂ] ℂ) : Prop :=
  ∃ v ∈ smoothVectorsFrechet R π.toFrechet, ℓ v ≠ 0

/-- A continuous nonzero form cannot vanish on the dense Harish-Chandra space. -/
theorem smooth_witness {π : HilbertRepresentation.{v,b} G} (R : RealReductiveGroup 𝔸 G)
    {ℓ : π.Space →L[ℂ] ℂ} (hℓ : ℓ ≠ 0) : NonzeroOnSmooth R π ℓ := by
  unfold NonzeroOnSmooth
  by_contra! h
  apply hℓ
  apply ContinuousLinearMap.ext
  intro v
  let S : Set π.Space := (smoothVectorsFrechet R π.toFrechet : Set π.toFrechet.Space)
  have hd : Dense S := dense_smooth R π.toFrechet
  have hk : S ⊆ (LinearMap.ker ℓ.toLinearMap : Set π.Space) := fun x hx => h x hx
  exact closure_minimal hk ℓ.isClosed_ker (hd v)

/-- Pullback by the Weyl isomorphism preserves irreducibility. -/
theorem WeylLift.act_irreducible {Q : ParabolicPair R} (w : WeylLift P Q)
    (hi : σ.IsIrreducible) : (w.act σ).IsIrreducible := by
  refine ⟨hi.1, fun W hc hs => hi.2 W hc ?_⟩
  intro g v hv
  obtain ⟨m, rfl⟩ := w.levi.surjective g
  exact hs m v hv

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
