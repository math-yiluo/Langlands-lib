import Langlands.Covering.KazhdanPatterson.LocalSplitTopology
import Langlands.GroupTheory.CentralCocycle
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Representation.Smooth.RenardCentralCharacterProof
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Compactness.SigmaCompact

/-! # Sigma compactness for a cover with a local splitting -/

namespace Langlands.KazhdanPatterson.LocalSplitData

universe u v

variable {E : Type u} {G : Type v} [Group E] [Group G] [TopologicalSpace G]
  {π : E →* G} (D : LocalSplitData π)

/-- A lift of the chosen representative of a left coset of the splitting subgroup. -/
noncomputable def cosetLift (hπ : Function.Surjective π) (q : G ⧸ D.base.toSubgroup) : E :=
  Function.surjInv hπ q.out

@[simp]
theorem projection_cosetLift (hπ : Function.Surjective π) (q : G ⧸ D.base.toSubgroup) :
    π (D.cosetLift hπ q) = q.out :=
  Function.rightInverse_surjInv hπ q.out

/-- A locally split surjection with countable kernel over a sigma compact group has a
sigma compact covering topology. -/
theorem sigmaCompactSpace [IsTopologicalGroup G] [SigmaCompactSpace G] [Countable π.ker]
    (hπ : Function.Surjective π) : @SigmaCompactSpace E D.topology := by
  let : TopologicalSpace E := D.topology
  let : IsTopologicalGroup E := D.isTopologicalGroup
  let : SigmaCompactSpace D.base := D.base.isClosed.sigmaCompactSpace
  let Q := G ⧸ D.base.toSubgroup
  let : DiscreteTopology Q := QuotientGroup.discreteTopology D.base.isOpen
  let : LindelofSpace Q := Quotient.lindelofSpace
  let : Countable Q := countable_of_Lindelof_of_discrete
  let C (i : Q × π.ker) : Set E :=
    Set.range (fun b : D.base => D.cosetLift hπ i.1 * (i.2 : E) * D.lift b)
  have hC (i : Q × π.ker) : IsSigmaCompact (C i) :=
    isSigmaCompact_range (continuous_const.mul D.isOpenEmbedding_lift.continuous)
  have hcover : (⋃ i, C i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    let q : Q := QuotientGroup.mk (π x)
    let b : D.base := ⟨q.out⁻¹ * π x, QuotientGroup.eq.mp (QuotientGroup.out_eq' q)⟩
    let k : π.ker := ⟨(D.cosetLift hπ q)⁻¹ * x * (D.lift b)⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv, projection_cosetLift, D.projects]
      exact mul_inv_cancel _⟩
    refine Set.mem_iUnion.mpr ⟨(q, k), b, ?_⟩
    change D.cosetLift hπ q * ((D.cosetLift hπ q)⁻¹ * x * (D.lift b)⁻¹) * D.lift b = x
    rw [← mul_assoc, inv_mul_cancel_right, mul_inv_cancel_left]
  exact isSigmaCompact_univ_iff.mp (hcover ▸ isSigmaCompact_iUnion C hC)

end Langlands.KazhdanPatterson.LocalSplitData

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe uF uA uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] [Countable A] {r : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) A) (D : LocalSplitData (projection σ))

/-- Local covers of `GL` with countable coefficients are sigma compact. -/
theorem sigmaCompactSpace_localCover : @SigmaCompactSpace σ.Extension D.topology := by
  let : SigmaCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_sigmaCompactSpace F r
  let f (z : (projection σ).ker) : A := z.val.left
  have hf : Function.Injective f := by
    intro x y h
    have hx : x.val.right = 1 := x.property
    have hy : y.val.right = 1 := y.property
    exact Subtype.ext (NormalizedTwoCocycle.Extension.ext h (hx.trans hy.symm))
  let : Countable (projection σ).ker := hf.countable
  exact D.sigmaCompactSpace (projection_surjective σ)

/-- An irreducible smooth complex representation of a local cover has a central character. -/
theorem exists_centralCharacter_of_irreducible_localCover :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ V : SmoothRep.{0, max uF uA, uV} ℂ σ.Extension, V.IsIrreducible →
      ∃ χ : Subgroup.center σ.Extension →* ℂˣ, ∀ (z : Subgroup.center σ.Extension) (v : V),
        V.representation z v = (χ z : ℂ) • v := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : TotallyDisconnectedSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  let : T2Space σ.Extension := D.t2Space
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : TotallyDisconnectedSpace σ.Extension := D.totallyDisconnectedSpace
  let : SigmaCompactSpace σ.Extension := sigmaCompactSpace_localCover σ D
  intro V hV
  exact (Renard.Smooth.centralCharacter.{max uF uA, uV, uV} σ.Extension
    (Subgroup.center σ.Extension) le_rfl).1 V V.representation V.isSmooth hV

end Langlands.KazhdanPatterson
