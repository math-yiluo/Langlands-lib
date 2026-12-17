import Langlands.Representation.RealReductive.IdentityComponentInduction
import Langlands.Representation.RealReductive.ConnectedDiscreteSeriesParameter
import Langlands.Representation.RealReductive.OrthogonalSumIndexCount
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.Archimedean.FiniteIndexUnitaryRestrictionProof
import Langlands.Representation.Archimedean.FiniteIndexInductionDecomposition

/-! # Discrete series on the intersection of the zero Levi with the identity component -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean MeasureTheory
open scoped InnerProductSpace
namespace Langlands.RealReductive
universe u v w z
namespace HilbertRepresentation
open private stabilizes_of_finiteIndex orthogonal_invariant from
  Langlands.Representation.Archimedean.FiniteIndexUnitaryRestrictionProof

variable {G : Type v} [Group G] [TopologicalSpace G] {H : Type z} [Group H] [TopologicalSpace H]
  (π : HilbertRepresentation.{v,w} G) (f : H →* G) (hf : Continuous f)

/-- Pull back the action along a continuous homomorphism, retaining its Hilbert space. -/
def pullbackAlong (hf : Continuous f) : HilbertRepresentation.{z,w} H where
  Space := π.Space
  action := π.action.comp f
  continuous_action := π.continuous_action.comp ((hf.comp continuous_fst).prodMk continuous_snd)

/-- Restriction through a homomorphism with finite-index image has finite length
for an irreducible unitary representation, with an orthogonal splitting. -/
theorem exists_isOrthogonalSumOf_pullbackAlong [Finite (G ⧸ f.range)]
    (hi : π.IsIrreducible) (hu : π.IsUnitary) :
    ∃ n : ℕ, ∃ τ : Fin n → HilbertRepresentation.{z,w} H,
      (π.pullbackAlong f hf).IsOrthogonalSumOf τ ∧ ∀ i, (τ i).IsUnitary := by
  classical
  let ρ := π.pullbackAlong f hf
  have hρ : ρ.IsUnitary := fun g => hu (f g)
  have hchain (W : ℕ → Submodule ℂ π.Space) (hc : ∀ n, IsClosed (W n : Set π.Space))
      (hw : ∀ n g x, x ∈ W n → ρ.action g x ∈ W n) : ¬ StrictMono W := by
    intro hstrict
    have hstable (n : ℕ) : ∀ g ∈ f.range, ∀ x ∈ W n, π.action g x ∈ W n := by
      rintro _ ⟨g,rfl⟩ x hx
      exact hw n g x hx
    obtain ⟨n, hn⟩ := stabilizes_of_finiteIndex f.range π.action hu hi (fun n => (W n)ᗮ)
      (fun n => (W n).isClosed_orthogonal)
      (fun n => orthogonal_invariant f.range π.action hu _ (hstable n))
      (fun _ _ h => Submodule.orthogonal_le (hstrict.monotone h))
    have hle : (W n)ᗮ ≤ (W (n+1))ᗮ := hn.le.trans (iInf_le _ (n+1))
    have he := Submodule.orthogonal_le hle
    rw [Submodule.orthogonal_orthogonal_eq_closure, (hc _).submodule_topologicalClosure_eq,
      Submodule.orthogonal_orthogonal_eq_closure, (hc _).submodule_topologicalClosure_eq] at he
    exact (hstrict (Nat.lt_succ_self n)).not_ge he
  obtain ⟨s, hv, ho, hs⟩ := exists_finiteOrthogonalIrreducibleDecomposition_of_no_strictMono
    ρ.action hρ hchain ⊤ (by simp) (fun _ _ _ => Submodule.mem_top)
  let e := (Fintype.equivFin s).symm
  let V (i : Fin (Fintype.card s)) := (e i).val
  have hV (i : Fin (Fintype.card s)) := hv (V i) (e i).property
  let (i : Fin (Fintype.card s)) : CompleteSpace (V i) := (hV i).1.completeSpace_coe
  let τ (i : Fin (Fintype.card s)) := ρ.closedInvariantSubmodule (V i) (hV i).1 (hV i).2.choose
  let j (i : Fin (Fintype.card s)) := (V i).subtypeₗᵢ
  have horth : OrthogonalFamily ℂ (fun i => V i) j := by
    intro i k hik x y
    exact (ho (e i).property (e k).property
      (fun h => hik (e.injective (Subtype.ext h)))).inner_eq x.property y.property
  have hsup : (⨆ i, V i) = ⊤ := by
    apply top_unique
    rw [← hs]
    refine Finset.sup_le fun U hU => ?_
    obtain ⟨i, hi'⟩ := e.surjective ⟨U,hU⟩
    exact le_iSup_of_le i (by simp [V,hi'])
  refine ⟨_, τ, ⟨j, fun i => ⟨(hV i).2.choose_spec, fun _ _ => rfl⟩, horth, fun x => ?_⟩, ?_⟩
  · have hrange : LinearMap.range horth.linearIsometry.toLinearMap = ⊤ := by
      rw [horth.range_linearIsometry]
      simp only [j, Submodule.subtypeₗᵢ_toLinearMap, Submodule.range_subtype, hsup]
      exact top_unique (Submodule.le_topologicalClosure _)
    obtain ⟨y, hy⟩ := LinearMap.range_eq_top.mp hrange x
    change horth.linearIsometry y = x at hy
    rw [horth.linearIsometry_apply, tsum_fintype] at hy
    exact ⟨fun i => y i, hy⟩
  · intro i g x y
    exact hρ g (show V i from x).val (show V i from y).val

end HilbertRepresentation

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup
variable (R : RealReductiveGroup A G) {H : Type z} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] (S : RealReductiveGroup A H)

include R in
theorem finiteIndex_of_isOpen (U : Subgroup G) (ho : IsOpen (U : Set G)) : U.FiniteIndex := by
  let : Finite (G ⧸ Subgroup.connectedComponentOfOne G) := (compactCartanIdentityComponent R).2.2.1
  let : (Subgroup.connectedComponentOfOne G).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.finiteIndex_of_le (H := Subgroup.connectedComponentOfOne G) (fun _ hg =>
    IsClopen.connectedComponent_subset ⟨U.isClosed_of_isOpen ho,ho⟩ U.one_mem hg)

set_option maxHeartbeats 1000000 in
/-- On groups equal to their norm-one subgroups, discrete series pull back
along open embeddings to finite orthogonal sums of discrete series. -/
theorem exists_discreteSeries_pullbackAlong (hR : R.zeroGroup = ⊤) (hS : S.zeroGroup = ⊤)
    (f : H →* G) (hf : Topology.IsOpenEmbedding f) (π : HilbertRepresentation.{v,w} G)
    (hd : R.IsIrreducibleDiscreteSeries π) :
    ∃ n : ℕ, ∃ τ : Fin n → HilbertRepresentation.{z,w} H,
      (π.pullbackAlong f hf.continuous).IsOrthogonalSumOf τ ∧
      ∀ i, S.IsIrreducibleDiscreteSeries (τ i) ∧ (τ i).IsUnitary := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let := R.secondCountableTopology
  let := S.secondCountableTopology
  obtain ⟨m,bm,μ,hμ,hδ⟩ := hd.2.2
  let e := R.fullSliceEquiv hR
  let ν := μ.map e
  let : ν.IsHaarMeasure := e.isHaarMeasure_map μ
  have hm : ν.comap (Subtype.val : R.zeroGroup → G) = μ :=
    e.toHomeomorph.isOpenEmbedding.measurableEmbedding.comap_map μ
  rw [← hm] at hδ
  obtain ⟨hu,hc⟩ := (discreteSeriesHilbertCoefficients R inferInstance hR ν inferInstance π hd.1).mp hδ
  let : f.range.FiniteIndex := R.finiteIndex_of_isOpen f.range hf.isOpen_range
  obtain ⟨n,τ,hs,hτ⟩ := π.exists_isOrthogonalSumOf_pullbackAlong f hf.continuous hd.1 hu
  refine ⟨n,τ,hs,fun i => ⟨?_, hτ i⟩⟩
  obtain ⟨j,hj,_⟩ := hs
  let ω := ν.comap f
  let : ω.IsHaarMeasure := Measure.IsHaarMeasure.comap (f := f) (mH := inferInstance) ν hf
  have he : Topology.IsOpenEmbedding S.zeroGroup.subtype := by
    have h : IsOpen (S.zeroGroup : Set H) := by rw [hS, Subgroup.coe_top]; exact isOpen_univ
    exact h.isOpenEmbedding_subtypeVal
  have hi := (hj i).1
  refine ⟨hi, S.isAdmissible_of_isIrreducible_isUnitary _ hi (hτ i),
    inferInstanceAs (MeasurableSpace S.zeroGroup), inferInstanceAs (BorelSpace S.zeroGroup),
    ω.comap S.zeroGroup.subtype, Measure.IsHaarMeasure.comap (f := S.zeroGroup.subtype)
      (mH := inferInstance) ω he,
    (discreteSeriesHilbertCoefficients S inferInstance hS ω inferInstance _ hi).mpr ⟨hτ i,?_⟩⟩
  intro x y
  have hc' : MemLp (fun g : G => ⟪j i x, π.action g (j i y)⟫_ℂ) 2 (ω.map f) := by
    rw [show ω.map f = ν.restrict (Set.range f) from hf.measurableEmbedding.map_comap ν]
    exact (hc (j i x) (j i y)).restrict _
  have hfun : (fun g : H => ⟪x, (τ i).action g y⟫_ℂ) =
      (fun g : G => ⟪j i x, π.action g (j i y)⟫_ℂ) ∘ f := by
    funext g
    rw [← (j i).inner_map_map, (hj i).2]
    rfl
  rw [hfun]
  exact hf.measurableEmbedding.memLp_map_measure_iff.mp hc'

end RealReductiveGroup

namespace ParabolicPair
variable {R : RealReductiveGroup A G} (P : ParabolicPair R)

theorem isOpenEmbedding_componentZeroLeviInclusion :
    Topology.IsOpenEmbedding P.componentZeroLeviInclusion := by
  refine ⟨Topology.IsEmbedding.of_comp P.continuous_componentZeroLeviInclusion
    (continuous_subtype_val (p := fun g : G => g ∈ P.zeroLeviSubgroup)) ?_, ?_⟩
  · change Topology.IsEmbedding ((Subtype.val : Subgroup.connectedComponentOfOne G → G) ∘
      (Subtype.val : P.componentPair.zeroLeviSubgroup → Subgroup.connectedComponentOfOne G))
    exact Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  · have he : Set.range P.componentZeroLeviInclusion =
        Subtype.val ⁻¹' (Subgroup.connectedComponentOfOne G : Set G) := by
      ext m
      constructor
      · rintro ⟨x,rfl⟩
        exact x.val.property
      · intro hm
        exact ⟨⟨⟨m,hm⟩,(P.componentPair_zeroLevi _).mpr m.property⟩,rfl⟩
    rw [he]
    exact R.isOpen_connectedComponentOfOne.preimage continuous_subtype_val

/-- The coefficient for induction on the identity component splits into a
finite orthogonal sum of unitary discrete series on its zero Levi. -/
theorem exists_discreteSeries_componentCoefficient
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) :
    ∃ n : ℕ, ∃ τ : Fin n → HilbertRepresentation.{v,w} P.componentPair.zeroLeviSubgroup,
      (P.componentCoefficient σ).IsOrthogonalSumOf τ ∧
      ∀ i, P.componentPair.zeroLevi.IsIrreducibleDiscreteSeries (τ i) ∧ (τ i).IsUnitary :=
  P.zeroLevi.exists_discreteSeries_pullbackAlong P.componentPair.zeroLevi
    P.zeroLevi_zeroGroup_eq_top P.componentPair.zeroLevi_zeroGroup_eq_top
    P.componentZeroLeviInclusion P.isOpenEmbedding_componentZeroLeviInclusion σ hd

end ParabolicPair
end Langlands.RealReductive
