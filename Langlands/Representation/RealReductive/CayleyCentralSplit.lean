import Langlands.Representation.RealReductive.CayleyWallDecomposition
import Langlands.Representation.RealReductive.InducedCharacterFullLeviEvaluation
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive

/-! # Removing the central split factor in the wall decomposition -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P S : ParabolicPair R)

/-- The zero Levi realizes every real point of its character-square hull. -/
theorem zeroLevi_range_eq_hull (hR : R.IsConnectedRealPoints) :
    P.zeroLevi.toUnits.range = P.zeroLevi.hull := by
  obtain ⟨d,b,hb,he,_⟩ := P.exists_zeroLevi_hull
  refine le_antisymm P.zeroLevi.range_le fun x hx => ?_
  have h : x ∈ P.zeroLeviHull b := he ▸ (show x ∈ (P.zeroLevi.hull : Set Aˣ) from hx)
  have hr : x ∈ R.hull := h.1
  rw [← hR.1] at hr
  obtain ⟨g,rfl⟩ := hr
  have hg := (((centralizerRealReductive A G R P).2.1.2 d b hb).2.2.2.2.2.2.1 g).mpr h
  exact ⟨⟨g,hg⟩,rfl⟩

/-- For a topologically connected zero Levi the density condition follows
from fullness, since the hull is then connected. -/
theorem zeroLevi_isConnectedRealPoints_of_connectedSpace [ConnectedSpace P.zeroLeviSubgroup]
    (hR : R.IsConnectedRealPoints) : P.zeroLevi.IsConnectedRealPoints := by
  have he := P.zeroLevi_range_eq_hull hR
  have hc : ConnectedSpace P.zeroLevi.hull := by
    rw [← he]
    exact P.zeroLevi.rangeEquiv.toHomeomorph.connectedSpace_iff.mp inferInstance
  refine ⟨he, fun _ _ hp x hx => hp ⟨x,hx⟩ ?_⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact Set.mem_univ _

/-- The split part consists precisely of the split center. -/
def HasCentralSplitPart : Prop := P.splitLiePart.toSubmodule = R.lieSplitComponent

variable {P} in
theorem HasCentralSplitPart.le (h : P.HasCentralSplitPart) : P.splitPart ≤ S.splitPart := by
  intro x hx
  let X : R.lieAlgebra := ⟨x,P.splitPart_le hx⟩
  have hX : X ∈ R.lieSplitComponent := h ▸ P.mem_splitLiePart.mpr hx
  exact S.mem_splitLiePart.mp (S.lieSplitComponent_le_splitLiePart hX)

variable {P} in
theorem HasCentralSplitPart.root_eq_zero (h : P.HasCentralSplitPart) {α : Module.Dual ℝ S.splitPart}
    (hα : S.IsRoot α) (X : P.splitPart) : α (Submodule.inclusion (h.le S) X) = 0 := by
  let H : R.lieAlgebra := ⟨X,P.splitPart_le X.property⟩
  have hH : H ∈ R.lieSplitComponent := h ▸ P.mem_splitLiePart.mpr X.property
  obtain ⟨Y,hY,hy⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  obtain ⟨hy',hv⟩ := S.mem_rootSpace.mp hY
  have hc : (X : A) * Y = Y * X := ((R.mem_lieSplitComponent_iff_commute.mp hH).2 ⟨Y,hy'⟩).eq
  have he := hv (Submodule.inclusion (h.le S) X)
  exact (smul_eq_zero.mp (he.symm.trans (sub_eq_zero.mpr hc))).resolve_right hy

/-- With full Levi, irreducibility already holds on the norm-one subgroup. -/
theorem isIrreducible_normalizedInduction_of_fullLevi (hP : P.leviSubgroup = ⊤)
    (δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (η : P.ComplexDual)
    (hu : δ.IsUnitary) (hi : δ.IsIrreducible) : (P.normalizedInduction δ η).IsIrreducible := by
  let e := P.fullLeviZeroGroupEquiv hP
  let f := P.fullLeviInductionEquiv δ η hP hu
  let π := (P.normalizedInduction δ η).comap R.zeroGroup.subtype continuous_subtype_val
  have hi' : (δ.comapEquiv e).IsIrreducible :=
    (δ.isIrreducible_comap_iff e.toMonoidHom e.continuous e.surjective).mpr hi
  have hirr : π.IsIrreducible := by
    refine HilbertRepresentation.IsIrreducible.of_linearIsometryEquiv f ?_ hi'
    intro g x
    apply f.symm.injective
    exact (f.symm_apply_apply _).trans ((congrArg (δ.action (e g))
      (f.symm_apply_apply x).symm).trans (P.fullLeviInductionEquiv_symm_action δ η hP hu g (f x)).symm)
  exact ⟨hirr.1, fun V hV hv => hirr.2 V hV (fun g => hv g)⟩

/-- Discrete series induction from the central split part is irreducible
for every imaginary exponent. -/
theorem hasCayleyDecomposition_of_centralSplitPart (h : P.HasCentralSplitPart)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (hR : R.IsConnectedRealPoints) (hc : P.IsCuspidal)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hu : σ.IsUnitary) (hν : ∀ H, (ν H).re = 0) :
    P.HasCayleyDecomposition σ ν := by
  have hP := P.leviSubgroup_eq_top_of_splitLiePart_eq (connectedRealPointsInnerType _ _ R hR) h
  exact P.hasCayleyDecomposition_of_irreducible σ ν hR hc hd hu hν
    (P.isIrreducible_normalizedInduction_of_fullLevi hP σ ν hu hd.1)

variable (h : P.HasCentralSplitPart) (σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup)
  (ν : S.ComplexDual)

set_option maxHeartbeats 1200000 in
/-- When only the central split factor remains, every fine inner summand
induces irreducibly. No numerical commutant estimate is needed. -/
theorem hasCayleyDecomposition_of_centralSplitLimits (hR : R.IsConnectedRealPoints)
    (hc : P.IsCuspidal) (hu : σ.IsUnitary) (hν : ∀ H, (ν H).re = 0)
    {ι : Type i} [Fintype ι] (δ : ι → HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
    (hs : ((P.zeroLeviParabolic S (h.le S)).normalizedInduction
      (P.zeroLeviParabolicCoefficient S (h.le S) σ)
      (P.zeroLeviParabolicInnerParameter S (h.le S) ν)).IsOrthogonalSumOf δ)
    (hf : ∀ a, P.zeroLevi.IsFineLimit (δ a) ∧ (δ a).IsUnitary) :
    S.HasCayleyDecomposition σ ν := by
  have hI := connectedRealPointsInnerType _ _ R hR
  have hP := P.leviSubgroup_eq_top_of_splitLiePart_eq hI h
  have hπ := S.isUnitary_normalizedInduction σ ν hI hu hν
  let η := P.zeroLeviParabolicOuterParameter S (h.le S) ν
  refine S.hasCayleyDecomposition_of_fine σ ν hR hπ (fun _ => P) δ (fun _ => η) ?_
    (fun a => ⟨⟨hc,.inr ⟨(hf a).1.1,(hf a).2⟩⟩, .inr (hf a).1⟩)
    (fun _ H => hν (Submodule.inclusion (h.le S) H))
  let ρ := (P.zeroLeviParabolic S (h.le S)).normalizedInduction
    (P.zeroLeviParabolicCoefficient S (h.le S) σ) (P.zeroLeviParabolicInnerParameter S (h.le S) ν)
  obtain ⟨j,hj,ho,hsum⟩ := hs
  obtain ⟨J,hJ,horth,hsurj⟩ := P.normalizedInduction_orthogonalSum (σ := ρ) η δ j
    (fun a => (hj a).2) ho hsum
  obtain ⟨e,he⟩ := P.exists_zeroLeviParabolicInductionEquivalence S (h.le S) σ ν
    (fun _ hα => (h.root_eq_zero S hα.1 P.regularElement).ge)
  refine ⟨fun a => e.symm.toLinearIsometry.comp (J a), fun a =>
    ⟨P.isIrreducible_normalizedInduction_of_fullLevi hP (δ a) η (hf a).2 (hj a).1, ?_⟩,
    fun a b hab x y => (e.symm.inner_map_map _ _).trans (horth a b hab x y), fun z => ?_⟩
  · intro g x
    apply e.injective
    change e (e.symm (J a _)) = e ((S.normalizedInduction σ ν).action g (e.symm (J a x)))
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
    exact hJ a g x
  · obtain ⟨x,hx⟩ := hsurj (e z)
    refine ⟨x, ?_⟩
    change (∑ a, e.symm (J a (x a))) = z
    change (∑ a, J a (x a)) = e z at hx
    rw [← map_sum e.symm, hx, e.symm_apply_apply]

set_option maxHeartbeats 1000000 in
/-- The inner exponent vanishes for an exponent supported on the central
split factor. A prescribed single wall then suffices on the connected zero Levi. -/
theorem hasCayleyDecomposition_of_centralSplitWall [ConnectedSpace P.zeroLeviSubgroup]
    (hR : R.IsConnectedRealPoints) (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hu : σ.IsUnitary) (hν : ∀ H, (ν H).re = 0)
    (hz : P.zeroLeviParabolicInnerParameter S (h.le S) ν = 0)
    (hw : (P.zeroLeviParabolic S (h.le S)).HasOnePairWallSeries
      (P.zeroLeviParabolicCoefficient S (h.le S) σ)) : S.HasCayleyDecomposition σ ν := by
  have hδ := P.zeroLeviParabolicCoefficient_discreteSeries S (h.le S) σ hd
  obtain ⟨ht,τ,hsum,hτ⟩ := HasOnePairWallSeries.exists_fine_limits.{u,v,w,w} _ _ hw
    (P.zeroLevi_isConnectedRealPoints_of_connectedSpace hR) hδ
  refine P.hasCayleyDecomposition_of_centralSplitLimits S h σ ν hR
    (P.isCuspidal_of_hasCompactCartan ht) hu hν τ ?_ hτ
  rw [hz]
  exact hsum

end Langlands.RealReductive.ParabolicPair
