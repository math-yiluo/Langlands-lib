import Langlands.Representation.RealReductive.CayleyFamilyParity
import Langlands.Representation.RealReductive.InducedCharacterFullLeviTrace

/-! # A connected discrete series at a prescribed vector -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
set_option maxHeartbeats 2500000

/-- Changing the Haar normalization preserves a discrete
series with its specified parameter. -/
theorem IsDiscreteSeriesOfParameter.changeHaar {t : LieSubalgebra ℝ R.lieAlgebra}
    {p : t →ₗ[ℝ] ℂ} {σ : HilbertRepresentation.{v,w} G}
    {μ : Measure R.zeroGroup}
    (hp : R.IsDiscreteSeriesOfParameter t p μ σ)
    (ν : Measure R.zeroGroup) [hν : ν.IsHaarMeasure] : R.IsDiscreteSeriesOfParameter t p ν σ := by
  obtain ⟨ht,hl,hr,hμ,hi,hd,η,Θ,hΘ,hf⟩ := hp
  let := hμ
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  refine ⟨ht,hl,hr,hν,hi,⟨hd.1,fun x hx y hy => ?_⟩,η,Θ,hΘ.of_isHaarMeasure σ,hf⟩
  rw [Measure.isMulLeftInvariant_eq_smul ν μ]
  exact (hd.2 x hx y hy).smul_measure_nnreal

local notation "D" => R.identityComponent
local notation "H" => Subgroup.connectedComponentOfOne G

/-- An embedded discrete series on the identity component with prescribed
ambient trace-dual vector. Its compact Cartan and Haar normalization are free. -/
def HasSeriesVector (R : RealReductiveGroup A G) (σ : HilbertRepresentation.{v,w} G) (x : A) : Prop :=
  ∃ (t : LieSubalgebra ℝ R.identityComponent.lieAlgebra) (p : t →ₗ[ℝ] ℂ)
    (μ : Measure R.identityComponent.zeroGroup) (π : HilbertRepresentation.{v,w} H),
    R.identityComponent.IsDiscreteSeriesOfParameter t p μ π ∧
    ((R.identityComponent.corootVector t p : R.identityComponent.lieAlgebra) : A) = x ∧
    ∃ j : π.Space →ₗᵢ[ℂ] σ.Space, ∀ (g : H) y, j (π.action g y) = σ.action g (j y)

variable {σ : HilbertRepresentation.{v,w} G} {x : A} {t : LieSubalgebra ℝ R.lieAlgebra}
  [MeasurableSpace G] {μ : Measure R.zeroGroup} {h₀ : R.zeroGroup = ⊤}

theorem HasConnectedDiscreteSeriesParameter.hasSeriesVector {p : t →ₗ[ℝ] ℂ}
    (hp : R.HasConnectedDiscreteSeriesParameter h₀ μ σ t p) (ht : R.IsCompactCartan t) :
    R.HasSeriesVector σ ((R.corootVector t p : R.lieAlgebra) : A) := by
  obtain ⟨π,hπ,hj⟩ := hp
  refine ⟨_,_,_,π,hπ,?_,hj⟩
  rw [R.corootVector_identityComponentCartanFormEquiv t ht.1]
  rfl

/-- In an abelian compact centralizer the trace-dual vector fixes the
compact Cartan. Recover the connected parameter on that Cartan. -/
theorem HasSeriesVector.exists_connectedParameter [BorelSpace G]
    (hv : R.HasSeriesVector σ x) (hc : (D).HasAbelianCompactCentralizer x)
    (ht : R.IsCompactCartan t) (X : t) (hx : ((X : R.lieAlgebra) : A) = x)
    (h₀ : R.zeroGroup = ⊤) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    ∃ p, R.HasConnectedDiscreteSeriesParameter h₀ μ σ t p ∧ ((R.corootVector t p : R.lieAlgebra) : A) = x := by
  obtain ⟨s,q,ν,π,hπ,hq,hj⟩ := hv
  have eq := hc.cartan_eq hπ.1 (R.isCompactCartan_identityComponentCartanSubalgebra ht)
    _ hq (R.identityComponentCartanEquiv t X) hx
  subst s
  obtain ⟨p,rfl⟩ := (R.identityComponentCartanFormEquiv t).surjective q
  rw [R.corootVector_identityComponentCartanFormEquiv t ht.1] at hq
  let := R.secondCountableTopology
  have hμ := R.isHaarMeasure_componentSliceMeasure h₀ (R.lieSplitComponent_eq_bot_of_isCompactCartan ht) μ
  refine ⟨p,⟨π,?_,hj⟩,hq⟩
  exact hπ.changeHaar (R.componentSliceMeasure h₀ μ)

omit [MeasurableSpace G] in
/-- The last member of the family gives a terminal chart at the original
vector, using its connected discrete-series witness. -/
theorem CorootFamily.hasCayleyDescent_one [ConnectedSpace G] (F : R.CorootFamily 1)
    (P : ParabolicPair R)
    (hP : P.splitPart = (F.h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (hR : R.IsConnectedRealPoints)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hv : F.HasParity P σ)
    (hs : P.zeroLevi.HasSeriesVector σ ((F.X : R.lieAlgebra) : A)) :
    P.HasCayleyDescent σ ((F.X : R.lieAlgebra) : A) 1 := by
  have ht : R.IsCompactCartan ((F.C 0).inverseCayleyCartan F.hh.1) := by
    apply ((F.C 0).isThetaStableCartan_inverseCayleyCartan F.hh).isCompactCartan_iff_inf_pSpace_eq_bot.mpr
    apply Submodule.finrank_eq_zero.mp
    exact Nat.add_right_cancel (((F.C 0).finrank_inverseCayleyCartan_splitPart F.hh).trans F.hd)
  let E : P.RankOneCayleyChart := ⟨F.h,F.hh,F.α 0,F.hr 0,F.C 0,ht,hP⟩
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace P.zeroLevi.zeroGroup := P.zeroLevi.locallyCompactSpace_zeroGroup
  let μ : Measure P.zeroLevi.zeroGroup := Measure.haar
  let : μ.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure P.zeroLevi.zeroGroup).IsHaarMeasure
  have hc := hasAbelianCompactCentralizer_of_real_roots F.hh F.α F.hr F.ho F.X F.hcov
  obtain ⟨Z,hZ⟩ := P.exists_zeroLeviCartanInclusion_eq RealReductive.zeroLeviLieAlgebra F.hh hP F.X F.hx
  have hz : ((Z : P.zeroLevi.lieAlgebra) : A) = ((F.X : R.lieAlgebra) : A) := by
    rw [← P.coe_zeroLeviLieInclusion RealReductive.zeroLeviLieAlgebra]
    exact congrArg (fun W : F.h => ((W : R.lieAlgebra) : A)) hZ
  obtain ⟨p,hp,he⟩ := hs.exists_connectedParameter (hc.zeroLeviIdentityComponent P)
    (P.zeroLeviCartan_isCompactCartan RealReductive.zeroLeviLieAlgebra F.hh hP) Z hz
    P.zeroLevi_zeroGroup_eq_top μ
  rw [← he]
  refine ParabolicPair.HasCayleyDescent.single hR P E σ hd μ p hp ?_
  obtain ⟨c,hc,hv⟩ := hv 0
  rw [show E.C.wallLeviSign E.hh E.ht P E.hQ = c from Subtype.ext hc.symm]
  exact hv

end Langlands.RealReductive.RealReductiveGroup
