import Langlands.Representation.RealReductive.CayleyCorootCoverage
import Langlands.Representation.RealReductive.CayleyRelativeCentralizer

/-! # Cartans and regular vectors for relative coroot induction -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ}
set_option maxHeartbeats 2400000

variable (S : ParabolicPair R) (σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup)

/-- A Cartan for the inducing pair and a compact parameter vector for the
coefficient which is regular on roots trivial on the split part. -/
structure SeriesCartan where
  h : LieSubalgebra ℝ R.lieAlgebra
  hh : R.IsThetaStableCartan h
  hS : S.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype
  X : h
  hx : (X : R.lieAlgebra) ∈ R.realKAlgebra
  hs : S.zeroLevi.HasSeriesVector σ ((X : R.lieAlgebra) : A)
  hreg : ∀ γ, R.IsCartanRoot h γ →
    (∀ Z : h, ((Z : R.lieAlgebra) : A) ∈ S.splitPart → γ Z = 0) → γ X ≠ 0

section OnCartan
variable {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsThetaStableCartan h)
  (hS : S.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
local notation "B" => S.zeroLeviCartan RealReductive.zeroLeviLieAlgebra h
local notation "ι" => S.zeroLeviCartanInclusion RealReductive.zeroLeviLieAlgebra hh hS

include hh hS in
theorem isImaginaryCartanRoot_of_split_vanishing {γ : h →ₗ[ℝ] ℂ}
    (hg : R.IsCartanRoot h γ) (hz : ∀ Z : h, ((Z : R.lieAlgebra) : A) ∈ S.splitPart → γ Z = 0) :
    R.IsImaginaryCartanRoot h γ := by
  refine ⟨hg,fun Y => ?_⟩
  obtain ⟨K,H,hK,hH,rfl⟩ := exists_cartan_compact_add_split hh Y
  rw [map_add,hz H (hS.ge ⟨H,⟨H.property,hH⟩,rfl⟩),add_zero]
  exact cartanRoot_re_eq_zero_of_mem_realKAlgebra hh hg K hK

include hh hS in
/-- On any Cartan with the given split part the inducing discrete series
supplies a vector regular on the original Levi roots. -/
theorem exists_regular_seriesVector (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ) :
    ∃ X : h, (X : R.lieAlgebra) ∈ R.realKAlgebra ∧
      S.zeroLevi.HasSeriesVector σ ((X : R.lieAlgebra) : A) ∧
      ∀ γ, R.IsCartanRoot h γ → (∀ Z : h, ((Z : R.lieAlgebra) : A) ∈ S.splitPart → γ Z = 0) →
        γ X ≠ 0 := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace S.zeroLevi.zeroGroup := S.zeroLevi.locallyCompactSpace_zeroGroup
  let μ : Measure S.zeroLevi.zeroGroup := Measure.haar
  let : μ.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure S.zeroLevi.zeroGroup).IsHaarMeasure
  have ht := S.zeroLeviCartan_isCompactCartan RealReductive.zeroLeviLieAlgebra hh hS
  obtain ⟨p,hp⟩ := S.zeroLevi.exists_connectedDiscreteSeriesParameter S.zeroLevi_zeroGroup_eq_top μ ht hd
  have hr := S.zeroLevi.isRegularParameter_of_connectedDiscreteSeriesParameter
    S.zeroLevi_zeroGroup_eq_top μ ht hp
  let Y := S.zeroLevi.corootVector B p
  have he : ((ι Y : R.lieAlgebra) : A) = ((Y : S.zeroLevi.lieAlgebra) : A) :=
    S.coe_zeroLeviLieInclusion RealReductive.zeroLeviLieAlgebra Y
  refine ⟨ι Y, ?_, ?_, ?_⟩
  · apply R.mem_realKAlgebra.mpr
    rw [he, ← S.zeroLevi_dagger]
    exact S.zeroLevi.mem_realKAlgebra.mp (ht.2 Y.property)
  · rw [he]
    exact hp.hasSeriesVector ht
  intro γ hg hz hzero
  apply hr (γ.comp ι) (S.isCartanRoot_restriction RealReductive.zeroLeviLieAlgebra hh hS
    (S.isImaginaryCartanRoot_of_split_vanishing hh hS hg hz))
  rw [S.zeroLevi.rootPairing_eq_im_apply_corootVector B ht.1, LinearMap.comp_apply, hzero,
    Complex.zero_im]
end OnCartan

theorem nonempty_seriesCartan (hc : S.IsCuspidal) (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ) :
    Nonempty (S.SeriesCartan σ) := by
  obtain ⟨h,hh,hS⟩ := S.exists_thetaStableCartan_splitPart hc
  obtain ⟨X,hx,hs,hr⟩ := S.exists_regular_seriesVector σ hh hS hd
  exact ⟨h,hh,hS,X,hx,hs,hr⟩

/-- The square of the real reflection lift belongs to the inducing group
in arbitrary split rank. -/
def realCorootSign {h : LieSubalgebra ℝ R.lieAlgebra}
    (hS : S.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    {α : h →ₗ[ℝ] ℂ} (C : R.RealCartanRootTriple h α) : S.zeroLeviSubgroup := by
  refine ⟨C.corootSign,S.mem_zeroLeviSubgroup_of_mem_inducing
    (R.maximalCompact.pow_mem C.reflectionRepresentative_mem_maximalCompact 2)
    (S.leviSubgroup_le_inducingSubgroup ?_)⟩
  intro X hX
  let Z := S.splitInCartan hS ⟨X,hX⟩
  have he (Y : h) : R.adjoint C.reflectionRepresentative (Y : R.lieAlgebra) =
      (C.realCartanReflection Y : R.lieAlgebra) := C.adjoint_reflectionRepresentative Y
  have hz : R.adjoint C.corootSign (Z : R.lieAlgebra) = (Z : R.lieAlgebra) := by
    rw [RealCartanRootTriple.corootSign,sq,map_mul,LinearEquiv.mul_apply,he,he,
      C.realCartanReflection_involutive Z]
  exact (R.ad_apply C.corootSign X).trans
    ((R.coe_adjoint_apply C.corootSign Z).symm.trans (congrArg Subtype.val hz))

theorem realCorootSign_central {h : LieSubalgebra ℝ R.lieAlgebra}
    (hS : S.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    {α : h →ₗ[ℝ] ℂ} (C : R.RealCartanRootTriple h α) :
    S.realCorootSign hS C ∈ Subgroup.center S.zeroLeviSubgroup :=
  C.corootSign_central S hS rfl

namespace SeriesCartan
variable {S σ} (T : S.SeriesCartan σ) (α : Fin n → T.h →ₗ[ℝ] ℂ)
  (C : ∀ i, R.RealCartanRootTriple T.h (α i)) (hr : ∀ i, R.IsRealCartanRoot T.h (α i))
  (ho : Pairwise fun i j => R.AreStronglyOrthogonalCartanRoots T.h (α i) (α j))
  (hneg : ∀ i, ∀ γ ∈ (C i).negativeCorootRoots, S.VanishesOnSplitKernel α γ → γ T.X ≠ 0)

/-- Only the relative negative counts need to be tested for singular roots. -/
def relativeFamily : S.RelativeCorootFamily n :=
  S.relativeCorootFamilyOfNegativeTests T.hh T.hS α C hr ho T.X T.hx T.hreg hneg

variable (α : Fin (n+1) → T.h →ₗ[ℝ] ℂ) (C : ∀ i, R.RealCartanRootTriple T.h (α i))
  (hr : ∀ i, R.IsRealCartanRoot T.h (α i))
  (ho : Pairwise fun i j => R.AreStronglyOrthogonalCartanRoots T.h (α i) (α j))
  (hneg : ∀ i, ∀ γ ∈ (C i).negativeCorootRoots, S.VanishesOnSplitKernel α γ → γ T.X ≠ 0)
  (ν : S.ComplexDual)
local notation "F" => T.relativeFamily α C hr ho hneg

/-- The fine sum criterion expressed on the Cartan of the coefficient. -/
theorem hasFineInductionSum (hR : R.IsConnectedRealPoints)
    (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ) (hν : ∀ X, (ν X).re = 0)
    (hv : ∀ i, ∃ z : σ.Space, z ≠ 0 ∧ σ.action (S.realCorootSign T.hS (C i)) z =
      (F).relativeParitySign i • z)
    (hn : ∀ i, ν ((C i).corootInSplitPart S T.hS) = 0) (hc : (F).HasConnectedCentralizers)
    (hb : (F).prefixCentralizer 0 = Set.univ ∨
      Module.finrank ℂ (S.normalizedInduction σ ν).commutant ≤ 2 ^ (n+1)) :
    S.HasFineInductionSum σ ν (2 ^ (n+1)) :=
  (F).hasFineInductionSum σ ν hR hd hν (fun i => ⟨_,rfl,hv i⟩) T.hs hn hc hb

end SeriesCartan
end Langlands.RealReductive.ParabolicPair
