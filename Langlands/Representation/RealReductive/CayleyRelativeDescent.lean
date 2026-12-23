import Langlands.Representation.RealReductive.CayleyRelativeFamily
import Langlands.Representation.RealReductive.CayleyComponentFamily

/-! # Parity, parameters and induction for a relative coroot family -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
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

namespace RelativeCorootFamily
variable {S : ParabolicPair R} (F : S.RelativeCorootFamily n)
  (σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual)

/-- Each coroot sign has the relative parity scalar as an eigenvalue. -/
def HasRelativeParity : Prop :=
  ∀ i, ∃ c : S.zeroLeviSubgroup, (c : G) = (F.C i).corootSign ∧
    ∃ z : σ.Space, z ≠ 0 ∧ σ.action c z = F.relativeParitySign i • z

include F in
theorem isCuspidal : S.IsCuspidal :=
  S.isCuspidal_of_hasCompactCartan ⟨_, S.zeroLeviCartan_isCompactCartan
    RealReductive.zeroLeviLieAlgebra F.hh F.hS⟩

variable (P : ParabolicPair R) (hp : S.IsCorootCoarsening F.hS F.α P)
local notation "B" => P.zeroLeviParabolic S (And.left hp)
local notation "ρ" => P.zeroLeviParabolicCoefficient S (And.left hp) σ

theorem innerFamily_hasParity (hv : F.HasRelativeParity σ) :
    (F.innerFamily P hp).HasParity (B).componentPair ((B).componentCoefficient ρ) := by
  intro i
  let s := ((F.innerFamily P hp).C i).corootSign
  obtain ⟨c,hc,z,hz,he⟩ := hv i
  let e := P.zeroLeviParabolicCoefficientEquiv S hp.1
  have hs : ((s : P.zeroLeviSubgroup) : G) = (c : G) :=
    (F.innerFamily_corootSign P hp i).trans hc.symm
  have hm : s ∈ (B).componentPair.zeroLeviSubgroup := by
    apply ((B).componentPair_zeroLevi s).mpr
    rw [show (s : P.zeroLeviSubgroup) = (e.symm c : P.zeroLeviSubgroup) from Subtype.ext hs]
    exact (e.symm c).property
  let d : (B).componentPair.zeroLeviSubgroup := ⟨s,hm⟩
  have hd : P.innerComponentZeroLeviInclusion S hp.1 d = c := Subtype.ext hs
  refine ⟨d,rfl,z,hz,?_⟩
  rw [F.innerFamily_corootParitySign P hp]
  change σ.action (P.innerComponentZeroLeviInclusion S hp.1 d) z = _
  rw [hd, he]

theorem innerFamily_hasSeriesVector
    (hx : S.zeroLevi.HasSeriesVector σ ((F.X : R.lieAlgebra) : A)) :
    (B).componentPair.zeroLevi.HasSeriesVector ((B).componentCoefficient ρ)
      (((F.innerFamily P hp).X : P.zeroLevi.identityComponent.lieAlgebra) : A) := by
  rw [F.innerFamily_X P hp]
  have he : S.zeroLevi.dagger = (B).componentPair.zeroLevi.dagger := by
    rw [S.zeroLevi_dagger,(B).componentPair.zeroLevi_dagger]
    exact P.zeroLevi_dagger.symm
  exact hx.pullbackAlong (B).componentPair.zeroLevi (P.innerComponentZeroLeviInclusion S hp.1)
    (P.isOpenEmbedding_innerComponentZeroLeviInclusion S hp.1) (fun _ => rfl) he

/-- The tests in the initial coefficient give a reducing family in the
component pair of the inner parabolic. -/
theorem hasReducingFamily (hv : F.HasRelativeParity σ)
    (hx : S.zeroLevi.HasSeriesVector σ ((F.X : R.lieAlgebra) : A))
    (hn : ∀ i, ν ((F.C i).corootInSplitPart S F.hS) = 0)
    (hc : (F.innerFamily P hp).HasConnectedCentralizers) :
    (B).componentPair.HasReducingFamily ((B).componentCoefficient ρ)
      (P.zeroLeviParabolicInnerParameter S hp.1 ν) n :=
  ⟨hp.innerParameter_eq_zero F.C ν hn, F.innerFamily P hp, F.innerFamily_splitPart P hp, hc,
    F.innerFamily_hasParity σ P hp hv, F.innerFamily_hasSeriesVector σ P hp hx⟩

variable (F : S.RelativeCorootFamily (n+1)) (hp : S.IsCorootCoarsening F.hS F.α P)

/-- Descend along the relative family in a coarser connected zero Levi,
then induce the resulting fine sum back to the original group. -/
theorem hasFineInductionSum_of_coarsening [ConnectedSpace P.zeroLeviSubgroup]
    (hR : R.IsConnectedRealPoints) (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hν : ∀ X, (ν X).re = 0) (hv : F.HasRelativeParity σ)
    (hx : S.zeroLevi.HasSeriesVector σ ((F.X : R.lieAlgebra) : A))
    (hn : ∀ i, ν ((F.C i).corootInSplitPart S F.hS) = 0)
    (hc : (F.innerFamily P hp).HasConnectedCentralizers)
    (hb : P.leviSubgroup = ⊤ ∨ Module.finrank ℂ (S.normalizedInduction σ ν).commutant ≤ 2 ^ (n+1)) :
    S.HasFineInductionSum σ ν (2 ^ (n+1)) :=
  P.hasFineInductionSum_of_zeroLeviComponentFamily S hp.1 σ ν hR F.isCuspidal
    (hp.cuspidal_and_finrank F.C F.hh F.hr F.ho).1 hd hν
    (F.hasReducingFamily σ ν P hp hv hx hn hc) hb

end RelativeCorootFamily
end Langlands.RealReductive.ParabolicPair
