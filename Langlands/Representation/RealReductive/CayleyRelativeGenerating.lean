import Langlands.Representation.RealReductive.CayleyGeneratingFamily
import Langlands.Representation.RealReductive.CayleyRelativeDescent
import Langlands.Representation.RealReductive.CayleySeriesCartan

/-! # A generating component family from a relative family -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair.RelativeCorootFamily
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
open private central_action_of_eigenvector from
  Langlands.Representation.RealReductive.CayleyWallConstituent
open private unitary_of_zeroLevi_discreteSeries from
  Langlands.Representation.RealReductive.ComponentInductionSum
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ} {S : ParabolicPair R}
  (F : S.RelativeCorootFamily n) (σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup)
  (ν : S.ComplexDual) (P : ParabolicPair R) (hp : S.IsCorootCoarsening F.hS F.α P)
set_option maxHeartbeats 3200000

/-- The adjoint action fixes the common kernel on the initial Cartan and
reverses precisely the indicated compact direction. -/
def IsSingleFlip (i : Fin n) (g : G) : Prop :=
  (∀ Z : F.h, (∀ j, (F.α j Z).re = 0) → R.ad g ((Z : R.lieAlgebra) : A) = (Z : R.lieAlgebra)) ∧
  ∀ j, R.ad g ((F.C j).compactDirection : A) =
    if j = i then -((F.C j).compactDirection : A) else ((F.C j).compactDirection : A)

/-- The split part removed by the projection is fixed pointwise by the Levi. -/
theorem innerFamily_isSingleFlip_iff (i : Fin n) (g : P.zeroLeviSubgroup) :
    (F.innerFamily P hp).IsSingleFlip P.zeroLevi i g ↔ F.IsSingleFlip i g := by
  refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨fun Z hZ => h.1 (P.partialLeviCartanInclusion F.h Z) hZ,h.2⟩⟩
  intro Y hY
  let Z := P.partialLeviProjection F.hh (hp.1.trans F.hS.le) Y
  let W := P.partialLeviCartanInclusion F.h Z
  have hb : (((Y - W : F.h) : R.lieAlgebra) : A) ∈ P.splitPart := by
    let y := ((Y : R.lieAlgebra) : A)
    change y - (y - P.splitProj y) ∈ P.splitPart
    rw [sub_sub_cancel]
    exact P.splitProj_mem _
  have hz (j) : (F.α j W).re = 0 := by
    have e := hp.vanishes j (Y - W) hb
    rw [map_sub,Complex.sub_re,hY] at e
    exact (sub_eq_zero.mp e).symm
  have hw : R.ad (g : G) ((W : R.lieAlgebra) : A) = (W : R.lieAlgebra) := h.1 Z hz
  have he := P.zeroLeviSubgroup_le_leviSubgroup g.property _ hb
  change R.ad (g : G) (((Y : R.lieAlgebra) : A) - ((W : R.lieAlgebra) : A)) =
    ((Y : R.lieAlgebra) : A) - ((W : R.lieAlgebra) : A) at he
  rw [map_sub, hw] at he
  exact (sub_left_inj).mp he

local notation "B" => P.zeroLeviParabolic S (And.left hp)
local notation "ρ" => P.zeroLeviParabolicCoefficient S (And.left hp) σ

/-- A relative parity eigenvalue in an irreducible coefficient restricts
with the same scalar to every component constituent. -/
theorem innerFamily_hasParity_of_constituent (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hv : F.HasRelativeParity σ)
    {τ : HilbertRepresentation.{v,w} (P.zeroLeviParabolic S hp.1).componentPair.zeroLeviSubgroup}
    (ht : (B).IsComponentConstituent ρ τ) :
    (F.innerFamily P hp).HasParity (B).componentPair τ := by
  have hu := unitary_of_zeroLevi_discreteSeries S σ hd
  intro i
  let s := ((F.innerFamily P hp).C i).corootSign
  obtain ⟨c,hc,he⟩ := hv i
  let e := P.zeroLeviParabolicCoefficientEquiv S hp.1
  have hs : ((s : P.zeroLeviSubgroup) : G) = (c : G) :=
    (F.innerFamily_corootSign P hp i).trans hc.symm
  have hm : s ∈ (B).componentPair.zeroLeviSubgroup := by
    apply ((B).componentPair_zeroLevi s).mpr
    rw [show (s : P.zeroLeviSubgroup) = (e.symm c : P.zeroLeviSubgroup) from Subtype.ext hs]
    exact (e.symm c).property
  let d : (B).componentPair.zeroLeviSubgroup := ⟨s,hm⟩
  have hc' : P.innerComponentZeroLeviInclusion S hp.1 d = c := Subtype.ext hs
  obtain ⟨j,hj⟩ := ht.2
  let : Nontrivial τ.Space := ht.1.1
  obtain ⟨z,hz⟩ := exists_ne (0 : τ.Space)
  refine ⟨d,rfl,z,hz,?_⟩
  apply j.injective
  rw [hj, map_smul, F.innerFamily_corootParitySign P hp]
  change σ.action (P.innerComponentZeroLeviInclusion S hp.1 d) (j z) = _
  rw [hc']
  exact central_action_of_eigenvector σ hd.1 hu ((F.C i).corootSign_central S F.hS hc) he (j z)

theorem hasGeneratingCorootFamily (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hv : F.HasRelativeParity σ) (hx : S.zeroLevi.HasSeriesVector σ ((F.X : R.lieAlgebra) : A))
    (hf : ∀ i g, ¬ F.IsSingleFlip i g) : (B).HasGeneratingCorootFamily ρ n := by
  have hu := unitary_of_zeroLevi_discreteSeries S σ hd
  obtain ⟨τ,ht,hdτ,_,hxτ⟩ := P.exists_componentConstituent_hasSeriesVector S hp.1 σ hd hu hx
  refine ⟨τ,ht,hdτ,F.innerFamily P hp,⟨F.innerFamily_splitPart P hp,
    F.innerFamily_hasParity_of_constituent σ P hp hd hv ht,?_⟩,
    fun i g h => hf i g ((F.innerFamily_isSingleFlip_iff P hp i g).mp h)⟩
  rw [F.innerFamily_X P hp]
  exact hxτ

variable (F : S.RelativeCorootFamily (n+1))
/-- Apply the generating family criterion with parity and reflection tests
on the initial Cartan. The inner zero Levi can be disconnected. -/
theorem hasCayleyDecomposition_of_coarsening (hP : S.IsCorootCoarsening F.hS F.α P)
    (hR : R.IsConnectedRealPoints)
    (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ) (hν : ∀ X, (ν X).re = 0)
    (hv : F.HasRelativeParity σ) (hx : S.zeroLevi.HasSeriesVector σ ((F.X : R.lieAlgebra) : A))
    (hn : ∀ i, ν ((F.C i).corootInSplitPart S F.hS) = 0)
    (hf : ∀ i g, ¬ F.IsSingleFlip i g)
    (hb : P.leviSubgroup = ⊤ ∨ (Module.finrank ℂ (S.normalizedInduction σ ν).commutant - 1) *
      (Subgroup.connectedComponentOfOne P.zeroLeviSubgroup).index < 2 ^ (n+1)) :
    S.HasCayleyDecomposition σ ν :=
  P.hasCayleyDecomposition_of_zeroLeviGeneratingCorootFamily S hP.1 σ ν hR F.isCuspidal hd hν
    (hP.innerParameter_eq_zero F.C ν hn) (F.hasGeneratingCorootFamily σ P hP hd hv hx hf) hb

end Langlands.RealReductive.ParabolicPair.RelativeCorootFamily
