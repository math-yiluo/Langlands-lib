import Langlands.Stabilization.Ordinary.Spectral.UnitaryHeights
import Langlands.Stabilization.Local.Weighted.TwistedHeight
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.Representation.Plancherel.SplitComponentLatticeBridge

/-! # Central representatives of multiples of local heights -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 900000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Plancherel Langlands.HarmonicAnalysis
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Schwartz
open Langlands.Stabilization.Geometric
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral

universe u v w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (M : GroupScheme (Spec (CommRingCat.of F)))

/-- A common positive power moves every rational valuation into the image
of the centre of the group of rational points. -/
theorem central_valuation_power (hM : IsConnectedReductive M) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ g : rationalPoints M, ∃ z : Subgroup.center (rationalPoints M),
      rationalValuationImageProjection M z.val = rationalValuationImageProjection M g ^ n := by
  let := hM.isAffineHom
  let : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  let := hM.smooth
  obtain ⟨A, i, hi⟩ := exists_isSplitComponent M
  have hinj := characterRestrict_injective_of_centralSplitTorusCharacter
    centralSplitTorusCharacter hM hi
  have := hi.finiteIndex_range_characterRestrict hM
  refine ⟨(characterRestrict i).range.index, AddSubgroup.FiniteIndex.index_ne_zero, ?_⟩
  intro g
  obtain ⟨t, ht⟩ := RenardCartan.pow_index_mem_splitValuationImage i hi.1.1.1 hinj
    ((rationalCharacterValuation M).rangeRestrict g)
  exact ⟨⟨rationalPoints.map i t, hi.1.2.map_mem_center t⟩, ht⟩

variable [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {B : Type*} [AddCommGroup B]

/-- A local height in additive coordinates on the actual valuation image.
The coordinate map can also pass to a quotient of the height lattice. -/
def valuationChart (L : Additive (rationalDiscreteValuationImage M) →+ B) (o : B) :
    HeightChart (rationalPoints M) B where
  linear := L.comp (rationalValuationImageProjection M).toAdditive
  origin := o
  loc := (isLocallyConstant_rationalValuationImageProjection M).comp (fun x => L (.ofMul x))

theorem valuationChart_central (hM : IsConnectedReductive M)
    (L : Additive (rationalDiscreteValuationImage M) →+ B) (o : B) (g : rationalPoints M) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ z : Subgroup.center (rationalPoints M),
      (valuationChart M L o).linear (Additive.ofMul z.val) =
        n • (valuationChart M L o).linear (Additive.ofMul g) := by
  obtain ⟨n, hn, h⟩ := central_valuation_power M hM
  obtain ⟨z, hz⟩ := h g
  refine ⟨n, hn, z, ?_⟩
  change L (Additive.ofMul (rationalValuationImageProjection M z.val)) =
    n • L (Additive.ofMul (rationalValuationImageProjection M g))
  rw [hz, ofMul_pow, map_nsmul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : AddSubgroup E} (L : Additive (rationalDiscreteValuationImage M) →+ Λ) (o : Λ)
  {J Y : Type*} [TopologicalSpace Y] {p : J → Y} (O : OrbitalChart (valuationChart M L o) J)
  {Ind : ∀ c : Y, Set (geometricAt O.compact (classFilter p c))}
  {temp : Set (O.compact.Q →ₗ[ℂ] ℂ)} {h : Y → Λ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  (dg : Measure (rationalPoints M)) [dg.IsHaarMeasure]
  (π : Representation ℂ (rationalPoints M) V) (hπ : IsAdmissible π)

/-- The central height condition in `rapid_unitary` follows from reductivity
for valuation coordinates, including quotients and changes of origin. -/
theorem rapid_rational_unitary (hM : IsConnectedReductive M)
    (hi : π.IsIrreducible) (hu : IsUnitarizable π)
    (hexp : Character.distribution dg π hπ ∈
      Submodule.span ℂ (virtualFamily.{v,w} (p := p) O Ind temp))
    (hl : IsLocallyConstant h) (hh : ∀ i, O.ht i = h (p i))
    (φ : (valuationChart M L o).ac) (hx : IsCuspidalOn O h Ind (O.almost.classOf φ))
    (hs : IsSchwartzClass O temp (O.almost.classOf φ)) :
    Rapid (L := Λ.toIntSubmodule)
      (heightCoefficient (valuationChart M L o) (Character.distribution dg π hπ) φ) :=
  rapid_unitary O dg π hπ hi hu (valuationChart_central M hM L o) hexp hl hh φ hx hs

end Langlands.Stabilization.Ordinary.Spectral
