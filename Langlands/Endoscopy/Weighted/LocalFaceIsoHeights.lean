import Langlands.Endoscopy.Weighted.LocalFaceIso

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLieFamily

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration
open Nonstandard SimultaneousTransfer RationalLie LeviDescentActual
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup affine_cell affine_cell_source finiteType_cell
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
    {D : BasedDatum} {D' : BasedDatum} {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {ρ' : Γ →* D'.datum.Aut} {S' : Set D'.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    {C' : LocalLevi π ρ' S'} {e' : V ≃ₗ[ℝ] RealCocharacters D'}
    (U : LocalLieFamily C e) (h : C.Integral) (ν : cocharacterLattice C.P.torus)
    (hs : S ⊆ (C.direction ν).zeros) (b : RegularParameter π ρ S)
    (U' : LocalLieFamily C' e') (b' : RegularParameter π ρ' S')

local notation "λ₀" => C.modelVector h ν
local notation "L₀" => C.B.cellLevi (λ₀)
local notation "ι₀" => C.B.cellLeviHom (λ₀)

namespace FaceIso
variable {U h ν hs b U' b'} (T : U.FaceIso h ν hs b U' b')

/-- The smaller group's inclusion in the ambient group on rational points. -/
def inclusion : rationalPoints C'.G →* rationalPoints C.G :=
  (rationalPoints.map (ι₀)).comp (rationalPoints.map T.iso.inv)

theorem inclusion_map (g : rationalPoints (L₀)) :
    T.inclusion (rationalPoints.map T.iso.hom g) = rationalPoints.map (ι₀) g :=
  congrArg (rationalPoints.map (ι₀)) ((cellPointsEquiv T.iso).symm_apply_apply g)

theorem inclusion_integral {k : rationalPoints C'.G} (hk : k ∈ C'.B.integralPoints) :
    T.inclusion k ∈ C.B.integralPoints := by
  change rationalPoints.map T.iso.inv k ∈ rationalPoints.map (ι₀) ⁻¹' C.B.integralPoints
  rw [← T.unit, Set.mem_preimage]
  change (cellPointsEquiv T.iso) ((cellPointsEquiv T.iso).symm k) ∈ C'.B.integralPoints
  rwa [(cellPointsEquiv T.iso).apply_symm_apply]

/-- The restrictions of the unipotent radicals of refining parabolics
are exactly the unipotent radicals for the given Levi in the smaller group. -/
def Radicals : Prop :=
  Set.range (fun a : C.refinements ν =>
    (C.radical (C.chartVector a.val)).comap T.inclusion) =
  Set.range (fun a => C'.radical (C'.chartVector a))

variable (i : rationalPoints C'.M →* rationalPoints C.M)

/-- Compatibility on the base Levi only, before choosing any Iwasawa factors. -/
structure Base : Prop where
  commutes : ∀ m, T.inclusion (rationalPoints.map C'.i m) = rationalPoints.map C.i (i m)
  valuation : ∀ m,
    (LeviHeight.lift C.P C.L ρ e U.height (-valuationHeight C.M (i m))).val =
    (LeviHeight.lift C'.P C'.L ρ' e' U'.height (-valuationHeight C'.M m)).val

variable {T i}

/-- One Iwasawa factorization in the smaller group computes both heights. -/
theorem Base.chart_height (hi : T.Base i) (g : rationalPoints C'.G)
    (a : C.refinements ν) (a' : Fin (C'.parabolics.n + 1))
    (ha : C'.radical (C'.chartVector a') ≤
      (C.radical (C.chartVector a.val)).comap T.inclusion) :
    (LeviHeight.lift C.P C.L ρ e U.height
      (-(C.parabolics.chart a.val).height (T.inclusion g))).val =
    (LeviHeight.lift C'.P C'.L ρ' e' U'.height
      (-(C'.parabolics.chart a').height g)).val := by
  obtain ⟨m, n, hn, k, hk, rfl⟩ := C'.chart_factor a' g
  have hn' : T.inclusion n ∈ C.radical (C.chartVector a.val) := ha hn
  rw [map_mul, map_mul, hi.commutes,
    LocalParabolic.height_mul_of_mem_integralPoints _ _ (T.inclusion_integral hk),
    LocalParabolic.height_mul_of_mem_integralPoints _ _ hk,
    LocalParabolic.height_mul, LocalParabolic.height_mul,
    C.height_radical a.val hn', C'.height_radical a' hn, add_zero, add_zero]
  exact hi.valuation m

theorem Base.heights (hi : T.Base i) (hr : T.Radicals) : T.Heights := by
  intro g
  unfold Radicals at hr
  simp only [← T.inclusion_map g]
  apply Set.Subset.antisymm
  · rintro _ ⟨a, rfl⟩
    obtain ⟨a', ha⟩ := hr.le (Set.mem_range_self a)
    exact ⟨a', (hi.chart_height _ a a' ha.le).symm⟩
  · rintro _ ⟨a', rfl⟩
    obtain ⟨a, ha⟩ := hr.ge (Set.mem_range_self a')
    exact ⟨a, hi.chart_height _ a a' ha.ge⟩

end FaceIso
end Langlands.Endoscopy.Weighted.LocalLieFamily
