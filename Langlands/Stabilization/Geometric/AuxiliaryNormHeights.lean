import Langlands.Stabilization.Geometric.AuxiliaryRealHeight
import Langlands.Stabilization.Geometric.AuxiliaryHeightLift

/-! # Norm characters and supported supplementary tests at a relative place -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local Local.Weighted Ordinary.Local
open Langlands.Global Langlands.Global.AdelicGroupPoints Endoscopy.Global
open AuxiliaryHeight Ordinary.Spectral Plancherel
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] SourceCentre.testGroup twistedPointTotallyDisconnected

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

theorem AuxiliaryHeight.projectedValuation_surjective (Y : StableSpace k) :
    Function.Surjective (projectedValuation Y).height := by
  intro y
  obtain ⟨u,hu⟩ := (valuationCoordinates Y.H Y.E.downstairs.isConnectedReductive).surjective y
  obtain ⟨x,hx⟩ := rationalValuationImageProjection_surjective Y.H u.toMul
  obtain ⟨w,hw⟩ := Y.S.action.surjective x
  refine ⟨w,?_⟩
  change 0 + valuationCoordinates Y.H Y.E.downstairs.isConnectedReductive
    (Additive.ofMul (rationalValuationImageProjection Y.H (Y.E.project w))) = y
  rw [hw,hx,zero_add]
  exact hu

namespace AuxiliaryProjection

variable [CharZero k] {X M : SourceSpace k} {e : LocalWeightedDatum M (WeilAt k)}
  {H : AuxiliaryHeight e.Y (valuationLattice e.Y.H)} {L : SourceLevi X M}
  {Z : FullCentre e.Y} {G : SourceCentre X} (P : AuxiliaryProjection L G e H Z)
  {F : Type} [Field F] {N R : GroupScheme (Spec (CommRingCat.of F))}
  (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of F)) (i : N ⟶ R)

local notation "Nv" => (Functor.obj (GroupScheme.baseChange b) N)
local notation "Rv" => (Functor.obj (GroupScheme.baseChange b) R)
local notation "iv" => (CategoryTheory.Functor.map (GroupScheme.baseChange b) i)

/-- Character comparisons for the norm. Only characters coming from the
ambient group need a pointwise height formula. -/
structure NormCharacters where
  pull : rationalCharacters Nv →+ rationalCharacters e.Y.H
  multiple : ∀ χ, ∃ n : ℕ, 0 < n ∧ ∃ ψ, pull ψ = n • χ
  read : rationalCharacters Rv →+ rationalCharacters X.G
  fixed : ∀ χ, characterRestrict X.α.hom (read χ) = read χ
  norm : ∀ (x : rationalPoints e.Y.H) (χ : rationalCharacters Rv),
    padicHeight e.Y.H x (pull (characterRestrict iv χ)) =
      (P.source.height (P.transfer.norm (H.fibres.Q.value x))).val
        (leviFixedCharacter L.L ⟨read χ,fixed χ⟩)

namespace NormCharacters

variable {P b i} (n : P.NormCharacters b i)

/-- The real norm map, dual to character pullback. -/
def dual : RealCharacterDual k e.Y.H →ₗ[ℝ] RealCharacterDual k Nv where
  toFun x := AddMonoidHom.comp x n.pull
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dual_injective : Function.Injective n.dual := by
  intro x y h
  apply DFunLike.ext
  intro χ
  obtain ⟨m,hm,ψ,hψ⟩ := n.multiple χ
  have he : (show rationalCharacters e.Y.H →+ ℝ from x) (n.pull ψ) =
      (show rationalCharacters e.Y.H →+ ℝ from y) (n.pull ψ) := DFunLike.congr_fun h ψ
  rw [hψ,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul] at he
  exact mul_left_cancel₀ (show (m : ℝ) ≠ 0 by positivity) he

/-- Remove the displacement of the Levi origin before reading off the
ambient logarithm. -/
def ambientReal (y : HeightImage X.α) : RealCharacterDual k Rv :=
  let a := y - (twistedHeight X.α).height L.L.z
  show rationalCharacters Rv →+ ℝ from
    { toFun := fun χ => a.val ⟨n.read χ,n.fixed χ⟩
      map_zero' := by
        obtain ⟨g,hg⟩ := a.property
        rw [← hg]
        exact map_zero ((localHeight X.G g.toMul).toAdd.comp n.read)
      map_add' := by
        intro χ ψ
        obtain ⟨g,hg⟩ := a.property
        rw [← hg]
        exact map_add ((localHeight X.G g.toMul).toAdd.comp n.read) χ ψ }

theorem ambientReal_levi (y : HeightImage M.α) (χ : rationalCharacters Rv) :
    n.ambientReal (leviHeight L.L y) χ = y.val (leviFixedCharacter L.L ⟨n.read χ,n.fixed χ⟩) := by
  change (leviHeight L.L y - (twistedHeight X.α).height L.L.z).val _ = _
  rw [leviHeight,add_sub_cancel_right]
  rfl

theorem ambient_compatibility (hc : H.chart = projectedValuation e.Y)
    (y : valuationLattice e.Y.H) :
    ambientHeight iv (n.dual (baseReal e.Y y)) = n.ambientReal (P.ambient y) := by
  obtain ⟨x,rfl⟩ := projectedValuation_surjective e.Y y
  apply DFunLike.ext
  intro χ
  change baseReal e.Y _ (n.pull (characterRestrict iv χ)) = _
  rw [baseReal_projected,n.norm,← hc,H.factors,ambient,P.norm_height]
  exact (n.ambientReal_levi _ χ).symm

end NormCharacters

variable [NumberField F] {E : Setting F} {d : E.Datum} {v : FinitePlace F}
    {A : Type*} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [ContinuousSMul ℝ A] [T2Space A] [FiniteDimensional ℝ A]
    {Z₀ J : Type} (T : TranslatedUnipotent X Z₀ J)

/-- The comparison of characters and the lift of central points are needed
only if the global datum is elliptic at this place. -/
theorem relative_lift (a : SupplementaryDatum d v e)
    (hc : H.chart = projectedValuation e.Y)
    (π : RealCharacterDual F N →ₗ[ℝ] A) (p : RealCharacterDual k e.Y.H →ₗ[ℝ] A)
    (hR : IsConnectedReductive Rv)
    (hr : Function.Injective (projectRelative b i))
    (hp : ∀ x : relativeHeight i, π x.val = 0 → x = 0)
    (hell : (d.localize (.inr v)).IsElliptic →
      Function.Surjective P.lift ∧
      (∀ z : Z.lifts, p (padicHeight e.Y.H (e.Y.E.project z.val)) = 0) ∧
      ∃ n : P.NormCharacters b i, p = (projectedDual b π).comp n.dual)
    {V : Submodule ℂ H.orbital} (hv : V ≤ Z.orbital (valuation_comparison_of_eq e.Y H hc))
    (U : stableGeom e.Y →ₗ[ℂ] Dist X.tests) (ε : G.zeroTests T →ₗ[ℂ] V)
    (he : a.RealizesAt (P.input T) U ε) :
    let h := valuation_comparison_of_eq e.Y H hc
    ∃ r : G.zeroTests T →ₗ[ℂ] Z.tests (fullValuation e.Y),
      (∀ f, (r f).val.val ∈ heightSupport Z.lifts
        (fun x => p (padicHeight e.Y.H (e.Y.E.project x)))) ∧
      (∀ f, Z.values h (r f) = (ε f).val) ∧
      (∀ f δ, H.pairing δ (Z.values h (r f)) = H.byStableHeight (P.input T) U δ f) ∧
      (¬ (d.localize (.inr v)).IsElliptic → r = 0) := by
  let h := valuation_comparison_of_eq e.Y H hc
  by_cases hd : (d.localize (.inr v)).IsElliptic
  · obtain ⟨hs,hz,n,rfl⟩ := hell hd
    let q := (projectedDual b π).comp n.dual
    have heq : (q ∘ baseReal e.Y) ∘ H.chart.height =
        (fun x => q (padicHeight e.Y.H (e.Y.E.project x))) := by
      funext x
      rw [Function.comp_apply,Function.comp_apply,hc,baseReal_projected]
    obtain ⟨r,hr,hr',-⟩ := P.supplementary_lift T U h (q ∘ baseReal e.Y)
      (by rw [hc]; exact invariant_projected e.Y q Z hz)
      (by
        rw [hc]
        exact finite_relative e.Y b i π n.dual n.dual_injective hR hr hp
          P.ambient n.ambientReal (n.ambient_compatibility hc)) a hs hv ε he
    refine ⟨(Z.supportedTests (fullValuation e.Y) ((q ∘ baseReal e.Y) ∘ H.chart.height)).subtype.comp r,
      fun f => ?_,hr,hr',fun hn => (hn hd).elim⟩
    have hf : (r f).val.val.val ∈ heightSupport Z.lifts ((q ∘ baseReal e.Y) ∘ H.chart.height) :=
      (r f).property
    exact (congrArg (fun d => (r f).val.val.val ∈ heightSupport Z.lifts d) heq).mp hf
  · refine ⟨0,fun _ => Submodule.zero_mem _,?_,?_,fun _ => rfl⟩
    · intro f
      rw [he.2 hd]
      exact map_zero (Z.values h)
    · intro f δ
      rw [← he.1,he.2 hd]
      exact congrArg (H.pairing δ) (map_zero (Z.values h))

end AuxiliaryProjection
end Langlands.Stabilization.Geometric
