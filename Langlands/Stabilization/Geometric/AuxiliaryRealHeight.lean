import Langlands.Stabilization.Geometric.ProjectedHeight
import Langlands.Stabilization.Geometric.LocalAuxiliaryCentral

/-! # Real coordinates and joint bounds for auxiliary valuation heights -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Local Local.Weighted Ordinary.Spectral Langlands.Global.AdelicGroupPoints
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe u
section Coordinates

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {M : GroupScheme (Spec (CommRingCat.of k))}

private def ordinaryFixed (χ : rationalCharacters M) : FixedCharacter (Iso.refl M) :=
  ⟨χ, by change characterRestrict (𝟙 M) χ = χ; rfl⟩

/-- With the trivial twist the logarithm defines an additive functional on
all rational characters. -/
def ordinaryReal : HeightImage (Iso.refl M) →+ RealCharacterDual k M where
  toFun x := show rationalCharacters M →+ ℝ from
    { toFun := fun χ => x.val (ordinaryFixed χ)
      map_zero' := by
        obtain ⟨g,hg⟩ := x.property
        rw [← hg]
        exact map_zero (localHeight M g.toMul).toAdd
      map_add' := by
        intro χ ψ
        obtain ⟨g,hg⟩ := x.property
        rw [← hg]
        exact map_add (localHeight M g.toMul).toAdd χ ψ }
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ordinaryReal_injective : Function.Injective (ordinaryReal (M := M)) := by
  intro x y h
  apply Subtype.ext
  funext χ
  exact DFunLike.congr_fun h χ.val

variable (hM : IsConnectedReductive M)

/-- Embed the ordinary valuation lattice using the natural logarithm of
the residue-normalized absolute value. -/
def valuationReal : valuationLattice M →+ RealCharacterDual k M :=
  ordinaryReal.comp (ordinaryLogEquiv hM (θ := Iso.refl M) rfl).symm.toAddMonoidHom

theorem valuationReal_injective : Function.Injective (valuationReal hM) :=
  ordinaryReal_injective.comp (ordinaryLogEquiv hM (θ := Iso.refl M) rfl).symm.injective

variable [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]

theorem valuationReal_height (x : rationalPoints M) :
    valuationReal hM ((ordinaryChart hM).height x) = padicHeight M x := by
  rw [← ordinaryLogEquiv_height hM (θ := Iso.refl M) rfl,valuationReal,
    AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply]
  change ordinaryReal (0 + (twistedLog (Iso.refl M)).rangeRestrict (Additive.ofMul x)) = _
  rw [zero_add]
  rfl

end Coordinates

namespace AuxiliaryHeight

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] (Y : StableSpace k)

abbrev baseReal := valuationReal Y.E.downstairs.isConnectedReductive

theorem baseReal_projected (x : rationalPoints Y.J) :
    baseReal Y ((projectedValuation Y).height x) = padicHeight Y.H (Y.E.project x) :=
  valuationReal_height Y.E.downstairs.isConnectedReductive (Y.E.project x)

theorem valuation_comparison_of_eq (H : AuxiliaryHeight Y (valuationLattice Y.H))
    (he : H.chart = projectedValuation Y) : H.HeightComparison (fullValuation Y) := by
  unfold HeightComparison
  rw [he]
  exact valuation_comparison Y

variable {A C : Type*} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [ContinuousSMul ℝ A] [T2Space A] [FiniteDimensional ℝ A]
  [AddCommGroup C] [Module ℝ C] [TopologicalSpace C] [IsTopologicalAddGroup C]
  [ContinuousSMul ℝ C] [T2Space C] [FiniteDimensional ℝ C]
  (p : RealCharacterDual k Y.H →ₗ[ℝ] A) (q : RealCharacterDual k Y.H →ₗ[ℝ] C)

omit [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℝ A] [T2Space A]
  [FiniteDimensional ℝ A] in
/-- A central direction killed in the real space disappears from every
translate of the projected valuation. -/
theorem invariant_projected (Z : FullCentre Y)
    (hz : ∀ z : Z.lifts, p (padicHeight Y.H (Y.E.project z.val)) = 0)
    (z : Z.lifts) (y : valuationLattice Y.H) :
    (p ∘ baseReal Y) (y + (projectedValuation Y).linear (Additive.ofMul z.val)) =
      (p ∘ baseReal Y) y := by
  have he := baseReal_projected Y z.val
  unfold HeightChart.height at he
  rw [show (projectedValuation Y).origin = 0 from rfl,zero_add] at he
  rw [Function.comp_apply,map_add,he,map_add,hz,add_zero,Function.comp_apply]

/-- Joint control of the projected global height and the ambient source
height leaves finitely many attained valuation indices. -/
theorem finite_projected {I : Type*} (a : valuationLattice Y.H → I) (σ : I → C)
    (ha : ∀ y, q (baseReal Y y) = σ (a y)) (hi : Function.Injective (p.prod q))
    (S : Set I) (hS : S.Finite) (K : Set A) (hK : IsCompact K) :
    (Set.range (projectedValuation Y).height ∩ ((p ∘ baseReal Y) ⁻¹' K ∩ a ⁻¹' S)).Finite := by
  obtain ⟨L,hL⟩ := (p.prod q).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hc := (hK.prod (hS.image σ).isCompact).image L.continuous_of_finiteDimensional
  refine Set.Finite.of_injOn ?_ (valuationReal_injective Y.E.downstairs.isConnectedReductive).injOn
    (finite_padicHeight Y.E.downstairs.isConnectedReductive hc)
  rintro y ⟨⟨x,hx⟩,hy,hs⟩
  refine ⟨⟨p.prod q (baseReal Y y),⟨hy,⟨a y,hs,(ha y).symm⟩⟩,DFunLike.congr_fun hL _⟩,
    ⟨Y.E.project x,?_⟩⟩
  rw [← hx]
  exact (baseReal_projected Y x).symm

section Relative

variable {F : Type} [Field F] {M G : GroupScheme (Spec (CommRingCat.of F))}
    (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of F))
    (i : M ⟶ G) (π : RealCharacterDual F M →ₗ[ℝ] A)

local notation "Mv" => (Functor.obj (GroupScheme.baseChange b) M)
local notation "Gv" => (Functor.obj (GroupScheme.baseChange b) G)
local notation "iv" => (CategoryTheory.Functor.map (GroupScheme.baseChange b) i)

/-- At a place detecting the relative height, an injection of real duals
compatible with ambient projection suffices for joint finiteness. -/
theorem finite_relative (t : RealCharacterDual k Y.H →ₗ[ℝ] RealCharacterDual k Mv)
    (ht : Function.Injective t) (hG : IsConnectedReductive Gv)
    (hr : Function.Injective (projectRelative b i))
    (hp : ∀ x : relativeHeight i, π x.val = 0 → x = 0)
    {I : Type*} (a : valuationLattice Y.H → I) (σ : I → RealCharacterDual k Gv)
    (ha : ∀ y, ambientHeight iv (t (baseReal Y y)) = σ (a y))
    (S : Set I) (hS : S.Finite) (K : Set A) (hK : IsCompact K) :
    (Set.range (projectedValuation Y).height ∩
      (((projectedDual b π).comp t ∘ baseReal Y) ⁻¹' K ∩ a ⁻¹' S)).Finite := by
  have := finiteDimensional_height hG
  let r : RealCharacterDual k Mv →ₗ[ℝ] RealCharacterDual k Gv := ambientHeight iv
  exact finite_projected Y ((projectedDual b π).comp t) (r.comp t) a σ ha
    ((jointHeight_injective b i π hr hp).comp ht) S hS K hK

end Relative

end AuxiliaryHeight
end Langlands.Stabilization.Geometric
