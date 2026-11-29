import Langlands.Representation.Archimedean.RealSmoothCasselmanWallachClosedImageReduction
import Langlands.Representation.Archimedean.RealSmoothComparisonExtension

/-! # Smooth comparison from a selected closed scalar image -/

noncomputable section

open Langlands.LocalFactor.Archimedean Langlands.Global.RankinSelbergGlobal
open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open DerivativeSmoothVectors RealSmoothCompactFiniteMap RealStandardCompactBanach

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) (ds : List RealBlock) : NormedAddCommGroup (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedAddCommGroup

private local instance (n : ℕ) (ds : List RealBlock) : NormedSpace ℂ (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedSpace

universe uV uE uF

variable {r : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]

local notation "N" => r + 1
local notation "M" => Matrix (Fin N) (Fin N) ℝ
local notation "I" => matrixModel ℝ N
local notation:max "D" R:max => DerivativeSmoothVectors I R
local notation:max "KF" R:max => smoothKFinite ℝ N R
local notation:max "Fstd" cs:max => List.map RealBlock.character cs

variable {ρ : Representation ℂ (Matrix.unitaryGroup (Fin (r + 1)) ℝ) V}
  {π : (ℂ ⊗[ℝ] Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- A chosen closed scalar principal-series presentation supplies smooth
comparison for the specified algebraic module. -/
def RealSmoothComparisonClosedImageStatement : Prop :=
  RealStandardCompactDirac.RealStandardCompactDiracStatement →
    IsRealGKModule N ρ π → IsAdmissibleGKModule ρ → RealPrincipalSeriesClosedImageFor r ρ π →
      RealSmoothComparison.{uV, uE, uF} ρ π

set_option maxHeartbeats 1800000 in
theorem realSmoothComparison_of_closedScalarImageFor :
    RealSmoothComparisonClosedImageStatement.{uV, uE, uF} (ρ := ρ) (π := π) := by
  intro hDirac hGK hadm hImage E _ _ _ F _ _ _ R S hR hS a hai har ha T hTi hTG hTK
  obtain ⟨cs, es, q, B, hcs, hes, hqs, hBi, hq, hB, P, hPc, hP⟩ := hImage
  have hqa : IsSmoothGKIntertwiner ℝ N R (realStandardRep N (Fstd cs)) (realStandardLie N (Fstd cs)) (a.comp q) := by
    constructor
    · intro k w
      change a (q (realStandardRep N (Fstd cs) k w)) = _
      rw [hq.map_realStandardRep]
      exact ha.1 k (q w)
    · intro X w
      change a (q (realStandardLie N (Fstd cs) (1 ⊗ₜ X) w)) = _
      rw [hq.map_realStandardLie]
      exact ha.2 X (q w)
  obtain ⟨Q, ⟨_, hQ⟩, _⟩ := realPrincipalSeriesSmoothExtension_of_wordBound
    (realPrincipalSeriesWordBound_of_compactDirac.{uE} hDirac) r cs hcs R hR (a.comp q) hqa
  let aK : V →ₗ[ℂ] KF R := a.codRestrict (KF R) (fun v => har ▸ a.mem_range_self v)
  let bK := (compactFiniteMap T (fun k v => hTG (Unitary.toUnits k) v)).comp aK
  have hbK (v : V) : (bK v).val = T (a v) := rfl
  have hbs : Function.Surjective bK := by
    intro v
    obtain ⟨x, hx, hv⟩ := hTK v.val v.property
    obtain ⟨w, rfl⟩ : x ∈ a.range := har.symm ▸ hx
    exact ⟨w, Subtype.ext ((hbK w).trans hv)⟩
  have hbi : Function.Injective bK := by
    intro v w h
    apply hai
    apply hTi
    exact (hbK v).symm.trans ((congrArg Subtype.val h).trans (hbK w))
  let e := LinearEquiv.ofBijective bK ⟨hbi, hbs⟩
  have he : IsSmoothGKIntertwiner ℝ N S ρ π ((KF S).subtype.comp e.toLinearMap) := by
    constructor
    · intro k v
      change T (a (ρ k v)) = representation I S (Unitary.toUnits k) (T (a v))
      rw [ha.1, hTG]
    · intro X v
      change T (a (π (1 ⊗ₜ X) v)) = operator I S X (T (a v))
      rw [ha.2]
      exact smoothUnitsIntertwinerLie M E F R S hR hS T hTG X (a v)
  have hBQ (w : kFiniteFunctions (realStandardModule N (Fstd cs)) (unitaryCompact ℝ N)) :
      T (Q (compactFiniteEquiv (Fstd cs) w).val) = (e (q w)).val := congrArg T (hQ w)
  have hTQ := (realSmoothScalarQuotient_surjective_of_closedImageFor
    hDirac r F S hGK hadm hS e he hes q B hqs hBi hB P hPc hP (T.comp Q) hBQ).1
  intro y
  obtain ⟨x, hx⟩ := hTQ y
  exact ⟨Q x, hx⟩

end Langlands.Archimedean
