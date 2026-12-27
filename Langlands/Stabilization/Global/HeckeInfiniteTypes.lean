import Langlands.Stabilization.Global.HeckeAssembly
import Langlands.Stabilization.Global.InfiniteSlices
import Langlands.Endoscopy.Archimedean.CompactOrbits
import Langlands.Endoscopy.Archimedean.CompactInterpolation

/-! # Compact types on the joint infinite Hecke space -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Endoscopy Langlands.Endoscopy.Archimedean.CompactTransfer

namespace Langlands.Stabilization.Global
namespace HeckeData

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

local notation "Ai" => InfiniteAdelicGroupPoints F G

/-- Joint archimedean tests before a compact type restriction. -/
def smoothCompact (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] :
    Submodule ℂ (InfiniteAdelicGroupPoints F G → ℂ) where
  carrier := {f | Continuous f ∧ f ∈ InfinitePlotSmoothFunctions F G ∧ HasCompactSupport f}
  zero_mem' := ⟨continuous_zero, Submodule.zero_mem _, HasCompactSupport.zero⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, Submodule.add_mem _ ha.2.1 hb.2.1, ha.2.2.add hb.2.2⟩
  smul_mem' c _ ha := ⟨ha.1.const_smul c, Submodule.smul_mem _ c ha.2.1, ha.2.2.smul_left⟩

/-- Use the left chart of the twisted space and the given compact subgroup. -/
def componentTests (D : HeckeData F G) (hm : Langlands.CompactIwasawa.IsMaximalCompact D.K)
    (θ : Ai ≃ₜ* Ai) : Tests.{0,0} where
  G := Ai
  X := Ai
  twist := TwistedSpace.ofAut θ.toMulEquiv
  topological := TwistedSpace.ofAut_isTopological θ
  K := D.K
  compact := D.compact
  maximal L h c := hm.2 L c h
  test := smoothCompact F G
  continuous _ h := h.1

end HeckeData

/-- For a trivial central subgroup the joint slices have finite compact
types. With identity local symmetries every such test extends. -/
def HeckeInfiniteTypesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (D : HeckeData F G) (hm : Langlands.CompactIwasawa.IsMaximalCompact D.K),
    D.X = ⊥ → D.SeparatedInfinity →
    ∃ θ : InfiniteAdelicGroupPoints F G ≃ₜ* InfiniteAdelicGroupPoints F G,
    (∀ x, θ (infinite F G x) = infinite F G (D.θ x)) ∧
    let A := D.componentTests hm θ
    (∀ (σ : HeckeData.Symmetries F G), ∃ i : D.infiniteTests σ →ₗ[ℂ] A.test,
      (∀ f, (i f).val = f.val) ∧ ∀ f, ∃ Ω, A.bounded Ω (i f)) ∧
    ∃ i : D.infiniteTests (fun _ => .refl _) →ₗ[ℂ] A.test,
      (∀ f, (i f).val = f.val) ∧ ∀ g, g ∈ LinearMap.range i ↔ ∃ Ω, A.bounded Ω g

end Langlands.Stabilization.Global
