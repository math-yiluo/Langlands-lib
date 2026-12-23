import Langlands.Representation.RealReductive.VoganCutPair
import Langlands.Representation.RealReductive.VoganCompactDenominator

/-! # Root denominators for the pairs of Cartan gradings -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganCartan
open Langlands.Archimedean HarishChandraPair RealReductiveGroup
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (C : VoganCartan R)
local notation "L" => R.complexLieAlgebra
local notation "θ" => R.complexLieCartan

/-- A compact Cartan direction as a complex Cartan vector. -/
def compactVector (X : C.compactLie) : C.complexLie := C.ofReal ⟨X,X.2.1⟩

/-- The inverse root character for the sequence action. -/
def inverseRoot (α : Module.Dual ℂ C.complexLie) : C.compactSubgroup →* ℂ :=
  (Units.coeHom ℂ).comp (C.compactRootCharacter α)⁻¹

theorem inverseRoot_mul (α : Module.Dual ℂ C.complexLie) (k : C.compactSubgroup) :
    C.inverseRoot α k * (C.compactRootCharacter α k : ℂ) = 1 :=
  Units.inv_mul _

theorem continuous_inverseRoot (α : Module.Dual ℂ C.complexLie) : Continuous (C.inverseRoot α) :=
  Units.continuous_val.comp (C.continuous_compactRootCharacter α).inv

namespace Cut
variable {C} {B N B' N' : Set (Module.Dual ℂ C.complexLie)} (h : C.Cut B N)
  {α : Module.Dual ℂ C.complexLie} {X : C.compactLie} {Y : R.complexLieAlgebra}

theorem ambient_injective : Function.Injective h.ambient.lieHom :=
  fun _ _ he => Subtype.ext he

theorem group_injective : Function.Injective h.ambient.groupHom :=
  fun _ _ he => Subtype.ext (congrArg (fun k : R.maximalCompact => k.val) he)

/-- An ambient weight vector with nonzero compact weight yields a denominator. -/
theorem exists_denominator (hc : α (C.compactVector X) ≠ 0) (hy : Y ∈ C.rootSum B)
    (hne : Y ≠ 0) (he : ⁅(C.compactVector X).val,Y⁆ = α (C.compactVector X) • Y)
    (hk : ∀ t : C.compactSubgroup, R.complexAdjoint (t : G) Y = (C.compactRootCharacter α t : ℂ) • Y) :
    ∃ D : WeightDenominator h.pair, D.Y.val = Y ∧ D.χ = C.inverseRoot α := by
  let y : h.lie := ⟨Y,hy⟩
  have hn : y ≠ 0 := fun e => hne (congrArg Subtype.val e)
  have hs (t : C.compactSubgroup) : C.inverseRoot α t • h.pair.ad t y = y := by
    apply Subtype.ext
    change C.inverseRoot α t • (h.pair.ad t y).val = Y
    rw [h.val_ad,pairAdjoint_eq_complexAdjoint]
    change C.inverseRoot α t • R.complexAdjoint (t : G) Y = Y
    rw [hk,smul_smul,C.inverseRoot_mul,one_smul]
  have hh : ⁅h.cartan (C.compactVector X),y⁆ = α (C.compactVector X) • y := Subtype.ext he
  exact ⟨WeightDenominator.ofWeight h.ambient_geometric h.ambient_injective h.group_injective
    R.harishChandraPair_isCompatible hn hs (C.continuous_inverseRoot α) hc hh,rfl,rfl⟩

theorem root_denominator (ha : C.IsRoot α) (hb : α ∈ B) (hc : α (C.compactVector X) ≠ 0)
    (hy : Y ∈ C.rootSpace α) (hne : Y ≠ 0) :
    ∃ D : WeightDenominator h.pair, D.Y.val = Y ∧ D.χ = C.inverseRoot α :=
  h.exists_denominator hc (C.rootSpace_le_sum hb hy) hne (hy _)
    (fun t => C.adjoint_rootVector ha t hy)

/-- The compact vector has the same compact weight, and acts locally nilpotently on
all test modules of the ambient pair. -/
theorem compact_denominator (ha : C.IsRoot α) (hb : α ∈ B) (ht : C.thetaWeight α ∈ B)
    (hc : α (C.compactVector X) ≠ 0) (hy : Y ∈ C.rootSpace α) (hne : Y + θ Y ≠ 0) :
    ∃ D : WeightDenominator h.pair, D.Y.val = Y + θ Y ∧
      D.NilOnTests.{v,u,v,u,w} h.ambient := by
  have hm := theta_mem_rootSpace hy
  have he : ⁅(C.compactVector X).val,Y + θ Y⁆ = α (C.compactVector X) • (Y + θ Y) := by
    rw [lie_add (C.compactVector X).val Y (θ Y),hy (C.compactVector X),hm (C.compactVector X),smul_add]
    rw [show C.thetaWeight α (C.compactVector X) = α (C.compactVector X) from C.thetaWeight_compact α X]
  obtain ⟨D,hd,_⟩ := h.exists_denominator hc
    ((C.rootSum B).add_mem (C.rootSpace_le_sum hb hy) (C.rootSpace_le_sum ht hm)) hne he
    (fun t => C.adjoint_compactVector ha t hy)
  have hk : (C.compactVector X).val ∈ R.kAlgebra :=
    R.harishChandraPair_isCompatible.tangent_mem_kAlgebra _ _
      (R.isPairTangent_maximalCompactOneParameter X.2.2)
  refine ⟨D,hd,WeightDenominator.nilOnTests_of_compact R.harishChandraPair_isCompatible ?_ hk hc ?_⟩
  · rw [h.ambient_val,hd]
    apply R.mem_kAlgebra_iff_complexLieCartan.mpr
    rw [map_add,R.complexLieCartan_involutive Y,add_comm]
  · rw [h.ambient_val,hd,he]

theorem separates (g : C.Cut B' N') (e : B ⊆ B') (W : ModuleRep.{v,u,w} h.pair)
    {D : WeightDenominator g.pair} (hd : D.Y.val ∈ C.rootSpace α)
    (hc : α (C.compactVector X) ≠ 0) {a : ℂ}
    (hs : ∀ w, W.lieAction (h.cartan (C.compactVector X)) w = a • w) :
    Hyperplane.Separates W (h.inclusion g e) D := by
  obtain ⟨γ,hγ⟩ := h.tangent_cartan X
  have ht := (h.inclusion_geometric g e).2 γ _ hγ
  refine ⟨γ,h.cartan (C.compactVector X),a,-α (C.compactVector X),ht,neg_ne_zero.mpr hc,?_,hs⟩
  rw [neg_smul,← neg_inj,neg_neg,lie_skew]
  apply Subtype.ext
  change ⁅((h.inclusion g e).lieHom _).val,D.Y.val⁆ = α (C.compactVector X) • D.Y.val
  rw [h.val_inclusion]
  exact hd _

end Cut
end Langlands.RealReductive.VoganCartan
