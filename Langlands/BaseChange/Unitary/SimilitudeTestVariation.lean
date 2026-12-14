import Langlands.BaseChange.Unitary.SimilitudeRefinedTensor

/-! # Varying one retained finite test -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis
open Langlands.GroupScheme Langlands.TraceFormula Langlands.Hecke.TestFunction
open scoped CategoryTheory.MonObj CompactlySupported NumberField

namespace Langlands.BaseChange.Unitary

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {S : Finset (Langlands.Global.FinitePlace k)}

local notation "V" => Langlands.Global.FinitePlace k
local notation "Gv" => fun v : V => PlaceGroupPoints k G (Sum.inr v)
local notation "Ai" => InfiniteAdelicGroupPoints k G
private local instance : MeasurableSpace Ai := borel _

namespace SimilitudeTensorTest
open scoped Classical

variable {U : SimilitudeTensorLevel k G S} (f : SimilitudeTensorTest k G U)
  {v : Langlands.Global.FinitePlace k} (hv : v ∈ S)

/-- The factor left after removing the component at a retained place. -/
def outsideValue (v : V) (x : AdelicGroupPoints k G) : ℂ :=
  f.arch (infinite k G x) *
    {y : AdelicGroupPoints k G | ∀ w ∉ S, atPlace k G (.inr w) y ∈ U.level w}.indicator
      (fun y => ∏ w ∈ S.erase v, f.atFinite w (atPlace k G (.inr w) y)) x

include hv in
theorem factor_at (x : AdelicGroupPoints k G) :
    f.global x = f.outsideValue v x * f.atFinite v (atPlace k G (.inr v) x) := by
  rw [f.tensor, outsideValue, mul_assoc]
  congr 1
  rw [Set.indicator_apply, Set.indicator_apply]
  split
  · exact (Finset.prod_erase_mul _ _ hv).symm
  · exact (zero_mul _).symm

include hv in
theorem factor_update {W : SimilitudeTensorLevel k G S} (g : SimilitudeTensorTest k G W)
    (b : SchwartzBruhat (Gv v)) (hW : ∀ w ∉ S, W.level w = U.level w)
    (ha : g.arch = f.arch) (hb : g.atFinite = Function.update f.atFinite v b)
    (x : AdelicGroupPoints k G) :
    g.global x = f.outsideValue v x * b (atPlace k G (.inr v) x) := by
  have he : {y : AdelicGroupPoints k G | ∀ w ∉ S, atPlace k G (.inr w) y ∈ W.level w} =
      {y : AdelicGroupPoints k G | ∀ w ∉ S, atPlace k G (.inr w) y ∈ U.level w} := by
    ext y
    exact forall_congr' fun w => forall_congr' fun hw => by rw [hW w hw]
  rw [g.factor_at hv, outsideValue, outsideValue, ha, he, hb, Function.update_self]
  congr 2
  apply congrArg (fun p : AdelicGroupPoints k G → ℂ =>
    {y : AdelicGroupPoints k G | ∀ w ∉ S, atPlace k G (.inr w) y ∈ U.level w}.indicator p x)
  funext y
  apply Finset.prod_congr rfl
  intro w hw
  rw [Function.update_of_ne (Finset.mem_erase.mp hw).1]

include hv in
private theorem exists_variation (b : SchwartzBruhat (Gv v)) :
    ∃ a : C_c(AdelicGroupPoints k G, ℂ),
      ∀ x, a x = f.outsideValue v x * b (atPlace k G (.inr v) x) := by
  obtain ⟨J, hJ, he, _, g, ha, hb⟩ := similitudeRefinedTensor U (fun _ => MonoidHom.id _)
    f.arch (Function.update f.atFinite v b) (fun _ => continuous_id) 1 Nat.one_pos
    (fun _ _ => rfl) (fun _ _ => Subgroup.map_id _) f.archConvolutions (by
      intro w hw z
      rw [Function.update_of_ne (show w ≠ v from fun h => hw (h ▸ hv))]
      exact f.unitAway w hw z)
  exact ⟨g.global, f.factor_update hv g b he ha hb⟩

/-- Linear substitution at a retained place with all other factors unchanged. -/
def vary (hv : v ∈ S) : SchwartzBruhat (Gv v) →ₗ[ℂ] C_c(AdelicGroupPoints k G, ℂ) where
  toFun b := (f.exists_variation hv b).choose
  map_add' b c := by
    ext x
    change (f.exists_variation hv (b + c)).choose x =
      (f.exists_variation hv b).choose x + (f.exists_variation hv c).choose x
    rw [(f.exists_variation hv _).choose_spec, (f.exists_variation hv _).choose_spec,
      (f.exists_variation hv _).choose_spec]
    exact mul_add _ _ _
  map_smul' z b := by
    ext x
    change (f.exists_variation hv (z • b)).choose x = z * (f.exists_variation hv b).choose x
    rw [(f.exists_variation hv _).choose_spec, (f.exists_variation hv _).choose_spec]
    exact mul_left_comm _ _ _

theorem vary_apply (hv : v ∈ S) (b : SchwartzBruhat (Gv v)) (x : AdelicGroupPoints k G) :
    f.vary hv b x = f.outsideValue v x * b (atPlace k G (.inr v) x) :=
  (f.exists_variation hv b).choose_spec x

@[simp] theorem vary_self (hv : v ∈ S) : f.vary hv (f.atFinite v) = f.global := by
  ext x
  rw [vary_apply, f.factor_at hv]

/-- Any tensor realization of the update gives this same global test. -/
theorem vary_eq (hv : v ∈ S) {W : SimilitudeTensorLevel k G S} (g : SimilitudeTensorTest k G W)
    (b : SchwartzBruhat (Gv v)) (hW : ∀ w ∉ S, W.level w = U.level w)
    (ha : g.arch = f.arch) (hb : g.atFinite = Function.update f.atFinite v b) :
    f.vary hv b = g.global := by
  ext x
  exact (f.vary_apply hv b x).trans (f.factor_update hv g b hW ha hb x).symm

end SimilitudeTensorTest
end Langlands.BaseChange.Unitary
