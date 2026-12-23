import Langlands.Endoscopy.GlobalPacket.Exhaustion.GlobalAssembly
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Projection on a joint table of archimedean packet traces -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral Langlands.TraceFormula

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion.OccurrenceModel
universe v p r g d w a
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] {σ : HeckeData.Symmetries F X.G}
  (O : OccurrenceModel.{v,p,r,g,d,w} X σ)

/-- Each tuple records the occurrences, including repetitions of a local label. -/
abbrev InfiniteTuple := ∀ v : NumberField.InfinitePlace F, (O.P (.inl v)).Occ

/-- Trace factors at the finite places of the level. -/
def finiteFactor (S : Finset (FinitePlace F)) (z : ∀ p, (O.P (.inr p)).Occ → ℂ) (s : O.Γ) : ℂ :=
  ∏ p ∈ S, ∑ i : (O.P (.inr p)).Occ, (O.P (.inr p)).pairing i (O.loc (.inr p) s) * z p i

/-- Component character on an archimedean tuple. -/
def infinitePairing (s : O.Γ) (i : O.InfiniteTuple) : ℂ :=
  ∏ v : NumberField.InfinitePlace F, (O.P (.inl v)).pairing (i v) (O.loc (.inl v) s)

variable (S : Finset (FinitePlace F)) (z : ∀ p, (O.P (.inr p)).Occ → ℂ)

/-- Keep the finite test fixed while the joint trace varies. The scalar
from the global Haar measure can be included in the joint trace. -/
def jointProjection : (O.InfiniteTuple → ℂ) →ₗ[ℂ] ℂ where
  toFun t := projectedTrace O.C O.ε (fun s =>
    (∑ i, O.infinitePairing s i * t i) * O.finiteFactor S z s)
  map_add' x y := by
    simp only [Pi.add_apply,projectedTrace,mul_add,Finset.sum_add_distrib,add_mul]
  map_smul' c x := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,projectedTrace]
    simp_rw [mul_left_comm (O.infinitePairing _ _) c, ← Finset.mul_sum, mul_assoc c,
      mul_left_comm (O.ε _) c, ← Finset.mul_sum]
    ring

/-- On a separated table the joint projection is the product formula used
in `OccurrenceModel.Matches`. Only the finite entries at the level matter. -/
theorem jointProjection_eq (t : O.InfiniteTuple → ℂ) (L : ∀ v : Place F, (O.P v).Occ → ℂ)
    (ht : ∀ i, t i = ∏ v : NumberField.InfinitePlace F, L (.inl v) (i v))
    (hz : ∀ p ∈ S, z p = L (.inr p)) :
    O.jointProjection S z t = projectedTrace O.C O.ε (fun s =>
      ∏ v ∈ Finset.univ.disjSum S, ∑ i : (O.P v).Occ, (O.P v).pairing i (O.loc v s) * L v i) := by
  change projectedTrace O.C O.ε (fun s =>
    (∑ i, O.infinitePairing s i * t i) * O.finiteFactor S z s) = _
  apply congrArg (projectedTrace O.C O.ε)
  funext s
  rw [Finset.prod_disjSum]
  congr 1
  · rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ht,Finset.prod_mul_distrib]
    rfl
  · apply Finset.prod_congr rfl
    intro p hp
    rw [hz p hp]

/-- Continuity of the projected trace uses only the finite size of the table. -/
theorem jointProjection_continuous : Continuous (O.jointProjection S z) :=
  (O.jointProjection S z).continuous_of_finiteDimensional

variable {A : Type a} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    (trace : A →L[ℂ] (O.InfiniteTuple → ℂ)) (difference : A →L[ℂ] ℂ) (W : Set A)

/-- At fixed finite test, compare the weighted sum after proper subtraction
with the packet product only on the separated generators. -/
def OnProducts : Prop :=
  ∀ b ∈ W, ∃ L : ∀ v : Place F, (O.P v).Occ → ℂ,
    (∀ i, trace b i = ∏ v : NumberField.InfinitePlace F, L (.inl v) (i v)) ∧
    (∀ p ∈ S, z p = L (.inr p)) ∧
    difference b = projectedTrace O.C O.ε (fun s =>
      ∏ v ∈ Finset.univ.disjSum S, ∑ i : (O.P v).Occ, (O.P v).pairing i (O.loc v s) * L v i)

variable {O S z trace difference W}

/-- A general test in the closed span of products can have a joint trace
table of any rank. -/
theorem OnProducts.extend (h : O.OnProducts S z trace difference W)
    {b : A} (hb : b ∈ closure (Submodule.span ℂ W : Set A)) :
    difference b = O.jointProjection S z (trace b) := by
  let J : (O.InfiniteTuple → ℂ) →L[ℂ] ℂ := ⟨O.jointProjection S z,O.jointProjection_continuous S z⟩
  have eq : Set.EqOn difference (J.comp trace) W := by
    intro f hf
    obtain ⟨L,ht,hz,hd⟩ := h f hf
    exact hd.trans (O.jointProjection_eq S z _ L ht hz).symm
  exact ContinuousLinearMap.eqOn_closure_span eq hb

/-- On the joint trace kernel the weighted sum equals the proper remainder. -/
theorem OnProducts.vanish (h : O.OnProducts S z trace difference W)
    {b : A} (hb : b ∈ closure (Submodule.span ℂ W : Set A)) (ht : trace b = 0) :
    difference b = 0 := by
  rw [h.extend hb,ht,map_zero]

/-- Restore the proper terms at a test with the displayed local values.
This includes a zero table represented by zero values at one infinite place. -/
theorem OnProducts.matching (h : O.OnProducts S z trace difference W)
    {b : A} (hb : b ∈ closure (Submodule.span ℂ W : Set A))
    {weighted remainder : ℂ} (hd : difference b = weighted - remainder)
    (L : ∀ v : Place F, (O.P v).Occ → ℂ)
    (hz : ∀ p ∈ S, z p = L (.inr p))
    (ht : (∀ i, trace b i = ∏ v : NumberField.InfinitePlace F, L (.inl v) (i v)) ∨
      (trace b = 0 ∧ ∃ v : NumberField.InfinitePlace F, ∀ i, L (.inl v) i = 0)) :
    weighted = projectedTrace O.C O.ε (fun s =>
      ∏ v ∈ Finset.univ.disjSum S, ∑ i : (O.P v).Occ, (O.P v).pairing i (O.loc v s) * L v i) +
        remainder := by
  apply sub_eq_iff_eq_add.mp
  rw [← hd,h.extend hb]
  apply O.jointProjection_eq S z _ L _ hz
  rcases ht with ht | ⟨zero,v,hv⟩
  · exact ht
  intro i
  rw [zero,Pi.zero_apply]
  exact (Finset.prod_eq_zero (Finset.mem_univ v) (hv (i v))).symm

end Langlands.Endoscopy.GlobalPacket.Exhaustion.OccurrenceModel
