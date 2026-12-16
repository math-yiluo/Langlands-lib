import Langlands.Covering.CentralCoverConvolutionApproximation
import Langlands.Covering.CentralCoverCompactAverageSmooth
import Langlands.Global.InfiniteAdelicRestrictionSmooth

/-! Pointwise smooth functions and compact local tests on an adelic cover. -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set _root_.Topology
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G}

private theorem smooth_const (π : E →* AdelicGroupPoints F G) (z : ℂ) :
    IsSmoothFunction π (fun _ => z) := by
  let L := ((infinite F G).toMonoidHom.comp π).ker
  have hL : IsFiniteLevelSubgroup π L :=
    ⟨fun _ h => h, Set.univ, univ_mem, fun _ _ h => h⟩
  refine ⟨continuous_const, fun _ => ?_, L, hL, fun _ _ _ => rfl⟩
  refine ⟨⟨fun _ => z, ?_⟩, Eventually.of_forall fun _ _ _ => rfl⟩
  intro W _ _ M _ _ p hp
  exact contMDiff_const

private theorem smooth_level_inf {L M : Subgroup E} (hL : IsFiniteLevelSubgroup π L)
    (hM : IsFiniteLevelSubgroup π M) : IsFiniteLevelSubgroup π (L ⊓ M) := by
  obtain ⟨U, hU, hL'⟩ := hL.2
  obtain ⟨V, hV, hM'⟩ := hM.2
  exact ⟨fun y hy => hL.1 y hy.1, U ∩ V, inter_mem hU hV,
    fun y hy he => ⟨hL' y hy.1 he, hM' y hy.2 he⟩⟩

/-- The pointwise algebra with smooth archimedean slices and a right finite level. -/
def smoothCoverAlgebra (π : E →* AdelicGroupPoints F G) : Subalgebra ℂ (E → ℂ) where
  carrier := {f | IsSmoothFunction π f}
  zero_mem' := smooth_const π 0
  one_mem' := smooth_const π 1
  algebraMap_mem' z := smooth_const π z
  add_mem' {f g} hf hg := by
    obtain ⟨hf, hs, L, hL, hRf⟩ := hf
    obtain ⟨hg, ht, M, hM, hRg⟩ := hg
    refine ⟨hf.add hg, fun e => ?_, L ⊓ M, smooth_level_inf hL hM,
      fun z hz y => congrArg₂ (· + ·) (hRf z hz.1 y) (hRg z hz.2 y)⟩
    obtain ⟨s, hs⟩ := hs e
    obtain ⟨t, ht⟩ := ht e
    refine ⟨s + t, ?_⟩
    filter_upwards [hs, ht] with y hy hy' x hx
    exact congrArg₂ (· + ·) (hy x hx) (hy' x hx)
  mul_mem' {f g} hf hg := by
    obtain ⟨hf, hs, L, hL, hRf⟩ := hf
    obtain ⟨hg, ht, M, hM, hRg⟩ := hg
    refine ⟨hf.mul hg, fun e => ?_, L ⊓ M, smooth_level_inf hL hM,
      fun z hz y => congrArg₂ (· * ·) (hRf z hz.1 y) (hRg z hz.2 y)⟩
    obtain ⟨s, hs⟩ := hs e
    obtain ⟨t, ht⟩ := ht e
    refine ⟨⟨_, mul_mem_infinitePlotSmoothFunctions s.property t.property⟩, ?_⟩
    filter_upwards [hs, ht] with y hy hy' x hx
    exact congrArg₂ (· * ·) (hy x hx) (hy' x hx)

theorem mem_smoothCoverAlgebra {f : E → ℂ} :
    f ∈ smoothCoverAlgebra π ↔ IsSmoothFunction π f := Iff.rfl

variable (hπ : IsFiniteCentralCovering π) {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)

include hπ hsmooth

/-- Nonnegative real smooth tests can detect a point in any given neighbourhood. -/
theorem exists_smoothCoverAlgebra_local (x : E) {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ b : E → ℝ, (fun y => (b y : ℂ)) ∈ smoothCoverAlgebra π ∧ HasCompactSupport b ∧
      (∀ y, 0 ≤ b y) ∧ b x ≠ 0 ∧ tsupport b ⊆ U := by
  have hc : Continuous (fun q : E × E => x * (q.1⁻¹ * q.2)) :=
    continuous_const.mul (continuous_fst.inv.mul continuous_snd)
  have hpre : {q : E × E | x * (q.1⁻¹ * q.2) ∈ U} ∈ 𝓝 ((1 : E), (1 : E)) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨b, hb, hsub, hpos, hmass⟩ :=
    exists_normalizedCoverTestFunction hπ hsmooth (V ∩ W) (inter_mem hV hW)
  obtain ⟨t, ht⟩ : ∃ t, b t ≠ 0 := by
    by_contra! h
    rw [show b = 0 from funext h] at hmass
    simp only [Pi.zero_apply, integral_zero] at hmass
    exact zero_ne_one hmass
  have htv := (hsub (subset_tsupport b ht)).1
  let e := Homeomorph.mulLeft (t * x⁻¹)
  have hb' : HasCompactSupport b := hb.2.1.comp_left Complex.zero_re
  refine ⟨b ∘ e, hb.1.leftTranslate _, hb'.comp_homeomorph e,
    fun y => hpos _, by simpa [e, mul_assoc] using ht, ?_⟩
  intro y hy
  have hey : e y ∈ tsupport b := tsupport_comp_subset_preimage b e.continuous hy
  have hy' : x * (t⁻¹ * e y) ∈ U := hVW (show (t, e y) ∈ V ×ˢ W from ⟨htv, (hsub hey).2⟩)
  simpa [e, mul_assoc] using hy'

/-- A real compact smooth test nonzero at `x` and zero on a prescribed finite set. -/
theorem exists_smoothCoverAlgebra_avoid (x : E) {s : Set E} (hs : s.Finite) (hx : x ∉ s) :
    ∃ b : E → ℝ, (fun y => (b y : ℂ)) ∈ smoothCoverAlgebra π ∧ HasCompactSupport b ∧
      (∀ y, 0 ≤ b y) ∧ b x ≠ 0 ∧ ∀ y ∈ s, b y = 0 := by
  let := hπ.t2Space
  obtain ⟨b, hb, hc, hp, hn, ht⟩ := exists_smoothCoverAlgebra_local hπ hsmooth x
    (hs.isClosed.isOpen_compl.mem_nhds hx)
  exact ⟨b, hb, hc, hp, hn, fun y hy => image_eq_zero_of_notMem_tsupport (fun h => ht h hy)⟩

end Langlands.Covering.CentralCover
