import Langlands.Stabilization.Spectral.AdelicTransferTrace
import Langlands.Stabilization.Spectral.AdelicUnitSumProof

/-! # The ordered transfer sum is independent of all admissible choices -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral

open Global AdelicTwist.Stability Endoscopy.Global RestrictedTensor TraceFormula.TwistedDiscrete

universe v w

variable {F : Type} [Field F] [NumberField F]
  {G J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [IsAffine J.X.left] [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]
  {D : AdelicTwist F G} {D' : AdelicTwist F J} {K : AdelicLevels F G} {K' : AdelicLevels F J}
  {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} D' K' ram I}
  {A : D'.Stability} {M : TransferTests D K S A}

/-- The existence of finite tensor matches, followed by realization on the
stable side, supplies a match at every allowed level for the test. -/
theorem TransferTests.exists_match (M : TransferTests D K S A) (f : D.Test)
    (V : Finset (FinitePlace F)) (hV : M.bad ⊆ V) (hf : IsUnitOff K.L V f.val) :
    ∃ g, M.IsMatch V f g := by
  obtain ⟨x, hx⟩ := M.represent V hV f hf
  obtain ⟨y, hy⟩ := M.inputs.exists_at (blocks (places V)) x
  obtain ⟨g, hg, he⟩ := M.lift V hV f hf x hx y hy
  exact ⟨g, hf, hg, hV, x, y, hx, hy, he⟩

theorem TransferTests.IsMatch.adelic {V : Finset (FinitePlace F)} {f : D.Test} {g : D'.Test}
    (h : M.IsMatch V f g) : M.rows.Matches (M.ordinary f) (M.stable g) := by
  obtain ⟨_, _, hV, x, y, hx, hy, he⟩ := h
  exact ⟨transferStage hV, x, y, hx, hy, he⟩

variable [IsAffineHom J.X.hom] {N : AdelicSpectralNorms D'} {a : I → ℂ}

local notation "InfChar" => CanonicalInfinitesimalCharacter F J D'.smooth

private theorem inner_sum (ha : S.IsSemiFinite N a) (g : D'.Test) (ν : InfChar) :
    HasSum (fun i => S.infinitesimalPart a ν i * S.values g i) (S.traceAt a ν g) := by
  obtain ⟨T, ht⟩ := (adelicTestTypes D' K').2.1 g
  suffices Summable (fun i => S.infinitesimalPart a ν i * S.values g i) from this.hasSum
  apply summable_of_hasFiniteSupport
  apply (ha.finite_at_types ν T).subset
  intro i hi
  obtain ⟨hi', hg⟩ := mul_ne_zero_iff.mp (Function.mem_support.mp hi)
  obtain ⟨he, hia⟩ := S.infinitesimalPart_ne_zero.mp hi'
  exact ⟨hia, he, g, ht, hg⟩

private theorem outer_sum (ha : S.IsSemiFinite N a) (g : D'.Test) :
    HasSum (fun ν => S.traceAt a ν g) (S.trace a g) := by
  obtain ⟨T, ht⟩ := (adelicTestTypes D' K').2.1 g
  exact (ha.absolute T g ht).of_norm.hasSum

/-- Equality of the stable orbital images suffices, even if the two tests
are supplied at different levels. -/
theorem TransferTests.trace_congr (ha : S.IsStableSemiFinite A N a) {g g' : D'.Test}
    (he : M.target.Equivalent (M.stable g) (M.stable g')) : S.trace a g = S.trace a g' := by
  have aux (x : I → ℂ) (hx : x ∈ S.valueSpan {t | ∃ V, ram ⊆ V ∧ t ∈ A.nullTests K' V}) :
      ∃ u : InfChar → ℂ, (∀ ν, HasSum (fun i => S.infinitesimalPart a ν i * x i) (u ν)) ∧
        HasSum u 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, ⟨V, hV, ht⟩, rfl⟩ := hx
      exact ⟨_, inner_sum ha.1 t, ha.2 V hV t ht ▸ outer_sum ha.1 t⟩
    | zero => exact ⟨fun _ => 0, fun _ => by simp, hasSum_zero⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu, hu'⟩ := hx
      obtain ⟨t, ht, ht'⟩ := hy
      refine ⟨fun ν => u ν + t ν, ?_, by simpa only [add_zero] using hu'.add ht'⟩
      intro ν
      simpa only [Pi.add_apply, mul_add] using (hu ν).add (ht ν)
    | smul z x _ hx =>
      obtain ⟨u, hu, hu'⟩ := hx
      refine ⟨fun ν => z * u ν, ?_, by simpa only [mul_zero] using hu'.mul_left z⟩
      intro ν
      simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm z] using (hu ν).mul_left z
  obtain ⟨u, hu, hz⟩ := aux _ (M.kernel g g' he)
  apply sub_eq_zero.mp
  apply ((outer_sum ha.1 g).sub (outer_sum ha.1 g')).unique
  apply hz.congr_fun
  intro ν
  apply HasSum.unique _ (hu ν)
  simpa only [Pi.sub_apply, mul_sub] using (inner_sum ha.1 g ν).sub (inner_sum ha.1 g' ν)

/-- Evaluation on any adelic transfer agrees with every finite ordered sum. -/
theorem adelicTransferTrace : AdelicTransferTraceStatement.{v,w} := by
  intro F _ _ G J _ _ _ _ _ D D' K K' ram I S A M N a ha f
  have hev : ∀ᶠ V in atTop, ∃ g, M.IsMatch V f g := by
    filter_upwards [eventually_ge_atTop M.bad,
      (adelicUnitTest F G D K.L K.compact K.eventual (K.compact_outside ∅)).1 f] with V hV hf
    exact M.exists_match f V hV hf
  have ht : ∀ g, M.rows.Matches (M.ordinary f) (M.stable g) → M.transfer a f = S.trace a g := by
    intro g hg
    have h : ∃ V g, M.IsMatch V f g := hev.exists
    let g' := h.choose_spec.choose
    have hm : M.IsMatch h.choose f g' := h.choose_spec.choose_spec
    have hV : ram ⊆ h.choose := M.contains.trans hm.2.2.choose
    have hu := (adelicUnitSum S N a ha.1 g').2 _ hV hm.2.1
    rw [TransferTests.transfer, dite_eq_left h]
    refine hu.2.2.2.tsum_eq.trans (TransferTests.trace_congr (M := M) ha ?_)
    apply (M.target.classOf_eq_iff _ _).mp
    exact ((M.inputs.matches_iff _ _).mp hm.adelic).trans ((M.inputs.matches_iff _ _).mp hg).symm
  refine ⟨hev, M.exists_match f, ?_, ht⟩
  intro V g hg
  have hu := (adelicUnitSum S N a ha.1 g).2 V (M.contains.trans hg.2.2.choose) hg.2.1
  rw [ht g hg.adelic]
  exact ⟨fun ν => (hu.2.1 ν).1, hu.2.2⟩

end Langlands.Stabilization.Spectral
