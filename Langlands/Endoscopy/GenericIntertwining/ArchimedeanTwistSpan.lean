import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLevelGrading

/-! # Complex twist parameters from a spanning central lattice -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical.SplitMatrices

open Langlands.RealReductive ClassicalTits SmoothModel
open scoped Classical

variable {n : ℕ} {κ : Kind} {L : Levi κ n} {K : Type*} [RCLike K]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S : ParabolicPair R} (h : SplitMatrices L S)

/-- Real spanning by differentials of integral split central cocharacters. -/
def Spans : Prop :=
  Submodule.span ℝ (Set.range fun y : L.splitCenter => h.eval y.val) = ⊤

/-- The complex linear parameter map, allowing relations between cocharacters. -/
def twistMap (e : ℝˣ) : (L.splitCenter →₀ ℂ) →ₗ[ℂ] S.ComplexDual :=
  Finsupp.linearCombination ℂ fun y : L.splitCenter =>
    RootSpectrum.traceTwist S (diagonalScale κ K n e) (h.eval y.val)

theorem twistMap_apply (e : ℝˣ) (z : L.splitCenter →₀ ℂ) :
    h.twistMap e z = h.twist e z := rfl

variable {h} (hs : h.Spans) (e : ℝˣ)

include hs in
private theorem twist_trace_mem (X : S.splitPart) :
    RootSpectrum.traceTwist S (diagonalScale κ K n e) X ∈ LinearMap.range (h.twistMap e) := by
  have hx : X ∈ Submodule.span ℝ (Set.range fun y : L.splitCenter => h.eval y.val) := by
    rw [show _ = ⊤ from hs]
    exact Submodule.mem_top
  let δ := diagonalScale κ K n e
  induction hx using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨y, rfl⟩ := hY
    rw [twistMap, Finsupp.range_linearCombination]
    exact Submodule.subset_span ⟨y, rfl⟩
  | zero =>
    have hz : RootSpectrum.traceTwist S δ 0 = 0 := by
      apply DFunLike.ext
      intro Y
      change ((δ.val⁻¹ * S.splitTraceForm 0 Y : ℝ) : ℂ) = 0
      simp
    rw [hz]
    exact Submodule.zero_mem _
  | add X Y _ _ hx hy =>
    convert Submodule.add_mem _ hx hy using 1
    apply DFunLike.ext
    intro Z
    change ((δ.val⁻¹ * S.splitTraceForm (X + Y) Z : ℝ) : ℂ) =
      ((δ.val⁻¹ * S.splitTraceForm X Z : ℝ) : ℂ) + ((δ.val⁻¹ * S.splitTraceForm Y Z : ℝ) : ℂ)
    simp [mul_add]
  | smul r X _ hx =>
    convert Submodule.smul_mem _ (r : ℂ) hx using 1
    apply DFunLike.ext
    intro Z
    change ((δ.val⁻¹ * S.splitTraceForm (r • X) Z : ℝ) : ℂ) =
      r * ((δ.val⁻¹ * S.splitTraceForm X Z : ℝ) : ℂ)
    simp [mul_left_comm]

include hs in
theorem ofReal_mem (f : Module.Dual ℝ S.splitPart) :
    ParabolicPair.ComplexDual.ofReal S f ∈ LinearMap.range (h.twistMap e) := by
  let δ := diagonalScale κ K n e
  obtain ⟨H, hH⟩ := S.exists_isTraceDual_of_linearForm (δ.val • f)
  convert twist_trace_mem hs e H using 1
  apply DFunLike.ext
  intro Y
  change (f Y : ℂ) = ((δ.val⁻¹ * traceForm (H : Matrix (Coord κ n) (Coord κ n) K) Y : ℝ) : ℂ)
  rw [hH, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ δ.ne_zero]

include hs in
theorem Spans.twist_surjective : Function.Surjective (h.twist e) := by
  intro t
  let f := Complex.reLm.comp (t : S.splitPart →ₗ[ℝ] ℂ)
  let g := Complex.imLm.comp (t : S.splitPart →ₗ[ℝ] ℂ)
  have he : t = ParabolicPair.ComplexDual.ofReal S f +
      Complex.I • ParabolicPair.ComplexDual.ofReal S g := by
    apply DFunLike.ext
    intro X
    change t X = ((t X).re : ℂ) + Complex.I * ((t X).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  change t ∈ LinearMap.range (h.twistMap e)
  rw [he]
  exact Submodule.add_mem _ (ofReal_mem hs e f)
    (Submodule.smul_mem _ Complex.I (ofReal_mem hs e g))

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical.SplitMatrices
