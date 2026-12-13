import Langlands.Global.LocalModularCharacter.IdentityChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # A submersion criterion using dual-number points -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Filter Topology
open Langlands.GroupScheme Langlands.Global.LocalModularCharacter
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

variable {K : Type} [NontriviallyNormedField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]

local notation "P" => CommAlgCat.of K K
local notation "X" => G.affinePoints P
local notation "E" d:max => (Fin d → K)

local instance chartCoeffTopology : TopologicalSpace P := inferInstanceAs (TopologicalSpace K)
local instance chartCoeffRing : IsTopologicalRing P := inferInstanceAs (IsTopologicalRing K)
local instance chartPointsTopology : TopologicalSpace X := G.affinePointsTopologicalSpace P

/-- The derivative of a pointed family as a member of the identity kernel. -/
def pointedTangent {T : Type} [NormedAddCommGroup T] [NormedSpace K T]
    {f : T → X} (hf : IsRegularFamily G (strictDiffSubalgebra K K 0) f)
    (h : f 0 = 1) (v : T) : lieKernel G K :=
  ⟨familyTangent G 0 v f hf, (reduction_familyTangent G 0 v f hf).trans h⟩

/-- Regular coordinates identifying the dual-number kernel with tangent vectors. -/
structure SimilitudePointChart where
  d : ℕ
  φ : OpenPartialHomeomorph X (E d)
  one : (1 : X) ∈ φ.source
  zero : φ 1 = 0
  reg : IsRegularFamily G (strictDiffSubalgebra K K 0) φ.symm
  κ : lieKernel G K → E d
  inj : Function.Injective κ
  deriv : ∀ {T : Type} [NormedAddCommGroup T] [NormedSpace K T] {f : T → X}
    (hf : IsRegularFamily G (strictDiffSubalgebra K K 0) f) (h : f 0 = 1), ContinuousAt f 0 →
    ∃ L : T →L[K] E d, HasStrictFDerivAt (fun t => φ (f t)) L 0 ∧
      ∀ v, L v = κ (pointedTangent G hf h v)

attribute [local instance] chartLieKernelCommGroup chartLieKernelModule

set_option maxHeartbeats 600000 in
/-- Retain the tangent comparison of the regular chart for arbitrary families. -/
theorem nonempty_similitudePointChart [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [CompleteSpace K] (hG : Smooth G.X.hom) : Nonempty (SimilitudePointChart G) := by
  let e := G.affinePointsAlgebraHomeomorph P
  obtain ⟨d, φ₀, n, c, R, R', hp, hp0, hR, hφ, hreg, hinj⟩ := exists_regularChart G.X hG (e 1)
  let φ : OpenPartialHomeomorph X (E d) := e.transOpenPartialHomeomorph φ₀
  have hev (x : X) (a : AffineCoordinateRing K G.X) : e x a = G.affinePointEvaluation P x a :=
    G.affinePointsAlgebraHomeomorph_apply _ x a
  let κ := (R' : (E n) →ₗ[K] (E d)) ∘ₗ kernelCoordinateMap G c
  refine ⟨⟨d, φ, hp, hp0, ?_, fun y => κ (Additive.ofMul y), ?_, ?_⟩⟩
  · intro a
    obtain ⟨L, hL⟩ := hreg a
    refine ⟨L, ?_⟩
    have he (s : E d) : e (φ.symm s) = φ₀.symm s := e.apply_symm_apply _
    change HasStrictFDerivAt (fun t => G.affinePointEvaluation P (φ.symm t) a) L 0
    simp_rw [← hev, he]
    exact hL
  · have hi : Function.Injective κ := by
      apply injective_kernelCoordinateMap G c
      exact fun D hD => hinj D (by simpa only [hev] using hD)
    exact fun _ _ h => Additive.ofMul.injective (hi h)
  · intro T _ _ f hf h hc
    have hs : ∀ᶠ t in 𝓝 0, f t ∈ φ.source :=
      hc.preimage_mem_nhds (φ.open_source.mem_nhds (by rw [h]; exact hp))
    have hD := hasStrictFDerivAt_chart_comp G φ c (R := R) (R' := R')
      (by simpa only [hev] using hR) (fun x hx => by
        have h' := hφ (e x) hx
        simp only [hev] at h'
        exact h')
      hf h hs
    refine ⟨_, hD, fun v => ?_⟩
    change R' (fun j => fderiv K (familyValue G f (c j)) 0 v) =
      R' (kernelCoordinateMap G c (Additive.ofMul (pointedTangent G hf h v)))
    congr 1
    funext j
    rw [kernelCoordinateMap_apply]
    change _ = (G.affinePointEvaluation (CommAlgCat.of K (DualNumber K))
      (familyTangent G 0 v f hf) (c j)).snd
    rw [affinePointEvaluation_familyTangent]
    simp

namespace SimilitudePointChart

variable {G} (A : SimilitudePointChart G)

theorem mem_target : (0 : E A.d) ∈ A.φ.target := A.zero ▸ A.φ.map_source A.one

theorem symm_zero : A.φ.symm 0 = 1 := by rw [← A.zero, A.φ.left_inv A.one]

theorem cont : ContinuousAt A.φ.symm 0 := A.φ.continuousAt_symm A.mem_target

theorem coord (v : E A.d) : A.κ (pointedTangent G A.reg A.symm_zero v) = v := by
  obtain ⟨L, hL, he⟩ := A.deriv A.reg A.symm_zero A.cont
  have hid := hL.hasFDerivAt.unique ((hasFDerivAt_id (0 : E A.d)).congr_of_eventuallyEq
    (A.φ.eventually_right_inverse A.mem_target))
  rw [← he, hid]
  rfl

theorem realizes (x : lieKernel G K) :
    familyTangent G 0 (A.κ x) A.φ.symm A.reg = x.val :=
  congrArg Subtype.val (A.inj (A.coord (A.κ x)))

include A in
/-- Surjectivity on dual-number tangents gives local surjectivity on points. -/
theorem map_nhds [CompleteSpace K] {T : Type} [NormedAddCommGroup T] [NormedSpace K T]
    [CompleteSpace T] {f : T → X} (hf : IsRegularFamily G (strictDiffSubalgebra K K 0) f)
    (h : f 0 = 1) (hc : ContinuousAt f 0)
    (hs : ∀ x : lieKernel G K, ∃ v, familyTangent G 0 v f hf = x.val) :
    map f (𝓝 0) = 𝓝 1 := by
  obtain ⟨L, hL, he⟩ := A.deriv hf h hc
  have hsur : L.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro w
    obtain ⟨v, hv⟩ := hs (pointedTangent G A.reg A.symm_zero w)
    exact ⟨v, (he v).trans ((congrArg A.κ (Subtype.ext hv)).trans (A.coord w))⟩
  have heq := hL.map_nhds_eq_of_surj hsur
  change map (A.φ ∘ f) (𝓝 0) = 𝓝 (A.φ (f 0)) at heq
  rw [← map_map, h, ← show map A.φ (𝓝 1) = 𝓝 (A.φ 1) from A.φ.map_nhds_eq A.one] at heq
  have hs' : ∀ᶠ t in 𝓝 0, f t ∈ A.φ.source :=
    hc.preimage_mem_nhds (A.φ.open_source.mem_nhds (by rw [h]; exact A.one))
  have hh := congrArg (map A.φ.symm) heq
  simp only [map_map] at hh
  exact (map_congr (show A.φ.symm ∘ A.φ ∘ f =ᶠ[𝓝 0] f from
    hs'.mono fun _ ht => A.φ.left_inv ht)).symm.trans
    (hh.trans ((map_congr (A.φ.eventually_left_inverse A.one)).trans map_id))

end SimilitudePointChart
end Langlands.BaseChange.Unitary
