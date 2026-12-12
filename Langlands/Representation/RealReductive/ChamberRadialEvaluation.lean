import Langlands.Representation.RealReductive.ChamberRadialEnveloping
import Langlands.Representation.RealReductive.CompactTranslateDifferentiation
import Langlands.Representation.RealReductive.SmoothScalarRightAction

/-! Evaluation of chamber radial words on the finite-dimensional space of compact translates. -/

open Langlands.Algebra.UniversalEnveloping
open scoped ContDiff Manifold TensorProduct

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {f : G → ℂ}

local instance radialEvaluationNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance radialEvaluationNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance radialEvaluationExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

local notation "W" => compactTranslateSpace R f
local notation "S" => R.smoothScalarFunctions
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "gen" => (UniversalEnvelopingAlgebra.ι ℂ (L := R.complexLieAlgebra))
local notation "D" => R.smoothScalarRightEnveloping
local notation "wordR" => word ℂ R.complexLieAlgebra

variable (hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f)

/-- Inclusion of the compact translate space into the smooth scalar functions. -/
def compactTranslateSmoothInclusion : W →ₗ[ℂ] S :=
  Submodule.inclusion fun _ hw => contMDiff_of_mem_compactTranslateSpace f hf hw

local notation "B" => compactTranslateSmoothInclusion (R := R) (f := f) hf
local notation "compactLetter" => (fun X : R.realKAlgebra => (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))

section Compact

variable [FiniteDimensional ℂ (compactTranslateSpace R f)]

local notation "Lder" => compactTranslateLeftDerivative (R := R) (f := f) hf
local notation "Rder" => compactTranslateRightDerivative (R := R) (f := f) hf

private theorem eval_leftCompactGenerator (X : R.realKAlgebra) (Y : U) (w : W) (g : G) :
    (D (gen ((1 : ℂ) ⊗ₜ[ℝ] R.adjoint g⁻¹ (X : R.lieAlgebra)) * Y) (B w) : G → ℂ) g =
      (D Y (B (Lder X w)) : G → ℂ) g := by
  let L : W →ₗ[ℂ] ℂ := (LinearMap.proj g).comp ((S).subtype.comp ((D Y).comp B))
  have hl := hasDerivAt_compactTranslateLeft hf X L w
  have hd := R.hasDerivAt_smoothScalarRightDerivative (R.adjoint g⁻¹ (X : R.lieAlgebra))
    (D Y (B w)) g
  have hcurve :
      (fun t : ℝ => (D Y (B w) : G → ℂ) (g * R.exp (t • R.adjoint g⁻¹ (X : R.lieAlgebra)))) =
        fun t => L (compactTranslateRepresentation f ((compactExpCurve X t)⁻¹, 1) w) := by
    funext t
    have hB : B (compactTranslateRepresentation f ((compactExpCurve X t)⁻¹, 1) w) =
        R.smoothScalarLeftTranslate (compactExpCurve X t : G) (B w) := by
      apply Subtype.ext
      funext a
      change (compactTranslateRepresentation f ((compactExpCurve X t)⁻¹, 1) w : G → ℂ) a =
        (w : G → ℂ) ((compactExpCurve X t : G) * a)
      simp
    change (D Y (B w) : G → ℂ) (g * R.exp (t • R.adjoint g⁻¹ (X : R.lieAlgebra))) =
      (D Y (B (compactTranslateRepresentation f ((compactExpCurve X t)⁻¹, 1) w)) : G → ℂ) g
    rw [hB, ← R.smoothScalarLeftTranslate_rightEnveloping, R.smoothScalarLeftTranslate_apply,
      ← (R.adjoint g⁻¹).map_smul, R.exp_adjoint_apply]
    simp [compactExpCurve, ← mul_assoc]
  rw [hcurve] at hd
  rw [map_mul, R.smoothScalarRightEnveloping_real]
  exact hd.unique hl

private theorem eval_rightCompactGenerator (X : R.realKAlgebra) (w : W) :
    D (gen (compactLetter X)) (B w) = B (Rder X w) := by
  rw [R.smoothScalarRightEnveloping_real]
  apply Subtype.ext
  funext g
  exact (R.hasDerivAt_smoothScalarRightDerivative (X : R.lieAlgebra) (B w) g).unique
    (hasDerivAt_compactTranslateRight_apply hf X w g)

/-- Successive left pullback derivatives, applying the list's first letter first. -/
def compactTranslateLeftWord : List R.realKAlgebra → Module.End ℂ W
  | [] => 1
  | X :: l => compactTranslateLeftWord l * Lder X

/-- The product of right pullback derivatives in the order of the list. -/
def compactTranslateRightWord : List R.realKAlgebra → Module.End ℂ W
  | [] => 1
  | X :: r => Rder X * compactTranslateRightWord r

private theorem eval_leftCompactWord (l : List R.realKAlgebra) (Y : U) (w : W) (g : G) :
    (D (R.envelopingAdjoint g⁻¹ (wordR (l.map compactLetter)) * Y) (B w) : G → ℂ) g =
      (D Y (B (compactTranslateLeftWord hf l w)) : G → ℂ) g := by
  induction l generalizing w with
  | nil => simp [word, compactTranslateLeftWord]
  | cons X l ih =>
    change (D (R.envelopingAdjoint g⁻¹ (gen (compactLetter X) * wordR (l.map compactLetter)) *
      Y) (B w) : G → ℂ) g = (D Y (B (compactTranslateLeftWord hf l (Lder X w))) : G → ℂ) g
    rw [map_mul (R.envelopingAdjoint g⁻¹), R.envelopingAdjoint_ι, R.complexAdjoint_tmul, mul_assoc]
    rw [eval_leftCompactGenerator hf]
    exact ih (Lder X w)

private theorem eval_rightCompactWord (r : List R.realKAlgebra) (w : W) :
    D (wordR (r.map compactLetter)) (B w) = B (compactTranslateRightWord hf r w) := by
  induction r with
  | nil => simp [word, compactTranslateRightWord]
  | cons X r ih =>
    change D (gen (compactLetter X) * wordR (r.map compactLetter)) (B w) =
      B (Rder X (compactTranslateRightWord hf r w))
    rw [map_mul, Module.End.mul_apply, ih, eval_rightCompactGenerator]

end Compact

namespace ParabolicPair

variable (P : ParabolicPair R)

local notation "Ω" => Subtype (fun H : P.splitPart => H ∈ P.openPositiveChamber)
local notation "splitLetter" => (fun T : P.splitPart => (1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap T)

/-- Iterated ordinary directional differentiation on the split Lie algebra. -/
def splitDirectionalWord : List P.splitPart → (P.splitPart → ℂ) → P.splitPart → ℂ
  | [], F => F
  | T :: t, F => fun H => deriv (fun s : ℝ => splitDirectionalWord t F (H + s • T)) 0

theorem eval_splitWord (t : List P.splitPart) (q : S) (H : P.splitPart) :
    (D (wordR (t.map splitLetter)) q : G → ℂ) (P.splitPartExp H : G) =
      P.splitDirectionalWord t (fun J => (q : G → ℂ) (P.splitPartExp J : G)) H := by
  induction t generalizing H with
  | nil => simp [word, splitDirectionalWord]
  | cons T t ih =>
    change (D (gen (splitLetter T) * wordR (t.map splitLetter)) q : G → ℂ) _ = _
    rw [map_mul, Module.End.mul_apply, R.smoothScalarRightEnveloping_real]
    rw [← (R.hasDerivAt_smoothScalarRightDerivative (P.splitLieMap T)
      (D (wordR (t.map splitLetter)) q) (P.splitPartExp H : G)).deriv]
    simp only [splitDirectionalWord]
    congr 1
    funext s
    rw [← (P.splitLieMap).map_smul]
    change (D (wordR (t.map splitLetter)) q : G → ℂ)
      ((P.splitPartExp H : G) * (P.splitPartExp (s • T) : G)) = _
    rw [← Subgroup.coe_mul, ← P.splitPartExp_add, ih]

/-- Evaluation of a point-dependent enveloping operator at the split exponential. -/
def chamberRadialEvaluation : (Ω → U) →ₗ[ℂ] Ω → W →ₗ[ℂ] ℂ where
  toFun Y H :=
    (LinearMap.proj (P.splitPartExp H.1 : G)).comp ((S).subtype.comp ((D (Y H)).comp B))
  map_add' Y Z := by
    funext H
    apply LinearMap.ext
    intro w
    change (D (Y H + Z H) (B w) : G → ℂ) (P.splitPartExp H.1 : G) =
      (D (Y H) (B w) : G → ℂ) (P.splitPartExp H.1 : G) +
        (D (Z H) (B w) : G → ℂ) (P.splitPartExp H.1 : G)
    rw [map_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply]
  map_smul' c Y := by
    funext H
    apply LinearMap.ext
    intro w
    change (D (c • Y H) (B w) : G → ℂ) (P.splitPartExp H.1 : G) =
      c • (D (Y H) (B w) : G → ℂ) (P.splitPartExp H.1 : G)
    rw [map_smul, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply]

@[simp] theorem chamberRadialEvaluation_apply (Y : Ω → U) (H : Ω) (w : W) :
    P.chamberRadialEvaluation hf Y H w =
      (D (Y H) (B w) : G → ℂ) (P.splitPartExp H.1 : G) := rfl

/-- A word of split derivatives after an endomorphism of the compact translate space. -/
def chamberSplitWordEvaluation (t : List P.splitPart) (A : Module.End ℂ W) :
    Ω → W →ₗ[ℂ] ℂ :=
  fun H => (P.chamberRadialEvaluation hf (fun _ => wordR (t.map splitLetter)) H).comp A

theorem chamberSplitWordEvaluation_apply (t : List P.splitPart) (A : Module.End ℂ W)
    (H : Ω) (w : W) :
    P.chamberSplitWordEvaluation hf t A H w =
      P.splitDirectionalWord t (fun J => (A w : G → ℂ) (P.splitPartExp J : G)) H.1 :=
  P.eval_splitWord t (B (A w)) H.1

variable [FiniteDimensional ℂ (compactTranslateSpace R f)]

theorem eval_chamberRadialWord (l : List R.realKAlgebra) (t : List P.splitPart)
    (r : List R.realKAlgebra) (H : Ω) :
    P.chamberRadialEvaluation hf (radialWord ℂ R.complexLieAlgebra P.chamberRadialAdjoint
        (l.map compactLetter) (t.map splitLetter) (r.map compactLetter)) H =
      P.chamberSplitWordEvaluation hf t (compactTranslateRightWord hf r *
        compactTranslateLeftWord hf l) H := by
  apply LinearMap.ext
  intro w
  rw [P.chamberRadialEvaluation_apply, radialWord, chamberRadialAdjoint, P.splitPartExp_neg,
    Subgroup.coe_inv, mul_assoc, eval_leftCompactWord hf, map_mul, Module.End.mul_apply,
    eval_rightCompactWord hf]
  rfl

/-- The span of split derivatives of order at most `s`, with chamber coefficients
represented by complex differentiable functions on `V` and constant endomorphisms
of the compact translate space. -/
def chamberSplitEvaluationFiltrationOn (V : Set (P.simpleRestrictedRoots → ℂ))
    (s : ℕ) : Submodule ℂ (Ω → W →ₗ[ℂ] ℂ) :=
  Submodule.span ℂ {F | ∃ b : P.chamberRadialCoefficientsOn V, ∃ t : List P.splitPart,
    ∃ A : Module.End ℂ W, t.length ≤ s ∧ F = fun H => b.val H •
      P.chamberSplitWordEvaluation hf t A H}

/-- The split evaluation filtration with coefficients holomorphic on the unit polydisc. -/
def chamberSplitEvaluationFiltration (s : ℕ) : Submodule ℂ (Ω → W →ₗ[ℂ] ℂ) :=
  P.chamberSplitEvaluationFiltrationOn hf {z | ‖z‖ < 1} s

private theorem exists_list_map_eq_of_mem_range {X Y : Type*} (e : X → Y) (l : List Y)
    (hl : ∀ x ∈ l, x ∈ Set.range e) : ∃ t : List X, t.map e = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    obtain ⟨a, rfl⟩ := hl x (List.mem_cons_self ..)
    obtain ⟨t, rfl⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    exact ⟨a :: t, rfl⟩

theorem chamberRadialEvaluation_mem_filtration_on {V : Set (P.simpleRestrictedRoots → ℂ)}
    {n s : ℕ} {Y : Ω → U} (hY : Y ∈ P.chamberRadialFiltrationOn V n s) :
    P.chamberRadialEvaluation hf Y ∈ P.chamberSplitEvaluationFiltrationOn hf V s := by
  change Y ∈ (P.chamberSplitEvaluationFiltrationOn hf V s).comap (P.chamberRadialEvaluation hf)
  refine (Submodule.span_le.mpr ?_) hY
  rintro _ ⟨b, l, t, r, hl, ht, hr, _, hsplit, rfl⟩
  obtain ⟨l', rfl⟩ := exists_list_map_eq_of_mem_range compactLetter l hl
  obtain ⟨t', rfl⟩ := exists_list_map_eq_of_mem_range splitLetter t ht
  obtain ⟨r', rfl⟩ := exists_list_map_eq_of_mem_range compactLetter r hr
  apply Submodule.subset_span
  refine ⟨b, t', compactTranslateRightWord hf r' * compactTranslateLeftWord hf l', ?_, ?_⟩
  · simpa only [List.length_map] using hsplit
  · funext H
    apply LinearMap.ext
    intro w
    simp only [chamberRadialEvaluation_apply, map_smul, LinearMap.smul_apply,
      Submodule.coe_smul, Pi.smul_apply]
    congr 1
    rw [← P.chamberRadialEvaluation_apply hf]
    exact congrArg (fun L : W →ₗ[ℂ] ℂ => L w) (P.eval_chamberRadialWord hf l' t' r' H)

theorem chamberRadialEvaluation_mem_filtration {n s : ℕ} {Y : Ω → U}
    (hY : Y ∈ P.chamberRadialFiltration n s) :
    P.chamberRadialEvaluation hf Y ∈ P.chamberSplitEvaluationFiltration hf s :=
  P.chamberRadialEvaluation_mem_filtration_on hf hY

end ParabolicPair
end Langlands.RealReductive
