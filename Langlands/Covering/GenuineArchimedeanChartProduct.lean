import Langlands.Analysis.Meromorphic.CompactSliceSmoothness
import Langlands.Covering.GenuineArchimedeanChartLift
import Langlands.Covering.GenuineBorelRightTranslation

/-! # Smooth products of lifted archimedean charts -/

open Set
open scoped Classical ContDiff Manifold Matrix.Norms.Operator

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.Analysis
open Langlands.Global

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* AdelicGL K r}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "G∞" => ArchimedeanGL K r
local notation "𝓘∞" => 𝓘(ℝ, ArchimedeanMatrix K r)
local notation "coords" => archimedeanGLCoordinates K r
local notation "include∞" => AdelicGL.ofInfinite K r

/-- Evaluating a smooth section on two lifted charts gives a jointly smooth
function on the product of their smoothness domains. -/
theorem IsArchimedeanSmooth.contDiffOn_comp_archimedeanLift_mul
    {φ : E → ℂ} (hφ : IsArchimedeanSmooth p φ)
    {s : Set V} {t : Set W} (hs : IsOpen s) (ht : IsOpen t)
    {a : V → G∞} {b : W → G∞}
    (ha : ContMDiffOn 𝓘(ℝ, V) 𝓘∞ ∞ a s) (hb : ContMDiffOn 𝓘(ℝ, W) 𝓘∞ ∞ b t)
    {A : V → E} {B : W → E} (hA : ContinuousOn A s) (hB : ContinuousOn B t)
    (hpa : ∀ x ∈ s, p (A x) = include∞ ((coords).symm (a x)))
    (hpb : ∀ y ∈ t, p (B y) = include∞ ((coords).symm (b y)))
    (g₁ g₂ : E) :
    ContDiffOn ℝ ∞ (fun z : V × W => φ (g₁ * (A z.1 * B z.2) * g₂)) (s ×ˢ t) := by
  have ha' : ContMDiffOn 𝓘(ℝ, V × W) 𝓘∞ ∞ (fun z : V × W => a z.1) (s ×ˢ t) :=
    ha.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : V × W → V)).contMDiff.contMDiffOn
      (fun _ hz => hz.1)
  have hb' : ContMDiffOn 𝓘(ℝ, V × W) 𝓘∞ ∞ (fun z : V × W => b z.2) (s ×ˢ t) :=
    hb.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : V × W → W)).contMDiff.contMDiffOn
      (fun _ hz => hz.2)
  have hL : ContinuousOn (fun z : V × W => A z.1 * B z.2) (s ×ˢ t) :=
    (hA.comp continuous_fst.continuousOn (fun _ hz => hz.1)).mul
      (hB.comp continuous_snd.continuousOn (fun _ hz => hz.2))
  apply (hφ.rightTranslation g₂).contDiffOn_comp_archimedeanLift
    (hs.prod ht) (ha'.mul hb') hL _ g₁
  intro z hz
  change p (A z.1 * B z.2) = include∞ ((coords).symm (a z.1 * b z.2))
  rw [map_mul, hpa z.1 hz.1, hpb z.2 hz.2, map_mul, map_mul]

/-- Over a compact set of right chart parameters, the lifted amplitude is
smooth with values in continuous functions with the supremum norm. -/
theorem IsArchimedeanSmooth.contDiffOn_compactSlice_archimedeanLift_mul
    {φ : E → ℂ} (hφ : IsArchimedeanSmooth p φ)
    {s : Set V} {t k : Set W} [CompactSpace k] (hs : IsOpen s) (ht : IsOpen t) (hkt : k ⊆ t)
    {a : V → G∞} {b : W → G∞}
    (ha : ContMDiffOn 𝓘(ℝ, V) 𝓘∞ ∞ a s) (hb : ContMDiffOn 𝓘(ℝ, W) 𝓘∞ ∞ b t)
    {A : V → E} {B : W → E} (hA : ContinuousOn A s) (hB : ContinuousOn B t)
    (hpa : ∀ x ∈ s, p (A x) = include∞ ((coords).symm (a x)))
    (hpb : ∀ y ∈ t, p (B y) = include∞ ((coords).symm (b y)))
    (g₁ g₂ : E) :
    ContDiffOn ℝ ∞ (compactSlice k (fun z : V × W => φ (g₁ * (A z.1 * B z.2) * g₂))) s :=
  contDiffOn_top_compactSlice hs ht hkt
    (hφ.contDiffOn_comp_archimedeanLift_mul hs ht ha hb hA hB hpa hpb g₁ g₂)

end Langlands.Covering.GenuineAutomorphic
