import Langlands.Analysis.ManifoldTestDistribution
import Langlands.HarmonicAnalysis.Basic
import Langlands.Endoscopy.Principal.SpectralCharacter
import Langlands.Endoscopy.Principal.SpectralPacket
import Langlands.Representation.RealReductive.CosetTraceTwistStatement

/-! # Integrated and regular spectral multipliers on the generating coset -/

open MeasureTheory SemidirectProduct Langlands.RealReductive
open scoped Manifold ContDiff

noncomputable section
namespace Langlands.Endoscopy.Principal

universe u v w a d i r

/-- The two smooth structures used for local tests, in coordinates on the coset. -/
inductive CosetSmoothness (G : Type u) [TopologicalSpace G] where
  | arch {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
      [ChartedSpace H G] [IsManifold I ∞ G]
  | nonarch [TotallyDisconnectedSpace G]

namespace CosetSmoothness
variable {G : Type u} [TopologicalSpace G] (s : CosetSmoothness.{u,v,w} G)

/-- In either case use the full compactly supported test space. -/
def tests : Submodule ℂ (G → ℂ) := by
  cases s with
  | arch I => exact Analysis.manifoldTestFunctions I G
  | nonarch => exact HarmonicAnalysis.schwartzBruhatSubmodule G

def Smooth (m : G → ℂ) : Prop := by
  cases s with
  | arch I => exact ContMDiff I 𝓘(ℝ, ℂ) ∞ m
  | nonarch => exact IsLocallyConstant m

def RegularOn (U : Set G) (Θ : G → ℂ) : Prop := by
  cases s with
  | arch => exact ContinuousOn Θ U
  | nonarch => exact IsLocallyConstant (fun δ : U => Θ δ.val)

/-- Multiply by a smooth scalar without changing the domain of tests. -/
def multiply (m : G → ℂ) (hm : s.Smooth m) : Module.End ℂ s.tests where
  toFun f := ⟨m * f.val, by
    cases s with
    | arch I =>
      change ContMDiff I 𝓘(ℝ, ℂ) ∞ m at hm
      have hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f.val ∧ HasCompactSupport f.val := f.property
      let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact (contDiff_fst.mul contDiff_snd).contMDiff⟩
      exact ⟨hm.mul hf.1, hf.2.mul_left⟩
    | nonarch =>
      change IsLocallyConstant m at hm
      have hf : IsLocallyConstant f.val ∧ HasCompactSupport f.val := f.property
      exact ⟨hm.comp₂ hf.1 (· * ·), hf.2.mul_left⟩⟩
  map_add' f g := Subtype.ext (funext fun x => mul_add (m x) (f.val x) (g.val x))
  map_smul' c f := Subtype.ext (funext fun x => mul_left_comm (m x) c (f.val x))

theorem multiply_apply (m : G → ℂ) (hm : s.Smooth m) (f : s.tests) (δ : G) :
    (s.multiply m hm f).val δ = m δ * f.val δ := rfl
end CosetSmoothness

/-- Uniqueness of a locally integrable density from smooth compactly supported
tests, and pointwise comparison on the open regular locus. -/
def RegularComparisonStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ] (s : CosetSmoothness.{u,v,w} G)
    (F H : G → ℂ), LocallyIntegrable F μ → LocallyIntegrable H μ →
    (∀ f : s.tests, (∫ δ, f.val δ * F δ ∂μ) = ∫ δ, f.val δ * H δ ∂μ) →
    F =ᵐ[μ] H ∧ ∀ U : Set G, IsOpen U → s.RegularOn U F → s.RegularOn U H → Set.EqOn F H U

section Coset
variable {G : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {A : Type a} [Group A] {φ : A →* MulAut G} (μ : Measure G) (a : A)

/-- A locally integrable representative of the distribution of integrated
coset traces, with regularity only required on `U`. -/
def RepresentsCosetTrace (s : CosetSmoothness.{u,v,w} G) (U : Set G)
    (π : HilbertRepresentation.{u,r} G) (P : (G ⋊[φ] A) →* (π.Space →L[ℂ] π.Space))
    (Θ : G → ℂ) : Prop :=
  LocallyIntegrable Θ μ ∧ s.RegularOn U Θ ∧
    ∀ f : s.tests, Integrable (fun δ => f.val δ * Θ δ) μ ∧
      HasTwistedTraceOn π.action (⊤ : Subgroup G) (μ.comap Subtype.val) f.val
        (P (inr a)) (∫ δ, f.val δ * Θ δ ∂μ)

/-- The sum contains one integrated trace per index. -/
def HasCosetTraceSum {K : Type i} [Fintype K] (π : K → HilbertRepresentation.{u,r} G)
    (P : ∀ k, (G ⋊[φ] A) →* ((π k).Space →L[ℂ] (π k).Space)) (f : G → ℂ) (z : ℂ) : Prop :=
  ∃ c : K → ℂ, (∀ k, HasTwistedTraceOn (π k).action (⊤ : Subgroup G)
    (μ.comap Subtype.val) f ((P k) (inr a)) (c k)) ∧ z = ∑ k, c k
end Coset

/-- The stable packet sum for the new embedding on `f` equals that for the old
one on `χ f`. Given regular representatives, their sums differ by `χ` on `U`. -/
def SpectralMultiplierStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ] (s : CosetSmoothness.{u,v,w} G)
    (θ : MulAut G) {A : Type a} [Group A] (φ : A →* MulAut G) (a : A), GeneratesTwist φ a θ →
    ∀ {D : Type d} [CommGroup D] [TopologicalSpace D] (q : G →* D) (χD : D →* ℂˣ),
      Continuous q → Continuous χD →
    ∀ (h : ∀ b g, χD (q (φ b g)) = χD (q g))
      (hm : s.Smooth (fun δ => (χD (q δ) : ℂ)))
      {I : Type i} (π : I → HilbertRepresentation.{u,r} G) (S S' : Set I)
      [Fintype (StableMembers π θ S)] [Fintype (StableMembers π θ S')]
      (E : StableMembers π θ S ≃ StableMembers π θ S')
      (P : ∀ k : StableMembers π θ S, (G ⋊[φ] A) →* ((π k.val).Space →L[ℂ] (π k.val).Space))
      (Q : ∀ j : StableMembers π θ S', (G ⋊[φ] A) →* ((π j.val).Space →L[ℂ] (π j.val).Space)),
      (∀ k, (P k).comp inl = (π k.val).action) → (∀ j, (Q j).comp inl = (π j.val).action) →
      (∀ k, ∃ e : (π k.val).Space ≃L[ℂ] (π (E k).val).Space,
        ∀ p x, Q (E k) p (e x) = (cosetCharacter (φ := φ) q χD h p : ℂ) • e (P k p x)) →
      let M := s.multiply (fun δ => (χD (q δ) : ℂ)) hm
      (∀ k : StableMembers π θ S, ∀ f : s.tests, ∃ t, HasTraceOn (π k.val).action
        (⊤ : Subgroup G) (μ.comap Subtype.val) (M f).val t) →
      (∀ f : s.tests,
        let old := HasCosetTraceSum μ a (fun k : StableMembers π θ S => π k.val) P (M f).val
        let new := HasCosetTraceSum μ a (fun j : StableMembers π θ S' => π j.val) Q f.val
        (∃! z, old z) ∧ ∀ z, new z ↔ old z) ∧
      ∀ (U : Set G), IsOpen U →
      ∀ (Θ : StableMembers π θ S → G → ℂ) (Θ' : StableMembers π θ S' → G → ℂ),
        (∀ k, RepresentsCosetTrace μ a s U (π k.val) (P k) (Θ k)) →
        (∀ j, RepresentsCosetTrace μ a s U (π j.val) (Q j) (Θ' j)) →
        (∀ k, Θ' (E k) =ᵐ[μ] fun δ => (χD (q δ) : ℂ) * Θ k δ) ∧
        ∀ δ ∈ U, (∀ k, Θ' (E k) δ = (χD (q δ) : ℂ) * Θ k δ) ∧
          (∑ j, Θ' j δ) = (χD (q δ) : ℂ) * ∑ k, Θ k δ

end Langlands.Endoscopy.Principal
