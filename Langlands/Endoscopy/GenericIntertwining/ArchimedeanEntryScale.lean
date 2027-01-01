import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryVectors
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryWeights
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFieldQuotient

/-! # Change of measure for each inversion in a complete linear flag -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Shimura Langlands.LocalFactor Langlands.LocalFactor.Archimedean
  Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis RootFourier
  ArchimedeanFactors SmoothModel SmoothModel.PhaseCoordinate Module
open scoped NNReal

universe b

namespace SmoothModel.RootSpectrum.Detected

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} {D : RootSpectrum S} {a : ℝˣ}
  {σ : HilbertRepresentation S.zeroLeviSubgroup} {α : Dual ℝ S.splitPart}

/-- Every weight observed on this phase gives exactly the same volume correction. -/
def DeterminesVolumeScale (σ : HilbertRepresentation S.zeroLeviSubgroup)
    (α : Dual ℝ S.splitPart) (g : PhaseCoordinate S.zeroLeviSubgroup)
    (B : RootBases S) (r q : ℝ≥0) : Prop :=
  ∀ L, Weight σ g L → ∀ t, B.VectorVolume r (S.raySpace (-α))
    (S.rayExp (-α)) (S.rayExp α) t L ↔ t = q

/-- A phase with both prescribed images determines the correction if its vector test has
one solution for every possible observed weight. -/
theorem volumeScale_of_images (d : D.Detected σ a) (hα : α ∈ S.rootDirections.roots)
    {g : PhaseCoordinate S.zeroLeviSubgroup} (hg : Images (S.rayExp α) (S.rayExp (-α)) g)
    (ho : g.Over a) (hs : g.SelfDual) (B : RootBases S) (r q : ℝ≥0)
    (test : DeterminesVolumeScale σ α g B r q) : D.volumeScale B r α = q := by
  obtain ⟨_,p,w⟩ := d α hα
  have hv (t) : B.VectorVolume r (S.raySpace (-α)) (S.rayExp (-α)) (S.rayExp α) t (D.blocks α) ↔
      t = q := by
    rcases hg.compare p.images ho p.ground hs p.measure with e|e
    · exact test _ (e.symm ▸ w) t
    · rw [← RootBases.VectorVolume.dual_iff]
      exact test _ (e.symm ▸ w.opposite) t
  have hx : ∃ t, B.VectorVolume r (S.raySpace (-α)) (S.rayExp (-α)) (S.rayExp α) t (D.blocks α) :=
    ⟨q,(hv q).mpr rfl⟩
  exact (hv _).mp (Classical.epsilon_spec hx)

end SmoothModel.RootSpectrum.Detected

namespace ClassicalForm

open MatrixFrame RootSpectrum

variable {n : ℕ} {a : ℝˣ} {i j : Fin n} {r : ℝ≥0}

theorem glReal_entryScale {σ : HilbertRepresentation.{0,b} (glRealComplete n).pair.zeroLeviSubgroup}
    {D : RootSpectrum (glRealComplete n).pair} (d : D.Detected σ a)
    (B : EntryFrame (glRealComplete n).pair (read 1)) (hr : r ≠ 0) (h : i ≠ j) :
    D.volumeScale B.bases r ((glRealDirections n).ray i j) = groundScale a / r := by
  let P := glRealComplete n
  let g := PhaseCoordinate.real (P.entryUnit rfl rfl h) a (groundScale a) (groundScale_pos a)
  have ha : P.entryRay i j ∈ P.pair.rootDirections.roots :=
    ⟨_,P.entryWeight_root rfl (ArchimedeanGLFactor.mem_glLie _ rfl) h,rfl⟩
  have e : Images (P.pair.rayExp (P.entryRay i j)) (P.pair.rayExp (-P.entryRay i j)) g :=
    .real (P.entry_images rfl rfl (glRealDirections n) (fun _ _ => rfl) h) (fun _ _ => rfl)
  refine d.volumeScale_of_images ha e rfl (groundScale_sq a) B.bases r _ ?_
  intro L w t
  unfold g at w
  cases w with
  | real δ hδ _ =>
    rw [eq_div_iff hr,eq_comm (a := t * r)]
    exact FlagPair.real_entry_volume B h

theorem glComplex_entryScale {σ : HilbertRepresentation.{0,b} (glComplexComplete n).pair.zeroLeviSubgroup}
    {D : RootSpectrum (glComplexComplete n).pair} (d : D.Detected σ a)
    (B : EntryFrame (glComplexComplete n).pair (read 1)) (hr : r ≠ 0) (h : i ≠ j) :
    D.volumeScale B.bases r ((glComplexDirections n).ray i j) = groundScale a ^ 2 * 2 / r ^ 2 := by
  let P := glComplexComplete n
  let g := PhaseCoordinate.complex (P.entryUnit rfl rfl h) (realToComplex a) (groundScale a ^ 2)
    (pow_pos (groundScale_pos a) _)
  have ha : P.entryRay i j ∈ P.pair.rootDirections.roots :=
    ⟨_,P.entryWeight_root rfl (ArchimedeanGLFactor.mem_glLie _ rfl) h,rfl⟩
  have e : Images (P.pair.rayExp (P.entryRay i j)) (P.pair.rayExp (-P.entryRay i j)) g :=
    .complex (P.entry_images rfl rfl (glComplexDirections n) (fun _ _ => rfl) h) (fun _ _ => rfl)
  have hs : g.SelfDual := by
    change ((groundScale a ^ 2 : ℝ≥0) : ℝ) = ‖((a : ℝ) : ℂ)‖
    rw [NNReal.coe_pow,groundScale_sq,Complex.norm_real,Real.norm_eq_abs]
  refine d.volumeScale_of_images ha e rfl hs B.bases r _ ?_
  intro L w t
  unfold g at w
  cases w with
  | complex δ hδ _ =>
    rw [eq_div_iff (pow_ne_zero 2 hr),eq_comm (a := t * r ^ 2)]
    exact FlagPair.complex_entry_volume B h

theorem glReal_entryScale_one {σ : HilbertRepresentation.{0,b} (glRealComplete n).pair.zeroLeviSubgroup}
    {D : RootSpectrum (glRealComplete n).pair} (d : D.Detected σ a)
    (B : EntryFrame (glRealComplete n).pair (read 1)) (h : i ≠ j) :
    D.volumeScale B.bases (groundScale a) ((glRealDirections n).ray i j) = 1 := by
  rw [glReal_entryScale d B (groundScale_pos a).ne' h,div_self (groundScale_pos a).ne']

theorem glComplex_entryScale_one {σ : HilbertRepresentation.{0,b} (glComplexComplete n).pair.zeroLeviSubgroup}
    {D : RootSpectrum (glComplexComplete n).pair} (d : D.Detected σ a)
    (B : EntryFrame (glComplexComplete n).pair (read 1)) (h : i ≠ j) :
    D.volumeScale B.bases (complexLebesgueScale (realToComplex a)) ((glComplexDirections n).ray i j) = 1 := by
  have hp := (complexLebesgueScale_pos (realToComplex a)).ne'
  have he : groundScale a ^ 2 * 2 = complexLebesgueScale (realToComplex a) ^ 2 := by
    have hs := complexLebesgueScale_pow (realToComplex a) 1
    rw [mul_one,pow_one] at hs
    apply NNReal.eq
    rw [NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_pow,hs,groundScale_sq]
    change |(a : ℝ)| * 2 = 2 * ‖((a : ℝ) : ℂ)‖
    rw [Complex.norm_real,Real.norm_eq_abs,mul_comm]
  rw [glComplex_entryScale d B hp h,he,div_self (pow_ne_zero 2 hp)]

end ClassicalForm
end Langlands.Endoscopy.GenericIntertwining
