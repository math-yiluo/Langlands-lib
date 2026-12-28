import Langlands.Endoscopy.Real.ProductRealRotationTwistedComparison
import Langlands.Endoscopy.Real.RealEllipticFactoredValue

/-! # A common source for the ordinary and twisted packet comparisons -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive
open EllipticCorner (alternating)
open EllipticClifford EllipticFrame EllipticKilling EllipticSpin
attribute [local instance] RotationDatum.galoisAction

variable {s : Shape} {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {a : Move s}
  {k : s.I → ℕ} {C : Chamber s k} {d : ℝˣ} {e : Chart d z} {χ : RealWeil →* ℤˣ}
  {φ : OrthogonalSection m χ} {j : Chart d (alternating m)} {J : ComplexChart j}
  {L : Module.Dual ℂ (algebra m)}
variable [NeZero m] {E : ComplexChart e} {t : PairSigns m} {i : Chart d t} {I : ComplexChart i}
  {δ : EvenOrthogonal.full m d} {u : CompactElliptic m}
open EllipticSliced (relatedSum)
open EllipticCross (blockFactor)

namespace Chamber

/-- The ordinary chamber weight in paired coordinates after subtraction of the torus shift. -/
def shiftedWeight (C : Chamber s k) (hn : s.NO = 2 * (m + 1)) : EvenOrthogonal.Half m → ℕ :=
  (C.weight ∘ chamberOrder hn) - torusRho m

/-- One frame of the source functional supplies the splitting cycle for every auxiliary
sign vector and every choice of section. -/
def FactoredComparison (C : Chamber s k) (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e)
    (J : ComplexChart j) (L : Module.Dual ℂ (algebra m)) (η : PairSigns m → EllipticSplitting.H1 (diagram m) →* ℂˣ)
    (t : PairSigns m) (δ : EvenOrthogonal.full m d) (u : CompactElliptic m) (V : PairSigns m → ℂ) : Prop :=
  ∃ (g : Spin m) (q : EllipticSplitting.cycles (diagram m)),
    CommonFrame (orientedRoot E) J (C.descending hn) L g q ∧
    ∀ (r : PairSigns m) (c : EllipticSum.Section r),
      FactoredValue J (C.descending hn) q (η r) t δ u c (C.shiftedWeight hn) (V r)

theorem StableSource.shiftedWeight_eq (hL : C.StableSource hn E J L) :
    C.shiftedWeight hn = stableWeight (C.descending hn) - torusRho m := by
  rw [shiftedWeight,hL.1]

theorem StableSource.factoredComparison_iff (hL : C.StableSource hn E J L)
    (η : PairSigns m → EllipticSplitting.H1 (diagram m) →* ℂˣ) (hδ : I.Realizes δ u)
    (hu : Function.Injective (eigenvalues (includeCircle m u))) (V : PairSigns m → ℂ) :
    C.FactoredComparison hn E J L η t δ u V ↔
      ∀ (r : PairSigns m) (c : EllipticSum.Section r),
        V r = relatedSum c (blockFactor (alternating m) t r u) (C.shiftedWeight hn) u := by
  unfold FactoredComparison
  rw [hL.shiftedWeight_eq]
  constructor
  · rintro ⟨g,q,hg,hv⟩ r c
    exact (hg.factoredValue_iff (C.descending_strictAnti hn) (C.descending_pos hn) hδ hu
      (η r) c (V r)).mp (hv r c)
  · intro hv
    obtain ⟨g,q,hg⟩ := hL.2
    refine ⟨g,q,hg,fun r c => ?_⟩
    exact (hg.factoredValue_iff (C.descending_strictAnti hn) (C.descending_pos hn) hδ hu
      (η r) c (V r)).mpr (hv r c)

end Chamber

namespace Frame

universe p v w r
variable {A : Type p} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
variable {n : ℕ} (B : OrthogonalBlocks φ.toFull (Fin n))
local notation "Ω" => B.family.SOEven (And.left (orthogonalBlockCentralizer φ.toFull B))
variable (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hind : LinearIndependent ℝ F.form) [μ.IsHaarMeasure]
  {D : RealData.{r} s} {x : RealSum} (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
  (ha : OrientedSpectrum φ (C.exponent a)) (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  {f : EllipticLift m χ} {hf : IsEllipticLift f}
  (S : Presentation hn hf φ (C.exponent (unpermuted a)))
local notation "H" => R.cartanSubgroup 𝔥
local notation "q" => identityComponentCartanNumeratorSign P P hc
local notation "ho" => OrderedPresentation.nonempty h hx ha hn
local notation "hs" => supportSigns_bijective (μ := μ) hc ht hP hind h hx ha M E
local notation "W" => alternatingPacket B e ho hs
variable (hL : C.StableSource hn E J L) (η : PairSigns m → EllipticSplitting.H1 (diagram m) →* ℂˣ)
  (hδ : I.Realizes δ u) (hu : Function.Injective (eigenvalues (includeCircle m u)))

set_option maxHeartbeats 800000 in
include hL hδ hu in
theorem alternatingPacket_factored_iff (v : F.OrientedClasses.{p,v,w} μ φ → ℂ) :
    C.FactoredComparison hn E J L η t δ u (fun r =>
      ∑ᶠ X, (W).pairing X (supportComponent B ho (toRotationDual m r)) * v X) ↔
      v = twistedValue hn z t (C.shiftedWeight hn) u := by
  rw [hL.factoredComparison_iff η hδ hu]
  have hb : C.shiftedWeight hn none = 0 := by rw [hL.shiftedWeight_eq]; rfl
  exact twistedComparison_iff (e := e) B ho hs I hb hδ hu v

set_option maxHeartbeats 1800000 in
include hL hδ hu in
theorem simultaneousComparison_iff (c : F.OrientedClasses.{p,v,w} μ φ → Ω → ℂ)
    (v : F.OrientedClasses.{p,v,w} μ φ → ℂ) :
    ((∀ (l : Torus s) {δ₀ : EvenOrthogonal.full m d} {b : Points m}, StrongRotation (coords l) →
      ∀ (hb : IsRotationInvariant hn J l δ₀ b) (y : H), y ∈ F.rotationLifts hc ht hn e δ₀ →
        ∀ i : Ω, weightedCharacter (fun X => c X i) y.val = q * hb.quotientSum S B i) ∧
      C.FactoredComparison hn E J L η t δ u (fun r =>
        ∑ᶠ X, c X (supportComponent B ho (toRotationDual m r)) * v X)) ↔
    c = (fun X i => (W).pairing X i) ∧ v = twistedValue hn z t (C.shiftedWeight hn) u := by
  rw [alternatingPacket_iff B hc ht hP hind h hx ha M E S hL.stable c]
  constructor
  · rintro ⟨rfl,hv⟩
    exact ⟨rfl,(alternatingPacket_factored_iff B hc ht hP hind h hx ha M E hL η hδ hu v).mp hv⟩
  · rintro ⟨rfl,hv⟩
    exact ⟨rfl,(alternatingPacket_factored_iff B hc ht hP hind h hx ha M E hL η hδ hu v).mpr hv⟩

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
