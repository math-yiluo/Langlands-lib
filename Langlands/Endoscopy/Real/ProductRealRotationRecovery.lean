import Langlands.Endoscopy.Real.ProductRealRotationDescent

/-! # Recovery of the full occurrence pairing and the individual character values -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive

attribute [local instance] RotationDatum.galoisAction
variable {s : Shape} {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {a : Move s}
  {k : s.I → ℕ} {C : Chamber s k} {l : Torus s}
  {d : ℝˣ} {e : Chart d z} {E : ComplexChart e} {δ : EvenOrthogonal.full m d} {b : Points m}
namespace Frame

universe u v w r p
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  {F : Frame R 𝔥 P s} (hind : LinearIndependent ℝ F.form)
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {D : RealData.{r} s} {x : RealSum}
  (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (ha : OrientedSpectrum φ (C.exponent a))
  (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  {f : EllipticLift m χ} {hf : IsEllipticLift f}
  (S : Presentation hn hf φ (C.exponent (unpermuted a)))

local notation "H" => R.cartanSubgroup 𝔥
local notation "q" => identityComponentCartanNumeratorSign P P hc

variable {ι : Type p} [Fintype ι] (B : OrthogonalBlocks φ.toFull ι)
local notation "Ω" => B.family.SOEven (And.left (orthogonalBlockCentralizer φ.toFull B))

/-- Pair the oriented classes, in spectral order, with the special occurrence quotient. -/
def rotationPairing : F.OrientedClasses.{u,v,w} μ φ → AddChar Ω ℂ :=
  fun X => S.label B (spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E X)

theorem rotationPairing_injective :
    Function.Injective (fun X : F.OrientedClasses.{u,v,w} μ φ => rotationPairing hc ht hP hind h hx ha M E S B X) :=
  rotationPacket_pairing_injective S B (spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E)

/-- The determinant formula at every component, requiring no smaller trace data. -/
theorem componentCharacter_quotientSum (hl : StrongRotation (coords l))
    (hb : IsRotationInvariant hn E l δ b) {t : H} (ht' : t ∈ F.rotationLifts hc ht hn e δ)
    (i : Ω) :
    componentCharacter S B (spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E) i t.val =
      q * hb.quotientSum S B i := by
  obtain ⟨r,hr⟩ := rotationMark_of_geometric hn E hl hb.geometric
  rw [hb.quotientSum_marked S B hl ⟨r,hr.signature⟩ hr i,← mul_div_assoc]
  exact weightedCharacter_of_rotationLift hc ht hP hind h hx ha M E (fun y => S.label B y i)
    hl.1 ⟨r,hr.signature⟩ hr ht'

/-- The simultaneous identities characterize even an arbitrary complex coefficient array. -/
theorem rotationPairing_iff (c : F.OrientedClasses.{u,v,w} μ φ → Ω → ℂ) :
    (∀ (l : Torus s) {δ : EvenOrthogonal.full m d} {b : Points m}, StrongRotation (coords l) →
      ∀ (hb : IsRotationInvariant hn E l δ b) (t : H), t ∈ F.rotationLifts hc ht hn e δ →
        ∀ i : Ω, weightedCharacter (fun X => c X i) t.val = q * hb.quotientSum S B i) ↔
    c = fun X i => rotationPairing hc ht hP hind h hx ha M E S B X i := by
  constructor
  · intro hall
    have hcol (i : Ω) : (fun X => c X i) = fun X => rotationPairing hc ht hP hind h hx ha M E S B X i := by
      apply (weightedCharacter_strong_iff hc ht hP hind h hx _ _).mp
      intro t hl
      let δ := (F.realRotation hc ht hn e t).val
      have hr : RotationMark hn E (F.toTorus hc ht t) δ z :=
        ⟨e,E,⟨1,fun _ => (one_mul _).trans (mul_one _).symm⟩,rfl⟩
      have hb : IsRotationInvariant hn E (F.toTorus hc ht t) δ 1 :=
        (hr.invariant_iff hl).mpr ⟨1,by simp⟩
      have ht' : t ∈ F.rotationLifts hc ht hn e δ := ⟨1,(one_mul _).trans (mul_one _).symm⟩
      exact (hall _ hl hb t ht' i).trans
        (componentCharacter_quotientSum hc ht hP hind h hx ha M E S B hl hb ht' i).symm
    exact funext fun X => funext fun i => congrFun (hcol i) X
  · rintro rfl l δ b hl hb t ht' i
    exact componentCharacter_quotientSum hc ht hP hind h hx ha M E S B hl hb ht' i

theorem quotientSum_inversion (hl : StrongRotation (coords l)) (hb : IsRotationInvariant hn E l δ b)
    {t : H} (ht' : t ∈ F.rotationLifts hc ht hn e δ) (X : F.OrientedClasses.{u,v,w} μ φ) :
    (∑ᶠ i : Ω, rotationPairing hc ht hP hind h hx ha M E S B X i * (q * hb.quotientSum S B i)) /
      (2 : ℂ) ^ m = classCharacter X t.val := by
  simp_rw [← componentCharacter_quotientSum.{u,v,w,r,p} (μ := μ) hc ht hP hind h hx ha M E S B hl hb ht']
  exact componentCharacter_inversion S B (spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E) X t.val

section Traces
variable {n : ℕ} {L : OrthogonalBlocks φ.toFull (Fin n)} (Q : RealPacketProjection L)
local notation "Λ" => L.family.SOEven (And.left (orthogonalBlockCentralizer φ.toFull L))

/-- It suffices to supply the smaller character formulas at one lift of each component. -/
theorem rotationPairing_of_assignments (c : F.OrientedClasses.{u,v,w} μ φ → Λ → ℂ)
    (hall : ∀ i : Λ, ∃ y : φ.dualCentralizer, (Q.p₀ (specialEquiv φ y)).toAdd = i ∧
      ∃ (T : (Pos (chamberSigns hn (S.E.symm y)) → Circle) → ℂ → ℂ)
        (J : (Neg (chamberSigns hn (S.E.symm y)) → Circle) → ℂ → ℂ),
        IsClassTrace (fun j : Pos (chamberSigns hn (S.E.symm y)) => C.weight j) T ∧
        IsClassTrace (fun j : Neg (chamberSigns hn (S.E.symm y)) => C.weight j) J ∧
        ∀ (l : Torus s) {δ : EvenOrthogonal.full m d} {b : Points m}, StrongRotation (coords l) →
          ∀ (hb : IsRotationInvariant hn E l δ b) (t : H), t ∈ F.rotationLifts hc ht hn e δ →
            weightedCharacter (fun X => c X i) t.val = q * hb.assignmentSum a (S.E.symm y) T J) :
    c = fun X i => rotationPairing hc ht hP hind h hx ha M E S L X i := by
  funext X i
  obtain ⟨y,rfl,T,J,hT,hJ,hall'⟩ := hall i
  exact congrFun ((comparison_iff hc ht hP hind h hx ha M E S Q y hT hJ _).mp hall') X

end Traces
end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
