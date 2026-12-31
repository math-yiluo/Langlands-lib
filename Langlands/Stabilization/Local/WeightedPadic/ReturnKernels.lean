import Langlands.Stabilization.Local.WeightedPadic.StandardOperatorLaws
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningReduction
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningInjective

/-! # Transport by testing sections against irreducible projections -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.StandardChart.Return
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Weighted TwistPolynomial
open HarmonicAnalysis.SmoothWeakIntegral
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

open private separates from Langlands.Stabilization.Local.WeightedPadic.IntertwiningInjective

universe u v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {L Q : SourceLevi X M} {e : HeightImage M.α ≃+ Λ} {τ : TemperedOmega.{u} M}
  {N : OpenSubgroup (rationalPoints X.G)} {S : Set (RealTorus Λ)}
  {H W : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  {i : H →ₗ[ℂ] sections L e τ 0} {k : W →ₗ[ℂ] sections Q e τ 0}
  {D : RealTorus Λ → H →L[ℂ] W} {D' : RealTorus Λ → W →L[ℂ] H}
  {B : SmoothRep.{0,0,u} ℂ (rationalPoints M.G)}
  (T : τ.π.representation.IntertwiningMap B.representation)

/-- Apply an intertwiner to each value of a section in a fixed block. -/
def test (i : H →ₗ[ℂ] sections L e τ 0) : H →ₗ[ℂ] (rationalPoints X.G → B) where
  toFun x g := T ((i x).val g)
  map_add' x y := by
    funext g
    rw [map_add]
    exact T.toLinearMap.map_add _ _
  map_smul' a x := by
    funext g
    rw [map_smul]
    exact T.toLinearMap.map_smul a _

/-- Vanishing in the projected compact picture implies vanishing everywhere. -/
theorem test_zero (x : H) (h : ∀ g ∈ L.L.chart.K, T ((i x).val g) = 0) : test T i x = 0 := by
  funext g
  obtain ⟨m,a,l,hl,rfl⟩ := decompose L g
  change T ((i x).val _) = 0
  rw [(i x).property.2 m a l,map_smul,T.isIntertwining _ _ m,h l hl,map_zero,smul_zero]

private theorem test_integral (x : H) (hx : test T i x = 0)
    {m : RadicalMeasure L Q} {z : ComplexTwist Λ} {A : H →L[ℂ] W}
    (ha : StandardIntegral L Q e τ m i k z A) : test T k (A x) = 0 := by
  apply test_zero
  intro g hg
  have hf := (integral_iff.mp ha x ⟨g,hg⟩).map T
  have he : (fun y => T (twistValues z (qHeight L e Q g y) • qSection L e τ Q (i x) g y)) = 0 := by
    funext y
    rw [map_smul]
    induction y using Quotient.inductionOn with
    | _ u =>
      change _ • test T i x (u.val * g) = 0
      rw [hx,Pi.zero_apply,smul_zero]
  change HasIntegral _ _ (fun y => T (twistValues z (qHeight L e Q g y) •
    qSection L e τ Q (i x) g y)) (T ((k (A x)).val g)) at hf
  rw [he] at hf
  exact HasIntegral.unique (cofinal M) B.isSmooth hf hasIntegral_zero

private theorem preserve (hd : IsStandardFamily L Q e τ N S i k D) {b : RealTorus Λ}
    (hb : b ∈ S) {x : H} (hx : test T i x = 0) : test T k (D b x) = 0 := by
  obtain ⟨_,_,m,J,hJ,_,hv⟩ := hd
  let ev : (H →L[ℂ] W) →ₗ[ℂ] W := {
    toFun := fun A => A x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hnum : ∀ w : ComplexTwist Λ, test T k (laurent J.num (twistValues w) x) = 0 := by
    obtain ⟨z,hz,hz'⟩ := hJ.1
    apply (((FiniteExpansion.of_laurent J.num).map ev).map (test T k)).eq_of_eventually
      (FiniteExpansion.const 0) z
    filter_upwards [isOpen_interior.mem_nhds hz,(open_den J).mem_nhds hz'] with a ha ha'
    change test T k (laurent J.num (twistValues a) x) = 0
    rw [value_eq (A := J) ha',smul_apply,map_smul,
      test_integral T x hx (hJ.2 a ha ha'),smul_zero]
  rw [hv b hb,IntertwinerFraction.imaginary,IntertwinerFraction.value,
    smul_apply,map_smul]
  have h := hnum (unitary b)
  rw [ComplexTwist.twistValues_unitary] at h
  rw [h,smul_zero]

private theorem move (hd : IsStandardFamily L Q e τ N S i k D) {b : RealTorus Λ}
    (hb : b ∈ S) {x y : H} {c : ℂ} (hx : test T i x = c • test T i y) :
    test T k (D b x) = c • test T k (D b y) := by
  have hz : test T i (x - c • y) = 0 := by rw [map_sub,map_smul,hx,sub_self]
  have h := preserve T hd hb hz
  rw [map_sub,map_smul,map_sub,map_smul] at h
  exact sub_eq_zero.mp h

private theorem test_ext (hi : Function.Injective i) {x y : H}
    (h : ∀ B : SmoothRep.{0,0,u} ℂ (rationalPoints M.G), B.IsIrreducible → B.IsAdmissible →
      IsUnitarizable B.representation → ∀ T : τ.π.representation.IntertwiningMap B.representation,
        test T i x = test T i y) : x = y := by
  apply hi
  apply Subtype.ext
  funext g
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨B,hb,ha,hu,T,hne⟩ := separates (cofinal M) τ.π τ.admissible τ.length
    ⟨τ.unitary.choose⟩ _ hn
  apply hne
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun (h B hb ha hu T) g)

/-- If the return acts by scalars after every irreducible projection, conjugating
by a single invertible arrow transports it across the entire family. -/
theorem transport (hd : IsStandardFamily L Q e τ N S i k D)
    (hd' : IsStandardFamily Q L e τ N S k i D') (s : RealTorus Λ) (hs : s ∈ S)
    (Y : H →L[ℂ] H)
    (hY : ∀ B : SmoothRep.{0,0,u} ℂ (rationalPoints M.G), B.IsIrreducible → B.IsAdmissible →
      IsUnitarizable B.representation → ∀ T : τ.π.representation.IntertwiningMap B.representation,
        ∃ c : ℂ, ∀ x, test T i (Y x) = c • test T i x) :
    ∃ Z : W →L[ℂ] W, ∀ t ∈ S,
      (D t).comp Y = Z.comp (D t) ∧ (D' t).comp Z = Y.comp (D' t) := by
  have hinv : (D s).IsInvertible := by
    obtain ⟨_,J,_,hr,hv⟩ := hd.2.2
    rw [hv s hs]
    exact (hr hs).2
  let Z := (D s).comp (Y.comp (D s).inverse)
  have hz {B : SmoothRep.{0,0,u} ℂ (rationalPoints M.G)}
      (T : τ.π.representation.IntertwiningMap B.representation) {c : ℂ}
      (hc : ∀ x, test T i (Y x) = c • test T i x) (w : W) : test T k (Z w) = c • test T k w := by
    have hw : D s ((D s).inverse w) = w := (hinv.inverse_apply_eq.mp rfl).symm
    exact (move T hd hs (hc ((D s).inverse w))).trans (by rw [hw])
  refine ⟨Z,fun t ht => ⟨?_,?_⟩⟩
  · apply ContinuousLinearMap.ext
    intro x
    apply test_ext hd.2.1.1
    intro B hi ha hu T
    obtain ⟨c,hc⟩ := hY B hi ha hu T
    exact (move T hd ht (hc x)).trans (hz T hc (D t x)).symm
  · apply ContinuousLinearMap.ext
    intro w
    apply test_ext hd.1.1
    intro B hi ha hu T
    obtain ⟨c,hc⟩ := hY B hi ha hu T
    exact (move T hd' ht (hz T hc w)).trans (hc (D' t w)).symm

end Langlands.Stabilization.Local.WeightedPadic.StandardChart.Return
