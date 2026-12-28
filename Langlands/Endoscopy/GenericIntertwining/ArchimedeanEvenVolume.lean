import Langlands.Endoscopy.GenericIntertwining.ArchimedeanBCVolume
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenDescent
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOuterQuotient

/-! # Even orthogonal frames and transport through the other component -/

noncomputable section
set_option autoImplicit false
open Langlands.RealReductive Langlands.Shimura Langlands.LinearLieGroup Module MeasureTheory
open scoped _root_.Matrix NNReal
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
namespace Langlands.Endoscopy.GenericIntertwining
namespace SmoothModel.OpenRealization
variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {S : RealReductiveGroup A H} {R : RealReductiveGroup A G}
  (i : OpenRealization S R) {Q : ParabolicPair S} (k : R.maximalCompact)
  {J : Type*} {e : J → Dual ℝ A}

/-- Signed outer conjugation preserves the entry condition, even when the split part changes. -/
def outerEntries (B : EntryFrame Q e)
    (h : ∀ j, ∃ l, ∀ X, |e j (R.ad k X)| = |e l X|) : EntryFrame (i.outer Q k) e where
  bases := i.outerFrame k B.bases
  separates := B.separates
  signed := by
    let C := i.outerFrame k B.bases
    have he (a : RootBases.Index (i.outer Q k)) :
        ∃ b, C.vector a = R.ad k (B.bases.vector b) := by
      obtain ⟨β,a⟩ := a
      have hx : C.basis β a ∈ Set.range ((B.bases.basis _).map (i.outerRootEquiv k Q β)) := by
        have ht := Set.mem_range_self (f := C.basis β) a
        simpa only [C, outerFrame, Basis.range_reindex] using ht
      obtain ⟨b,hb⟩ := hx
      exact ⟨⟨_,b⟩, congrArg Subtype.val hb.symm⟩
    choose f hf using he
    have hi : Function.Injective f := by
      intro a b hab
      apply C.independent.injective
      rw [hf, hf, hab]
    apply (B.signed.comp hi).of_abs
    intro j
    obtain ⟨l,hl⟩ := h j
    refine ⟨l,fun a => ?_⟩
    change |e j (C.vector a)| = _
    rw [hf, hl]
    rfl
end SmoothModel.OpenRealization

namespace ClassicalForm.MatrixFrame
open SmoothModel SelfDualBlocks ClassicalTits
open EvenOrthogonal.MatrixModel (mid mid' mid_ne_mid' wingBasis wingBasis_apply wingMap_apply)
attribute [local implicit_reducible] Kind.dim SplitBC.size
variable {m : ℕ} {s : Bool} {K : Type*} [RCLike K] {a : Signed (m+1)}
  {L M : Levi .even (m+1)}
local notation "Iₘ" => EvenOrthogonal.MatrixModel.Coord m

section Frames
variable [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)
  (hr : s = false → ∀ x : K, star x = x)
  (l : EvenOrthogonal.MatrixModel.Coord m → ℤ) (hl : ∀ i, l (evenPerm m s i) = -l i)

private theorem even_fixed {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup (evenMat m K) G} (F : FormLie R)
    (hp' : F.p = evenPerm m s) (hc : F.c = 1) (hσ : ∀ x, F.σ x = x)
    (hreal : s = false → ∀ x : K, star x = x) : F.FixedAxes := by
  intro i j h hi hj x
  cases s
  · simp [hσ, hc, hreal rfl]
  · rw [hp'] at hi
    change i.rev = i at hi
    have he := congrArg Fin.val hi
    rw [Fin.val_rev] at he
    simp only [SplitBC.size] at he
    omega

def orthogonalFrame : EntryFrame (orthogonalFlag m s K hp l hl).pair (read 1) :=
  (symmetric_data _ (orthogonalLie m s K hp) rfl (fun _ => rfl)
    (even_fixed _ rfl rfl (fun _ => rfl) hr)).frame

def specialFrame : EntryFrame (specialFlag m s K hp l hl).pair (read 1) :=
  (symmetric_data _ (specialLie m s K hp) rfl (fun _ => rfl)
    (even_fixed _ rfl rfl (fun _ => rfl) hr)).frame

def evenAction (g : evenO m s K) : Prop :=
  ∀ j, ∃ i, ∀ X : evenMat m K, |read 1 j ((evenModel m s K hp).full.ad g X)| = |read 1 i X|

theorem evenAction_mul {g u : evenO m s K} (hg : evenAction hp g) (hu : evenAction hp u) :
    evenAction hp (g * u) := by
  intro j
  obtain ⟨i,hi⟩ := hg j
  obtain ⟨l,hl'⟩ := hu i
  exact ⟨l, fun X => by rw [RealReductiveGroup.ad_mul, hi, hl']⟩

theorem evenAction_mono (g : evenO m s K) (he : g.val = Even.Chart.mono K a) : evenAction hp g := by
  have hb : Balanced 1 (Even.Chart.P a) (BC.Transporter.scalar K .even a) :=
    balanced_of_signs (fun _ _ => rfl) (coeff_sq K a (k := .even) (by decide))
  exact hb.ad (R := (evenModel m s K hp).full) (g := g) he

theorem epsilon_action : evenAction hp (epsilon m s K) := by
  cases s
  · have hb : Balanced 1 1 (fun i : Iₘ => if i = mid' m then (-1 : Kˣ) else 1) := by
      apply balanced_of_signs (fun _ _ => rfl)
      intro i
      split <;> simp
    exact hb.ad (R := (evenModel m false K hp).full) (g := epsilon m false K) rfl
  · have hb : Balanced 1 (Equiv.swap (mid m) (mid' m)) (1 : Iₘ → Kˣ) :=
      balanced_of_signs (fun _ _ => rfl) (fun _ => by simp)
    exact hb.ad (R := (evenModel m true K hp).full) (g := epsilon m true K) rfl

local notation "Sₑ" => specialGroup _ (evenModel m s K hp) rfl
local notation "ιₑ" => evenInclusion m s K hp
local notation "kₑ" => compactEpsilon m s K hp
variable {P Q : ParabolicPair (specialGroup _ (evenModel m s K hp) rfl)}

theorem special_moves (w : WeylLift P Q) (h : evenAction hp (specialIncl m s K w.rep)) :
    w.MovesEntries (read 1) (read 1) := by
  intro j
  obtain ⟨i,hi⟩ := h j
  exact ⟨i, fun X => by rw [← (ιₑ).ad_inc]; exact hi X⟩

def epsilonFrame (B : EntryFrame Q (read 1)) : EntryFrame (epsilonPair m s K hp Q) (read 1) :=
  (ιₑ).outerEntries kₑ B (epsilon_action (s := s) hp)

theorem epsilon_volume (w : WeylLift P Q) [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (epsilonLift m s K hp w).domain] [BorelSpace (epsilonLift m s K hp w).domain]
    (B : EntryFrame Q (read 1)) (C : EntryFrame (epsilonPair m s K hp Q) (read 1)) (r : ℝ≥0) :
    MeasurePreserving (epsilonDomain m s K hp w) (B.volume r w)
      (C.volume r (epsilonLift m s K hp w)) := by
  have h : (epsilonLift m s K hp (WeylLift.unitLift Q)).MovesEntries (read 1) (read 1) := by
    refine fun j => ⟨j, fun X => ?_⟩
    change |read 1 j ((Sₑ).ad ((epsilonTwist m s K).symm 1) X)| = _
    rw [map_one, RealReductiveGroup.ad_one]
  rw [(epsilonFrame hp B).volume_eq C r _ _ h]
  exact measurePreserving_epsilonDomain m s K hp w B.bases r (WeylLift.unitLift Q)
end Frames

section Split
variable (K) [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)

theorem split_moves (h : L.Relative M a) :
    (EvenLift.splitLift K hp h).MovesEntries (read 1) (read 1) :=
  evenAction_mono hp (a := a) (EvenLift.splitLift K hp h).rep rfl
end Split

theorem nonsplit_action (h : a.perm (Fin.last m) = Fin.last m) :
    evenAction (isPositive_ofStar_realMatrix _) (EvenLift.nonsplitTits h) := by
  unfold EvenLift.nonsplitTits
  split
  · exact evenAction_mono _ (a := a) _ rfl
  · exact evenAction_mul _ (epsilon_action _) (evenAction_mono _ (a := (swapLast (m+1)).comp a) _ rfl)

theorem nonsplit_moves (hl : EvenLift.Descends L) (ht : EvenLift.Descends M) (h : L.Relative M a) :
    (EvenLift.nonsplitLift hl ht h).MovesEntries (read 1) (read 1) :=
  nonsplit_action (EvenLift.fixes_last hl ht h)

/-- On the conjugate pair of splitting coordinates the real model already absorbs
the two square roots of the trace factor. -/
theorem nonsplit_plane (v : Iₘ → ℂ) (z : ℂ) (hz : v (mid m) = z)
    (hc : v (mid' m) = star z) :
    let u := (EvenLift.basis m).val.mulVec v
    u (mid m) = (Real.sqrt 2 : ℂ) * z.re ∧ u (mid' m) = (Real.sqrt 2 : ℂ) * z.im := by
  have hw : (wingBasis m Complex.I Complex.I_ne_zero).val.mulVec v =
      EvenOrthogonal.MatrixModel.wingMap m Complex.I v :=
    LinearMap.toMatrix'_mulVec _ _
  simp only [EvenLift.basis, Units.val_mul, ← Matrix.mulVec_mulVec, hw, EvenLift.scaling_val,
    Matrix.mulVec_diagonal, wingMap_apply, hz, hc, EvenLift.scale, (mid_ne_mid' m).symm,
    ↓reduceIte, Units.val_mk0, true_or, or_true, Complex.star_def]
  constructor
  · congr 1
    rw [div_eq_iff two_ne_zero]
    apply Complex.ext <;> simp
    ring
  · congr 1
    rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    apply Complex.ext <;> simp
    ring

end ClassicalForm.MatrixFrame
end Langlands.Endoscopy.GenericIntertwining
