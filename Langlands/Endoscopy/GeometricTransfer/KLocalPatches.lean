import Langlands.Endoscopy.GeometricTransfer.KSourceDescent
import Langlands.Endoscopy.GeometricTransfer.RealCuspGerms

/-! # From individual signed patch lifts to cuspidal K-space representatives -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram.SourceRows.EllipticChart
open SimultaneousTransfer KOrbital RealCusp

universe t
variable {K : MW.KSpace} {C : Data K} {Z : KDiagram C} {m : Z.diagram.Rows}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {D : Z.SourceRows} {X : Coordinates.{0,0,0,t} Z.diagram m} {B : X.Tori}
  {τ : SmoothInvariant C P} (A : D.EllipticChart X B τ) (patches : Set X.Patch)

/-- A finite set of patches over one parameter. Shrinking all patches
still covers every representative for sufficiently nearby parameters. -/
structure LocalPatches (u : P) where
  J : Type t
  [finite : Fintype J]
  patch : J → X.Patch
  mem : ∀ j, patch j ∈ patches
  [dim : ∀ j, FiniteDimensional ℝ (patch j).E]
  symmetry : ∀ j, (patch j).Symmetry
  cover : ∀ V : ∀ j, Set (patch j).E, (∀ j, V j ∈ 𝓝 0) →
    ∀ᶠ w in 𝓝 u, ∀ i, τ.index (X.orbit (X.rep i)) = w →
      ∃ j, ∃ x : (patch j).R, x.val ∈ V j ∧ (patch j).sign x.val ≠ 0 ∧
        X.loc ((patch j).point x) = i

namespace LocalPatches
attribute [local instance] finite dim
variable {patches} {u : P} (L : LocalPatches (τ := τ) patches u)

/-- A test representing one prescribed signed function near the origin
of one patch, vanishing near the origins of the other patches and on the
specified proper columns over a neighbourhood of the parameter. -/
def Lifts : Prop := ∀ j, ∃ U ∈ 𝓝 (0 : (L.patch j).E), ∀ f : (L.patch j).E → ℂ,
  ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U → (L.symmetry j).Transforms f →
  ∃ y : I C,
    (∀ᶠ x in 𝓝 (0 : (L.patch j).E), ∀ hx : x ∈ (L.patch j).R,
      (L.patch j).sign x * (KOrbital.invariant C).tests.eval
        (X.orbit ((L.patch j).point ⟨x, hx⟩)) y = f x) ∧
    (∀ k, k ≠ j → ∀ᶠ x in 𝓝 (0 : (L.patch k).E), ∀ hx : x ∈ (L.patch k).R,
      (KOrbital.invariant C).tests.eval (X.orbit ((L.patch k).point ⟨x, hx⟩)) y = 0) ∧
    ∀ᶠ w in 𝓝 u, ∀ q ∈ A.off, τ.index q = w → (KOrbital.invariant C).tests.eval q y = 0

variable {A L}

theorem Lifts.combined (h : L.Lifts A) {φ : X.P → ℂ} (hc : X.Covariant φ)
    (hr : ∀ d ∈ patches, d.Regular φ) :
    ∃ y : I C, (∀ j, ∀ᶠ x in 𝓝 (0 : (L.patch j).E), ∀ hx : x ∈ (L.patch j).R,
      (L.patch j).sign x ≠ 0 → (KOrbital.invariant C).tests.eval
        (X.orbit ((L.patch j).point ⟨x, hx⟩)) y = φ ((L.patch j).point ⟨x, hx⟩)) ∧
      ∀ᶠ w in 𝓝 u, ∀ q ∈ A.off, τ.index q = w → (KOrbital.invariant C).tests.eval q y = 0 := by
  classical
  choose U hU lift using h
  choose f hsm hcp hs ht he using fun j =>
    (L.symmetry j).compact hc (hr _ (L.mem j)) (hU j)
  choose y hy hz ho using fun j => lift j (f j) (hsm j) (hcp j) (hs j) (ht j)
  refine ⟨∑ j, y j, ?_, ?_⟩
  · intro j
    have hothers : ∀ᶠ x in 𝓝 (0 : (L.patch j).E), ∀ k, j ≠ k → ∀ hx : x ∈ (L.patch j).R,
        (KOrbital.invariant C).tests.eval (X.orbit ((L.patch j).point ⟨x, hx⟩)) (y k) = 0 := by
      apply eventually_all.mpr
      intro k
      by_cases hne : j = k
      · exact Eventually.of_forall fun _ h' => (h' hne).elim
      · exact (hz k j hne).mono fun _ hx _ => hx
    filter_upwards [hy j, he j, hothers] with x hx heq hv hxR hn
    rw [map_sum, Finset.sum_eq_single j (fun k _ hk => hv k (Ne.symm hk) hxR)
      (fun hj => (hj (Finset.mem_univ j)).elim)]
    apply mul_left_cancel₀ hn
    rw [hx hxR, heq hxR, Coordinates.Patch.pull, dite_eq_left hxR]
  · filter_upwards [eventually_all.mpr ho] with w hw q hq hqw
    rw [map_sum, Finset.sum_eq_zero (fun j _ => hw j q hq hqw)]

theorem Lifts.representatives (h : L.Lifts A) {φ : X.P → ℂ} (hc : X.Covariant φ)
    (hr : ∀ d ∈ patches, d.Regular φ) :
    ∃ U ∈ 𝓝 u, ∃ y : I C,
      (∀ i, τ.index (X.orbit (X.rep i)) ∈ U →
        (KOrbital.invariant C).tests.eval (X.orbit (X.rep i)) y = φ (X.rep i)) ∧
      ∀ q ∈ A.off, τ.index q ∈ U → (KOrbital.invariant C).tests.eval q y = 0 := by
  obtain ⟨y, hrep, ho⟩ := h.combined hc hr
  have ha := L.cover _ hrep
  refine ⟨_, ha.and ho, y, ?_, fun q hq hu => hu.2 q hq rfl⟩
  intro i hi
  obtain ⟨j, x, hx, hn, rfl⟩ := hi.1 i rfl
  have he := hx x.property hn
  rw [(A.conjugate _).eval, hc _ _ _ (A.related _)] at he
  exact mul_left_cancel₀ (Units.ne_zero _) he

end LocalPatches

/-- Local lifting for every parameter in the closure of the representative
image suffices for arbitrary compactly bounded data. -/
theorem germs_of_patches
    (H : ∀ u ∈ closure (Set.range fun i => τ.index (X.orbit (X.rep i))),
      ∃ L : LocalPatches (τ := τ) patches u, L.Lifts A) : A.Germs patches := by
  intro φ _ hc hr u hu
  obtain ⟨L, h⟩ := H u (closure_mono (by rintro _ ⟨i, he, _⟩; exact ⟨i, he⟩) hu)
  exact h.representatives hc hr

end Langlands.Endoscopy.GeometricTransfer.KDiagram.SourceRows.EllipticChart
