import Langlands.Endoscopy.Weighted.DiagonalJetDescent
import Langlands.Endoscopy.Weighted.DiagonalInterpolation

/-! # Simultaneous equivariant jet interpolation on the two marked fibres -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Ngo InvariantCoordinates Filter PowerSeries

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} (P : DiagonalPencil k K n) (s : Bool) (N M : ℕ)

/-- Coefficient tuples on one of the marked fibres. -/
abbrev Jets := Fin N → P.FibrePoint s → K

/-- Deck transformation by pullback on the point argument. -/
def onJets : rootsOfUnity n K →* Module.End k (P.Jets s N) where
  toFun ξ :=
    { toFun := fun y j o => y j (o.translate ξ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro y
    funext j o
    exact congrArg (y j) o.translate_one
  map_mul' ξ η := by
    apply LinearMap.ext
    intro y
    funext j o
    exact congrArg (y j) (o.translate_mul ξ η)

/-- Simultaneous deck transformation on both fibres. -/
def onJetPair : rootsOfUnity n K →* Module.End k (P.Jets true N × P.Jets false M) where
  toFun ξ := (P.onJets true N ξ).prodMap (P.onJets false M ξ)
  map_one' := by ext <;> simp
  map_mul' ξ η := by ext <;> simp

variable [NeZero n]

theorem jet_zero_of_dvd {x : P.rationalPatch s} (h : P.parameter s ^ N ∣ x) :
    P.jet s N x = 0 := by
  obtain ⟨a, rfl⟩ := h
  funext j o
  rw [jet_apply, FibrePoint.atOrder_apply, map_mul, map_pow, FibrePoint.series_parameter,
    coeff_X_pow_mul', ite_eq_right (Nat.not_le_of_lt j.isLt)]
  rfl

/-- Evaluation of a pair of functions at all marked branches. -/
def jetPair : P.Pair →ₗ[k] P.Jets true N × P.Jets false M :=
  (P.jet true N).prodMap (P.jet false M)

theorem supported_jetPair : P.Supported (P.jetPair N M) N M := by
  intro z h₁ h₂
  exact Prod.ext (P.jet_zero_of_dvd true N h₁) (P.jet_zero_of_dvd false M h₂)

theorem jetPair_deck (ξ : rootsOfUnity n K) (z : P.Pair) :
    P.jetPair N M (P.onPair ξ z) = P.onJetPair N M ξ (P.jetPair N M z) := by
  apply Prod.ext
  · funext j o
    exact (o.translate_atOrder ξ j.val z.1).symm
  · funext j o
    exact (o.translate_atOrder ξ j.val z.2).symm

include P in
theorem deck_card_unit : IsUnit (Nat.card (rootsOfUnity n K) : k) := by
  rw [P.primitive.card_rootsOfUnity, isUnit_iff_ne_zero]
  intro h
  exact P.primitive.neZero'.out (by simpa using congrArg (algebraMap k K) h)

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {D : RootDatum ι U V}
  [Module.Free ℤ U] [Module.Finite ℤ U] (T : ToralGenerators k D)
  (δ : rootsOfUnity n K →* D.Aut)

local notation "I" => Fin (Module.finrank ℤ U)

/-- Rational jets that transform as the chosen generators do. -/
structure JetData (y : Fin (Module.finrank ℤ U) → P.Jets s N) : Prop where
  rational (i j) : FibrePoint.Rational (y i j)
  equivariant (ξ : rootsOfUnity n K) (i j) (o : P.FibrePoint s) :
    y i j (o.translate ξ) = ∑ l, matrix T δ ξ i l • y l j o

variable {P T δ N M}

omit [NeZero n] in
theorem JetData.compatible_pair {y : I → P.Jets true N} {z : I → P.Jets false M}
    (hy : P.JetData true N T δ y) (hz : P.JetData false M T δ z) :
    Compatible T δ (P.onJetPair N M) (fun i => (y i, z i)) := by
  intro ξ i
  apply Prod.ext
  · funext j o
    simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply]
    exact hy.equivariant ξ i j o
  · funext j o
    simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply]
    exact hz.equivariant ξ i j o

variable (P N M)

/-- The bound depends on the jet lengths and the pencil, independently of the data. -/
theorem eventually_jetSections (h : LinearAction T δ) :
    ∀ᶠ m : ℕ in atTop, ∀ (y : I → P.Jets true N) (z : I → P.Jets false M),
      P.JetData true N T δ y → P.JetData false M T δ z →
      ∃ x : I → P.Pair, Compatible T δ P.onPair x ∧ ∀ i,
        x i ∈ P.sections (m * T.degree i) ∧
        P.jet true N (x i).1 = y i ∧ P.jet false M (x i).2 = z i := by
  filter_upwards [(P.supported_jetPair N M).eventually_interpolate
    (P.jetPair_deck N M) h P.deck_card_unit] with m hm y z hy hz
  have hr (i : I) : (y i, z i) ∈ LinearMap.range (P.jetPair N M) := by
    obtain ⟨a, ha⟩ := P.exists_jet true N (y i) (hy.rational i)
    obtain ⟨b, hb⟩ := P.exists_jet false M (z i) (hz.rational i)
    exact ⟨(a, b), Prod.ext ha hb⟩
  obtain ⟨x, hx, he⟩ := hm _ (hy.compatible_pair hz) hr
  exact ⟨x, hx, fun i => ⟨(he i).1, congrArg Prod.fst (he i).2, congrArg Prod.snd (he i).2⟩⟩

end Langlands.Endoscopy.Weighted.DiagonalPencil
