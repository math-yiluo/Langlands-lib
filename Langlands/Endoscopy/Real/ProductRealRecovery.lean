import Langlands.Endoscopy.Real.ProductRealParametrize
import Langlands.Endoscopy.Real.ProductRealCoefficients
import Langlands.Endoscopy.Real.ProductRealSystem
import Langlands.Representation.RealReductive.NormOneRegularCharacterProof

/-! # Recovery of the elliptic parameter condition from oriented occurrence -/

noncomputable section
set_option autoImplicit false
open scoped Classical Topology

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open MeasureTheory RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean
open scoped RealReductive

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P Q : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) (hQ : R.IsCartanPositiveSystem 𝔥 Q)
  {τ : R.rhoCover 𝔥 Q →* ℂˣ} {Θ : R.zeroGroup → ℂ} {c : ℂ}

open TorusCocycle

local notation "Wc" => R.cartanWeylGroup 𝔥
local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "hh" => IsCompactCartan.isThetaStableCartan R ht
local notation "wm" => rhoCoverWeylMap hc hh hQ
local notation "ε" => cartanWeylSignature hc hh (P := Q)

variable {s : Shape} {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}
  {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v,w} G}
  {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {e : Index s → ℤ}

/-- Weights detected by a nonzero coefficient in the frame's own positive system. -/
def SupportedWeight (F : Frame R 𝔥 P s) (Θ : R.zeroGroup → ℂ) (e : Index s → ℤ) : Prop :=
  ∃ a, a ≠ 0 ∧ R.IsRhoCoverCoefficient 𝔥 P Θ (F.weightLift e) a

include hP hQ in
theorem supportedWeight_iff (F : Frame R 𝔥 P s) (e : Index s → ℤ) :
    F.SupportedWeight Θ e ↔
      ∃ a, a ≠ 0 ∧ R.IsRhoCoverCoefficient 𝔥 Q Θ (F.ellipticCharacter hc ht Q e) a := by
  constructor
  · rintro ⟨a,ha,h⟩
    have hb := coefficient_switch ht hP hQ h
    rw [F.weightLift_switch hc ht hP hQ] at hb
    exact ⟨_,mul_ne_zero (by simp) ha,hb⟩
  · rintro ⟨a,ha,h⟩
    have hb := coefficient_switch ht hQ hP h
    rw [F.ellipticCharacter_switch hc ht hP hQ] at hb
    exact ⟨_,mul_ne_zero (by simp) ha,hb⟩

variable {hg : R.IsGenuineRhoCoverCharacter 𝔥 Q τ}

include hP in
theorem SupportedWeight.translate (he : F.SupportedWeight Θ e)
    (hΘ : ContinuousOn Θ {g : R.zeroGroup | R.IsRegular (g : G)})
    (hf : StrongFormula Q (rhoCoverCharacterToBase hg) Θ c) :
    ∃ w : Wc, τ.comp (wm w) = F.ellipticCharacter hc ht Q e := by
  obtain ⟨a,ha,h⟩ := (F.supportedWeight_iff hc ht hP hQ e).mp he
  let σ : R.rhoCover 𝔥 Q →ₜ* ℂˣ := ⟨_,(F.ellipticCharacter_genuine (Q := Q) hc ht e).1⟩
  have hb := (hf.coefficient_iff hc ht hQ hΘ σ).mp h
  exact translate_of_coefficient_ne hc ht hQ σ (ne_of_eq_of_ne hb ha)

include hP in
theorem ellipticParameter_iff_supported (hind : LinearIndependent ℝ F.form)
    (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
    (hΘ : ContinuousOn Θ {g : R.zeroGroup | R.IsRegular (g : G)}) (hn : c ≠ 0)
    (hf : StrongFormula Q (rhoCoverCharacterToBase hg) Θ c) :
    F.EllipticParameter hc ht hQ φ τ ↔ ∃ e, OrientedSpectrum φ e ∧ F.SupportedWeight Θ e := by
  constructor
  · intro hτ
    obtain ⟨w,e,he,hw⟩ := (ellipticParameter_iff_oriented hc ht hQ h hx).mp hτ
    have hi := hτ.free hc ht hP hQ hind h hx
    let σ : R.rhoCover 𝔥 Q →ₜ* ℂˣ := ⟨_,(F.ellipticCharacter_genuine (Q := Q) hc ht e).1⟩
    exact ⟨e,he,(F.supportedWeight_iff hc ht hP hQ e).mpr
      ((hf.nonzero_iff_translate hc ht hQ hΘ hi σ hn).mpr ⟨w,hw⟩)⟩
  · rintro ⟨e,he,hs⟩
    obtain ⟨w,hw⟩ := hs.translate hc ht hP hQ hΘ hf
    exact ellipticParameter_of_oriented hc ht hQ he hw

include hP in
theorem ellipticParameter_iff_parity {C : Chamber s k} {u : Move s}
    (hu : OrientedSpectrum φ (C.exponent u)) (hind : LinearIndependent ℝ F.form)
    (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
    (hΘ : ContinuousOn Θ {g : R.zeroGroup | R.IsRegular (g : G)}) (hn : c ≠ 0)
    (hf : StrongFormula Q (rhoCoverCharacterToBase hg) Θ c) :
    F.EllipticParameter hc ht hQ φ τ ↔ ∃ v : ParityMoves u, F.SupportedWeight Θ (C.exponent v.val) := by
  rw [ellipticParameter_iff_supported hc ht hP hQ hind h hx hΘ hn hf]
  constructor
  · rintro ⟨e,he,hs⟩
    obtain ⟨v,rfl⟩ := (hu.iff_move h hx e).mp he
    exact ⟨v,hs⟩
  · rintro ⟨v,hv⟩
    exact ⟨_,(hu.iff_move h hx _).mpr ⟨v,rfl⟩,hv⟩

include hc ht in
theorem compact_zeroGroup : R.zeroGroup = ⊤ := by
  obtain ⟨E,hE⟩ := ((splitComponentProduct A G R).2.2 hI).1.2
  refine eq_top_iff.mpr fun g _ => ?_
  obtain ⟨⟨b,a⟩,rfl⟩ := E.surjective g
  have ha : (a : G) = 1 := by
    obtain ⟨X,hX,h₁⟩ := R.mem_splitComponent.mp a.property
    rw [R.lieSplitComponent_eq_bot_of_isCompactCartan ht, Submodule.mem_bot] at hX
    rw [← h₁, hX, R.exp_zero]
  rw [hE]
  change (b : G) * (a : G) ∈ R.zeroGroup
  rw [ha, mul_one]
  exact b.property

variable [μ.IsHaarMeasure]

include hc ht hP in
theorem occurrence_iff_supported (hπ : R.IsDiscreteSeriesModuloSplit μ 1 π)
    (hΘ : IsRegularCharacterFunction π 1 μ Θ) :
    DiscreteOccurrence R 𝔥 P (F.weightLift e) μ 1 π ↔ F.SupportedWeight Θ e := by
  constructor
  · intro ho
    obtain ⟨Ψ,a,hΨ,ha,S,b,he,hs,hb⟩ := ho.occurs
    have heq := (normOneRegularCharacter (compact_zeroGroup hc ht) hI μ inferInstance π 1).1 Θ Ψ hΘ hΨ
    refine ⟨a,ha,S,b,he,hs,fun y hy => ?_⟩
    have hr := isRegular_of_mem_rhoCoverRegularSet hc hh hP
      (fun _ hα => R.finrank_cartanRootSpace_eq_one hh hα) hy
    rw [heq (show y.val.1.val ∈ {g : R.zeroGroup | R.IsRegular (g : G)} from hr), hb y hy]
  · rintro ⟨a,ha,h⟩
    have hg' := F.ellipticCharacter_genuine (Q := P) hc ht e
    rw [F.ellipticCharacter_self hc ht] at hg'
    exact ⟨hπ,hg',Θ,a,hΘ,ha,h⟩

include hP in
theorem ellipticParameter_iff_family (hind : LinearIndependent ℝ F.form)
    (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
    (hπ : R.IsDiscreteSeriesModuloSplit μ 1 π) (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (hn : c ≠ 0) (hf : StrongFormula Q (rhoCoverCharacterToBase hg) Θ c) :
    F.EllipticParameter hc ht hQ φ τ ↔ F.OrientedFamily μ φ π := by
  rw [ellipticParameter_iff_supported hc ht hP hQ hind h hx hΘ.1 hn hf]
  exact exists_congr fun _ => and_congr_right fun _ => (occurrence_iff_supported hc ht hP hπ hΘ).symm

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
