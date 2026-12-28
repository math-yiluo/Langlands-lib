import Langlands.Endoscopy.GenericIntertwining.BlockReturn
import Langlands.Endoscopy.GenericIntertwining.BlockChamber

noncomputable section
set_option maxHeartbeats 900000
open MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace Langlands.Endoscopy.GenericIntertwining
universe u v

namespace Lift

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D E : Parabolic G} (w : Lift D E)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ D.M V} {σ : Representation ℂ D.M W}

/-- Return an operator to an equivalent model of the inducing representation. -/
def changeCarrier (e : ρ.Equiv σ)
    (J : (D.ind σ).IntertwiningMap (E.ind (w.act σ))) :
    (D.ind ρ).IntertwiningMap (E.ind (w.act ρ)) :=
  (E.map (pullbackEquiv w.levi.symm.toMonoidHom e.symm)).comp (J.comp (D.map e))

theorem realizes_changeCarrier [MeasurableSpace w.domain] {μ : Measure w.domain}
    (e : ρ.Equiv σ) {J : (D.ind σ).IntertwiningMap (E.ind (w.act σ))}
    (h : w.Realizes σ μ J) : w.Realizes ρ μ (w.changeCarrier e J) := by
  intro f g
  obtain ⟨H, he, hi⟩ := h (D.map e f) g
  refine ⟨fun x => e.symm (H x), ?_, hi.map e.symm.toIntertwiningMap⟩
  intro y
  dsimp only
  rw [he, Parabolic.map_eval, Representation.Equiv.symm_apply_apply]

end Lift

namespace BlockLine
open GeneralLinear NormalizedIntertwining BlockModels HarmonicAnalysis

theorem Chamber.reflected {m : ℕ} {w : Equiv.Perm (Fin m)} {c : ℝ}
    {s : Fin m → ℂ} (h : Chamber w c s) :
    Chamber w⁻¹ c (fun i => -conj (s (w⁻¹ i))) := by
  rintro ⟨i, j⟩ hij
  obtain ⟨hij', hji⟩ := (mem_permutationInversions_iff _ _ _).mp hij
  have h' := h (w⁻¹ j, w⁻¹ i) ((mem_permutationInversions_iff _ _ _).mpr
    ⟨hji, by simpa using hij'⟩)
  simpa only [Complex.sub_re, Complex.neg_re, Complex.conj_re, neg_sub_neg] using h'

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean
local notation "T₀" => F.canonicalTopologicalData
local instance pairedFieldMeasurable : MeasurableSpace F.Carrier := borel _
local instance pairedFieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
local instance pairedGroupMeasurable (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _

variable {N : ℕ} {B : BlockShape N} {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}
    {d : Fin B.length → ℂ}

local notation "P₀" => Parabolic.toLevi (standard F B)
local notation "Q₀" => blockTarget F B w
local notation "A₀" => permutedShape B w
local notation "w₂" => weyl F A₀ w⁻¹
local notation "τ" => leviAction F B π
local instance pairedWeylMeasurable (A : BlockShape N) (s : Equiv.Perm (Fin A.length)) :
    MeasurableSpace (weyl F A s).domain := borel _

namespace Operators

/-- The forward rational value in the model with the original Levi. -/
def direct (X : Operators.{u,v} ν w π) (s : Fin B.length → ℂ) :
    ((standard F B).ind (τ s)).IntertwiningMap ((Q₀).toParabolic.ind (τ s)) :=
  (forwardTransport F B w).entry (atParameter X.J s)

variable (π w) in
/-- For the inverse permutation, first move to the permuted block tensor
model. After the integral, undo the tensor change and the signed product. -/
def opposite
    (Y : Operators.{u,v} (B := A₀) ν w⁻¹ (permutedBlocks w π)) (s : Fin B.length → ℂ) :
    ((Q₀).toParabolic.ind (τ s)).IntertwiningMap ((standard F B).ind (τ s)) :=
  reverseEntry F B w (τ s) ((w₂).changeCarrier (reindex F B w π s)
    (atParameter Y.J (permutedParameter w s)))

variable (X : Operators.{u,v} ν w π)
    (Y : Operators.{u,v} (B := permutedShape B w) ν w⁻¹ (permutedBlocks w π))

theorem paired_in_chamber :
    ∃ c : ℝ, ∀ s, Chamber w c s →
      PairedIntegrals (maximalCompact T₀ N) P₀ Q₀ (τ s) (τ (fun i => -conj (s i)))
        (X.direct s) (opposite π w Y (fun i => -conj (s i))) := by
  obtain ⟨a, ha⟩ := X.presentation.integral
  obtain ⟨b, hb⟩ := Y.presentation.integral
  let := ν.val.isAddHaar
  refine ⟨max a b, fun s hs => ?_⟩
  let r := fun i => -conj (s i)
  have ht : Chamber w⁻¹ b (permutedParameter w r) := (hs.mono (le_max_right _ _)).reflected
  have hj := operator_realizes F B w ν.val.measure π s (ha s (hs.mono (le_max_left _ _))).2
  have hj' := operator_realizes F A₀ w⁻¹ ν.val.measure (permutedBlocks w π)
    (permutedParameter w r) (hb _ ht).2
  apply pairedWeyl F B w ν.val.measure hj
  exact (w₂).realizes_changeCarrier (μ := weylMeasure F A₀ w⁻¹ ν.val.measure)
    (J := atParameter Y.J (permutedParameter w r)) (reindex F B w π r) hj'

theorem paired_on_line (hd : Positive w d) (hr : ∀ i, conj (d i) = d i) :
    ∃ t : ℂ, ∀ᶠ z in 𝓝[≠] t,
      PairedIntegrals (maximalCompact T₀ N) P₀ Q₀ (τ (parameter d z)) (τ (parameter d (-conj z)))
        (X.direct (parameter d z)) (opposite π w Y (parameter d (-conj z))) := by
  obtain ⟨c, hc⟩ := X.paired_in_chamber Y
  obtain ⟨t, ht⟩ := hd.chamber c
  refine ⟨t, ht.mono fun z hz => ?_⟩
  have he : parameter d (-conj z) = (fun i => -conj (parameter d z i)) := by
    funext i
    simp only [parameter, map_mul, hr, mul_neg]
  rw [he]
  exact hc _ hz

variable (ν w) in
theorem exists_paired (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      (T₀).IsTempered (π i).representation) :
    ∃ (X : Operators.{u,v} ν w π) (Y : Operators.{u,v} (B := A₀) ν w⁻¹ (permutedBlocks w π)),
      X.R.value 0 ≠ 0 ∧ Y.R.value 0 ≠ 0 ∧
      ∀ d, Positive w d → (∀ i, conj (d i) = d i) → ∃ t : ℂ, ∀ᶠ z in 𝓝[≠] t,
        PairedIntegrals (maximalCompact T₀ N) P₀ Q₀ (τ (parameter d z)) (τ (parameter d (-conj z)))
          (X.direct (parameter d z)) (opposite π w Y (parameter d (-conj z))) := by
  obtain ⟨X, hx⟩ := exists_of_tempered.{u,v} ν w hπ
  obtain ⟨Y, hy⟩ := exists_of_tempered.{u,v} (B := A₀) (π := permutedBlocks w π)
    ν w⁻¹ (fun i => hπ (w⁻¹ i))
  exact ⟨X, Y, hx, hy, fun _ => X.paired_on_line Y⟩

end Operators
end BlockLine
end Langlands.Endoscopy.GenericIntertwining
