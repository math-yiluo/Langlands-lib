import Langlands.Endoscopy.GenericIntertwining.AlignedWalls
import Langlands.Endoscopy.GenericIntertwining.UnramifiedAction

/-! # Specializing the aligned wall calculations in the two Weyl models -/

noncomputable section
open Filter Topology
open scoped Classical ComplexConjugate

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureSpectral
open ClassicalTits ClassicalWeight Aubert.General ArthurNormalization
open InversionProduct SignedPermutation ClassicalTable SameLeviFamily RationalWeyl

universe u v
variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K : Subgroup G} {D P : Parabolic G} {w : Lift D P}

/-- A holomorphic correction equal to one at zero does not alter
the normalized functional equation, even when the coefficient has a pole. -/
theorem Lift.JacquetLine.whittaker_of_unit [MeasurableSpace G]
    {π : ℂ → Representation ℂ D.M V} {S : Set (LeviParabolic D.M)}
    {J : ∀ z, SameLeviFamily D.M (π z)} {R : SameLeviFamily D.M (π 0)}
    {r : ℂ → LeviParabolic D.M → LeviParabolic D.M → ℂ} {c a κ : ℂ → ℂ}
    (y : w.JacquetLine K π) (hw : w.rep ∈ K) (h₁ : D.toLevi ∈ S) (h₂ : w.pullback ∈ S)
    (he : D.toLevi.UpToUnit w.pullback π (fun z => J z D.toLevi w.pullback)
      (fun z => (y.Ω z).val) y.pulledTarget c)
    (hp : Tendsto (c * a) (𝓝[≠] (0 : ℂ)) (𝓝 1))
    (hR : IsNormalizedValue K S π J r 0 R) (hκ : AnalyticAt ℂ κ 0)
    (hr : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z * (κ z * (r z D.toLevi w.pullback)⁻¹) = 1) :
    w.WhittakerEquation (π 0) (w.normalizedOperator (π 0) R (κ 0)) (y.Ω 0) (y.Ωw 0) := by
  obtain ⟨b, hb, hb₀, he⟩ := he
  obtain ⟨L, ha, hL, U, hu, O, ho, _, hd, hn⟩ := hR
  have hlim : Tendsto b (𝓝[≠] (0 : ℂ)) (𝓝 1) := hb₀ ▸ hb.continuousAt.continuousWithinAt
  have heq : w.normalizedOperator (π 0) (L 0) (κ 0) = w.normalizedOperator (π 0) R (κ 0) := by
    unfold Lift.normalizedOperator
    rw [hL _ h₁ _ h₂]
  rw [← heq]
  apply LinearMap.ext
  intro f₀
  obtain ⟨f, hf, rfl⟩ := y.source.lifts f₀
  have hval := y.analytic hw h₁ h₂ ha hκ f hf
  have hsrc := y.source.analytic f hf 0 y.source.zero
  have ht : 1 * (1 * (y.Ωw 0).val (w.normalizedOperator (π 0) (L 0) (κ 0) (f 0))) =
      (y.Ω 0).val (f 0) := by
    refine tendsto_nhds_unique_of_frequently_eq
      (hlim.mul (hp.mul hval.continuousAt.continuousWithinAt))
      hsrc.continuousAt.continuousWithinAt ?_
    refine ((frequent_open hu ho hd).and_eventually (he.and hr)).mono ?_
    rintro z ⟨hz, htest, hscale⟩
    have hv : a z • w.normalizedOperator (π z) (L z) (κ z) (f z) =
        w.normalizedOperator (π z) (J z) 1 (f z) := by
      rw [normalized_smul (L z) (J z) _ _ (hn z hz _ h₁ _ h₂), ← mul_smul, hscale, one_smul]
    have hh := congrArg (y.Ωw z).val hv
    rw [map_smul, smul_eq_mul] at hh
    change _ = (y.Ωw z).val ((1 : ℂ) •
      w.transports_pullback.conjugator.left (π z) (J z D.toLevi w.pullback (f z))) at hh
    rw [one_smul] at hh
    change b z * ((c z * a z) * (y.Ωw z).val
      (w.normalizedOperator (π z) (L z) (κ z) (f z))) = _
    rw [mul_assoc (c z), hh]
    exact htest (f z)
  rw [one_mul, one_mul] at ht
  exact ht

namespace PairAssembly.WeylWeights

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ}
    {d : Direction m} {l : List (Root m)} {k : Type*} [Field k]
    {ι : Type*} [Fintype ι] {η : Type*} {σ : SignedPermutation m}
    {π : Representation ℂ D.M V} {A : D.M →* _root_.Multiplicative (ι → ℤ)} {q : ℝ}
    {B : LeviParabolic D.M → Type*} [∀ Q, NormedAddCommGroup (B Q)] [∀ Q, InnerProductSpace ℂ (B Q)]

namespace ReflectedLine
variable [MeasurableSpace G] {E : Extension F} {x : PairAssembly.{u,v} F E m}
    {W : x.WeylWeights w d l k ι η} {T : ∀ z, SameLeviFamily D.M (W.twists π A q z)}

theorem ordinary_of_aligned (b : W.ReflectedLine K π A q T B)
    (y : w.JacquetLine K (W.twists π A q)) (hw : w.rep ∈ K)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (a : W.AlignedWalls K (W.twists π A q) T (fun z => (y.Ω z).val) y.pulledTarget) :
    w.WhittakerEquation (W.twists π A q 0) (W.ambientOperator K (W.twists π A q) T)
      (y.Ω 0) (y.Ωw 0) := by
  obtain ⟨h₁, h₂⟩ := framed_membership w W.source W.target
  have hc := a.coefficient (fun Q hQ => (b.height Q hQ).picture π q W.twist)
    (fun Q hQ => (b.height Q hQ).regular π q W.twist (fun _ => analyticAt_const.mul analyticAt_id))
    b.meromorphic hL
  unfold ambientOperator
  rw [← W.correction_zero]
  exact y.whittaker_of_unit hw h₁ h₂ hc (x.factors.table.limit d h.stable hl he)
    (isNormalizedValue_choice b.exists_value) W.analytic W.ambient_cancellation

theorem exceptional_of_aligned {D' : Parabolic G} {ε : Conjugator D D'} {w₀ : Lift D D}
    {W : x.WeylWeights w₀ d l k ι η} {T : ∀ z, SameLeviFamily D.M (W.twists π A q z)}
    (b : W.ReflectedLine K π A q T B)
    (y : (ε.residual w₀).JacquetLine K (fun z => ε.toLift.act (W.twists π A q z)))
    (hε : ε.rep ∈ K) (hw : w₀.rep ∈ K)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (a : let hp := (framed_membership w₀ W.source W.target).1
         let hi := ((b.height _ hp).picture π q W.twist).iwasawa
         let Y := ε.jacquetBack w₀ y hε hi
         W.AlignedWalls K (W.twists π A q) T (fun z => (Y.Ω z).val) Y.pulledTarget) :
    w₀.ExceptionalEquation ε (W.twists π A q 0) (W.ambientOperator K (W.twists π A q) T)
      (y.Ω 0) (ε.target w₀ (W.twists π A q 0) (y.Ωw 0)) := by
  have hp := (framed_membership w₀ W.source W.target).1
  have hi := ((b.height _ hp).picture π q W.twist).iwasawa
  exact ε.jacquetBack_equation w₀ y hε hi _
    (b.ordinary_of_aligned (ε.jacquetBack w₀ y hε hi) hw h hl he hL a)

end ReflectedLine

open ConductorExponent
variable {x : PairAssembly.{u,v} F (ConductorExponent.base F) m}
    {W : x.WeylWeights w d l k ι η} {T : ∀ z, SameLeviFamily D.M (W.twists π A q z)}

/-- Remaining inputs for using the two directions of the same wall data
to obtain both regularity and the normalized comparison over the base. -/
structure AdjacentData (W : x.WeylWeights w d l k ι η) (K : Subgroup G)
    (π : Representation ℂ D.M V) (A : D.M →* _root_.Multiplicative (ι → ℤ)) (q : ℝ)
    (T : ∀ z, SameLeviFamily D.M (W.twists π A q z))
    (B : LeviParabolic D.M → Type*) [∀ Q, NormedAddCommGroup (B Q)] [∀ Q, InnerProductSpace ℂ (B Q)]
    where
  real : ∀ i, conj (W.direction i) = W.direction i
  centered : ∀ β ∈ positiveWeights W.L, blockExponent W.wt β W.direction ≠ 0 ∧
    Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β))) ∧
    Nonempty (CenteredDecomposition (W.pair β))
  height : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.HeightData K A
  meromorphic : SameLeviFamily.MeromorphicOn K (parabolicsWithLevi W.std D.M) (W.twists π A q) T
  embed : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.toParabolic.sections (W.twists π A q 0) →ₗ[ℂ] B Q
  injective : ∀ Q hQ, Function.Injective (embed Q hQ)
  adjoint : ∀ Q hQ R hR, chamberDistance W.std D.M Q R = 1 →
    chamberDistance W.std D.M D.toLevi R = chamberDistance W.std D.M D.toLevi Q + 1 →
    ∃ s : ℂ, ∃ᶠ z in 𝓝[≠] s,
      GalleryProducts.Pairing (fun P hP => (height P hP).picture π q W.twist) embed T Q hQ R hR z

namespace AdjacentData

def reflected (b : W.AdjacentData K π A q T B)
    {u : ∀ z, Module.Dual ℂ (D.sections (W.twists π A q z))}
    {v : ∀ z, Module.Dual ℂ (w.pullback.toParabolic.sections (W.twists π A q z))}
    (a : W.AlignedWalls K (W.twists π A q) T u v) :
    W.ReflectedLine K π A q T B :=
  (a.coefficientWalls b.centered).toReflectedLine b.real b.height b.meromorphic
    b.embed b.injective b.adjoint

variable [MeasurableSpace G]

theorem ordinary (b : W.AdjacentData K π A q T B)
    (y : w.JacquetLine K (W.twists π A q)) (hw : w.rep ∈ K)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (a : W.AlignedWalls K (W.twists π A q) T (fun z => (y.Ω z).val) y.pulledTarget) :
    w.WhittakerEquation (W.twists π A q 0) (W.ambientOperator K (W.twists π A q) T)
      (y.Ω 0) (y.Ωw 0) :=
  (b.reflected a).ordinary_of_aligned y hw h hl he hL a

theorem exceptional {D' : Parabolic G} {ε : Conjugator D D'} {w₀ : Lift D D}
    {W : x.WeylWeights w₀ d l k ι η} {T : ∀ z, SameLeviFamily D.M (W.twists π A q z)}
    (b : W.AdjacentData K π A q T B)
    (y : (ε.residual w₀).JacquetLine K (fun z => ε.toLift.act (W.twists π A q z)))
    (hε : ε.rep ∈ K) (hw : w₀.rep ∈ K)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (a : let hp := (framed_membership w₀ W.source W.target).1
         let hi := ((b.height _ hp).picture π q W.twist).iwasawa
         let Y := ε.jacquetBack w₀ y hε hi
         W.AlignedWalls K (W.twists π A q) T (fun z => (Y.Ω z).val) Y.pulledTarget) :
    w₀.ExceptionalEquation ε (W.twists π A q 0) (W.ambientOperator K (W.twists π A q) T)
      (y.Ω 0) (ε.target w₀ (W.twists π A q 0) (y.Ωw 0)) :=
  (b.reflected a).exceptional_of_aligned y hε hw h hl he hL a

end AdjacentData
end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
