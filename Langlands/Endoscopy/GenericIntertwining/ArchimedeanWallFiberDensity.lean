import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallShift

/-! # Transport of unnormalized densities off a transverse line -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean
open Langlands.LocalFactor.Archimedean.RealSwapGamma
open Filter _root_.MeasureTheory
open scoped _root_.Topology
open private product_inPicture from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallSmooth

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup}
  {p r : ℂ → P.ComplexDual} {q s : ℂ → Q.ComplexDual}
  {A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))}
  {B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))}
  {U : ∀ z, (Ind P σ (r z)).IntertwiningMap (Ind Q τ (s z))}
  {V : ∀ z, (Ind Q τ (s z)).IntertwiningMap (Ind P σ (r z))}
  {x : P.ComplexDual} {y : Q.ComplexDual} {f : ℂ → ℂ}

namespace Wall

/-- Two operator curves agree in fixed pictures off a locally discrete set.
The inducing parameters themselves may differ. -/
def SameCurve (U : ∀ z, (Ind P σ (r z)).IntertwiningMap (Ind Q τ (s z)))
    (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))) : Prop :=
  ∀ t, Along id (𝓝[≠] t) U A

theorem CompactCurve.of_sameCurve (h : CompactCurve x y A) (he : SameCurve U A) :
    CompactCurve x y U := by
  constructor
  · intro F hF L t ht
    apply (h.mero F hF L t ht).congr
    filter_upwards [he t] with z hz
    simp only [pictureCoefficient, hz z rfl x y]
  · intro t
    filter_upwards [h.regular t, eventually_eventually_nhdsWithin.mpr (he t),
      eventually_mem_nhdsWithin] with z hz hw hne
    rw [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hne)] at hw
    intro F hF L
    apply (hz F hF L).congr
    filter_upwards [hw] with u hu
    simp only [pictureCoefficient, hu u rfl x y]

theorem DensityPair.of_sameCurve (h : DensityPair x y A B f)
    (hu : SameCurve U A) (hv : SameCurve V B) : DensityPair x y U V f := by
  refine ⟨h.forward.of_sameCurve hu, h.backward.of_sameCurve hv, fun t => ?_⟩
  filter_upwards [h.scalar t, hu t, hv t] with z hz h₁ h₂
  constructor
  · intro F
    change V z (U z F) = _
    rw [← inPicture_base (A := U z), ← inPicture_base (A := V z), h₁ z rfl, h₂ z rfl]
    exact product_inPicture _ _ (U := A z) (V := B z) hz.1 F
  · intro F
    change U z (V z F) = _
    rw [← inPicture_base (A := V z), ← inPicture_base (A := U z), h₂ z rfl, h₁ z rfl]
    exact product_inPicture _ _ (U := B z) (V := A z) hz.2 F

end Wall

open Wall

variable {w : WeylLift P Q} [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain]
  {μ : Measure w.domain} {η : Measure w.inverseLift.domain}
  {H : P.splitPart} {a b' : ℂ}

namespace WeylLift

set_option maxHeartbeats 850000 in
/-- Compute a saturated pair on any curve with a surjective entire height coordinate
by testing on curves admissible for both exhaustions. -/
theorem saturatedDensity (J : w.Continuation σ μ) (K : w.inverseLift.Continuation (w.act σ) η)
    (hσ : σ.IsUnitary) (hf : w.HeightAlong H) (hb : w.inverseLift.HeightAlong (w.split.symm H))
    (hd : Differentiable ℂ (fun z => p z H)) (hs : Function.Surjective (fun z => p z H))
    (test : ∀ r : ℂ → P.ComplexDual, J.AdmissibleMap r → K.AdmissibleMap (fun z => w.parameter (r z)) →
      (∀ z, r z H = p z H) → DensityPair x y (fun z => J.value (r z))
        (fun z => w.returning (K.value (w.parameter (r z)))) f) :
    DensityPair x y (fun z => J.saturatedValue hσ hf (p z))
      (fun z => w.returning (K.saturatedValue (fun g => hσ (w.levi g)) hb (w.parameter (p z)))) f := by
  have hn : H ≠ 0 := by
    obtain ⟨z, hz⟩ := hs 1
    intro he
    simp [he] at hz
  obtain ⟨u, hu⟩ := exists_commonLine J K hn
  let r := P.wallLine H u ∘ (fun z => p z H)
  have hr : J.AdmissibleMap r := Continuation.admissible_comp hu.forward hd hs
  have hr' : K.AdmissibleMap (fun z => w.parameter (r z)) :=
    Continuation.admissible_comp hu.backward hd hs
  have he : ∀ z, r z H = p z H := fun z => hu.eval (p z H)
  apply (test r hr hr' he).of_sameCurve
  · exact J.saturatedValue_along hσ hf hr id p he
  · have he' (z : ℂ) : w.parameter (r (id z)) (w.split.symm H) =
        w.parameter (p z) (w.split.symm H) := by
      change r z (w.split (w.split.symm H)) = p z (w.split (w.split.symm H))
      rw [w.split.apply_symm_apply, he]
    exact fun t => (K.saturatedValue_along (fun g => hσ (w.levi g)) hb hr' id
      (fun z => w.parameter (p z)) he' t).identify (w.inverse_act σ)
        (fun z => w.inverse_parameter (p z)) (fun z => w.inverse_parameter (r z))

end WeylLift

namespace Wall

variable [BorelSpace w.domain] [BorelSpace w.inverseLift.domain]
  (J : w.Continuation σ μ) (K : w.inverseLift.Continuation (w.act σ) η)

set_option maxHeartbeats 850000 in
theorem RealKernel.CotangentChart.saturated {r : RealKernel.Rotation R} {e : Fin 2}
    (c : RealKernel.CotangentChart w μ r H)
    (c' : RealKernel.CotangentChart w.inverseLift η r (-w.split.symm H))
    (hw : w.rep = 1) (h : r.HalfTurn σ e) (hσ : σ.IsUnitary)
    (hadm : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hf : w.HeightAlong H) (hb : w.inverseLift.HeightAlong (w.split.symm H))
    (ha : a ≠ 0) (hp : ∀ z, p z H = a * z + b') (x : P.ComplexDual) (y : Q.ComplexDual) :
    DensityPair x y (fun z => J.saturatedValue hσ hf (p z))
      (fun z => w.returning (K.saturatedValue (fun g => hσ (w.levi g)) hb (w.parameter (p z))))
      (fun z => realPair e (a * z + b')) := by
  have he : (fun z => p z H) = shift a b' ha := funext hp
  refine WeylLift.saturatedDensity J K hσ hf hb (he.symm ▸ shift_entire a b' ha)
    (he.symm ▸ (shift a b' ha).surjective) ?_
  intro r hr hr' h'
  exact c.shifted c' hw h hσ hadm hr hr' ha (fun z => (h' z).trans (hp z)) x y

open ComplexKernel in
set_option maxHeartbeats 1000000 in
theorem ComplexKernel.PlanarChart.saturated {r : SU →ₜ* R.maximalCompact} {m : ℤ}
    (c : PlanarChart w μ r H) (c' : PlanarChart w.inverseLift η r (-w.split.symm H))
    (hw : w.rep = 1) (h : CircleAction r σ m) (hσ : σ.IsUnitary)
    (hadm : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hf : w.HeightAlong H) (hb : w.inverseLift.HeightAlong (w.split.symm H))
    (ha : a ≠ 0) (hp : ∀ z, p z H / 2 = a * z + b') (x : P.ComplexDual) (y : Q.ComplexDual) :
    DensityPair x y (fun z => J.saturatedValue hσ hf (p z))
      (fun z => w.returning (K.saturatedValue (fun g => hσ (w.levi g)) hb (w.parameter (p z))))
      (fun z => inducedPair m.natAbs (a * z + b')) := by
  have h₂ : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  have he : (fun z => p z H) = shift (2 * a) (2 * b') h₂ := by
    funext z
    change p z H = 2 * a * z + 2 * b'
    rw [mul_assoc, ← mul_add, ← hp]
    ring
  refine WeylLift.saturatedDensity J K hσ hf hb (he.symm ▸ shift_entire _ _ h₂)
    (he.symm ▸ (shift _ _ h₂).surjective) ?_
  intro r hr hr' h'
  exact c.shifted c' hw h hσ hadm hr hr' ha (fun z => by rw [h', hp]) x y

end Wall

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
