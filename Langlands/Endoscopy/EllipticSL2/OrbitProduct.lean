import Langlands.Endoscopy.EllipticSL2.OrbitSeparation
import Langlands.Endoscopy.EllipticSL2.TraceCharacterImage

/-! # The regular orbital quotient of SL₂ in stable and elliptic character coordinates -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact sl2_secondCountable orbitBorel
attribute [local instance high] torusTopology orbitMeasurable

private def stableRelation {X : Type*} (r : X → X → Prop) (hr : ∀ x, r x x)
    (he : ∀ {x y z}, r x z → r y z → r x y) : Setoid X where
  r := r
  iseqv := ⟨hr, fun {_ y} h => he (hr y) h, fun {_ _ z} h k => he h (he (hr z) k)⟩

private def quotientProduct {X Y : Type*} (s t : Setoid X) (c : X → Y) (P : Y → Prop)
    (hsep : ∀ x y, s.r x y ↔ t.r x y ∧ c x = c y)
    (him : ∀ x₀ y, (∃ x, t.r x x₀ ∧ c x = y) ↔ P y) : Quotient s ≃ Quotient t × Subtype P := by
  have hp (x : X) : P (c x) := (him x (c x)).mp ⟨x,t.refl x,rfl⟩
  let f : Quotient s → Quotient t × Subtype P := Quotient.lift
    (fun x => (Quotient.mk t x,⟨c x,hp x⟩)) fun x y h =>
      Prod.ext (Quotient.sound ((hsep x y).mp h).1) (Subtype.ext ((hsep x y).mp h).2)
  apply Equiv.ofBijective f
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro h
        apply Quotient.sound
        exact (hsep x y).mpr ⟨Quotient.exact (congrArg Prod.fst h),
          congrArg (fun z => z.2.val) h⟩
  · rintro ⟨x, y, hy⟩
    induction x using Quotient.inductionOn with
    | _ x =>
      obtain ⟨z,hz,he⟩ := (him x y).mpr hy
      exact ⟨Quotient.mk s z, Prod.ext (Quotient.sound hz) (Subtype.ext he)⟩

section Real

open RealSheets

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → ℝ) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure] (a t : ι → ℝˣ)

/-- Equivalence of real group tests under the regular stable orbital integrals. -/
def realStableSetoid : Setoid groupTests :=
  stableRelation (SameRealRegularIntegrals μ) (by
    intro f
    constructor
    · intro K _ _ _ _ e _ _ z hz v hv de ν hm
      rfl
    · intro δ r hr hs dc _ _ ν hw
      rfl) (fun hf hg => SameRealRegularIntegrals.trans_symm μ hf hg)

/-- The stable class and all elliptic coefficients are independent coordinates on
real group tests modulo equality of regular orbital integrals. -/
def realOrbitProduct (hd : ∀ e : ℝ, ¬ IsSquare e → ∃ i, IsSquare (e * d i)) :
    Quotient (regularOrbitSetoid μ (fun f : groupTests => f.val)) ≃
      Quotient (realStableSetoid μ) × {c // RealTransferCoefficients d a t c} :=
  quotientProduct _ _ (fun f i => characterIntegral (dt i) (realTransfer (a i) μ (dt i) (t i) f).val)
    _ (fun f g => (sameRegularOrbits_iff_real μ d dt a t hd f g).trans
      (and_congr_right fun _ => funext_iff.symm))
    (fun f₀ c => by
      rw [← exists_realTransfers_coefficients_iff μ d dt a t f₀ c]
      exact exists_congr fun _ => and_congr_right fun _ => funext_iff)

@[simp] theorem realOrbitProduct_fst (hd : ∀ e : ℝ, ¬ IsSquare e → ∃ i, IsSquare (e * d i))
    (f : groupTests) : (realOrbitProduct μ d dt a t hd (Quotient.mk _ f)).1 =
      Quotient.mk (realStableSetoid μ) f := rfl

@[simp] theorem realOrbitProduct_snd (hd : ∀ e : ℝ, ¬ IsSquare e → ∃ i, IsSquare (e * d i))
    (f : groupTests) (i : ι) : (realOrbitProduct μ d dt a t hd (Quotient.mk _ f)).2.val i =
      characterIntegral (dt i) (realTransfer (a i) μ (dt i) (t i) f).val := rfl

end Real

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance orbitProductTopology (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance orbitProductValuation (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance orbitProductLocalField (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance orbitProductCharZero (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier
attribute [local instance] LocalGalois.localNormedField LocalFieldTopology.totallyDisconnectedSpace

private local instance orbitProductProper (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

set_option maxHeartbeats 1600000

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → F.Carrier) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure]
  (ψ : ι → NontrivialAdditiveCharacter F) (t : ι → F.Carrierˣ)

/-- Equivalence of p-adic group tests under the regular stable orbital integrals. -/
def padicStableSetoid : Setoid (SchwartzBruhat (SL(2, F.Carrier))) :=
  stableRelation (SameRegularStableIntegrals μ) (by
    intro f
    constructor
    · intro K _ _ _ _ e _ _ z hz v hv de ν hm
      rfl
    · intro δ r hr hs dc _ _ ν hw
      rfl) (fun hf hg => SameRegularStableIntegrals.trans_symm μ hf hg)

/-- The stable class and all elliptic coefficients are independent coordinates on
p-adic group tests modulo equality of regular orbital integrals. -/
def padicOrbitProduct (hd : ∀ e : F.Carrier, ¬ IsSquare e → ∃ i, IsSquare (e * d i)) :
    Quotient (regularOrbitSetoid μ (fun f : SchwartzBruhat (SL(2, F.Carrier)) => ⇑f)) ≃
      Quotient (padicStableSetoid μ) × {c // PadicTransferCoefficients d ψ t c} :=
  quotientProduct _ _ (fun f i => characterIntegral (dt i) (padicTransfer (d i) (ψ i) μ (dt i) (t i) f))
    _ (fun f g => (sameRegularOrbits_iff_padic μ d dt ψ t hd f g).trans
      (and_congr_right fun _ => funext_iff.symm))
    (fun f₀ c => by
      rw [← exists_padicTransfers_coefficients_iff μ d dt ψ t f₀ c]
      exact exists_congr fun _ => and_congr_right fun _ => funext_iff)

@[simp] theorem padicOrbitProduct_fst (hd : ∀ e : F.Carrier, ¬ IsSquare e → ∃ i, IsSquare (e * d i))
    (f : SchwartzBruhat (SL(2, F.Carrier))) :
    (padicOrbitProduct μ d dt ψ t hd (Quotient.mk _ f)).1 = Quotient.mk (padicStableSetoid μ) f := rfl

@[simp] theorem padicOrbitProduct_snd (hd : ∀ e : F.Carrier, ¬ IsSquare e → ∃ i, IsSquare (e * d i))
    (f : SchwartzBruhat (SL(2, F.Carrier))) (i : ι) :
    (padicOrbitProduct μ d dt ψ t hd (Quotient.mk _ f)).2.val i =
      characterIntegral (dt i) (padicTransfer (d i) (ψ i) μ (dt i) (t i) f) := rfl

end Padic

end Langlands.Endoscopy.EllipticSL2
