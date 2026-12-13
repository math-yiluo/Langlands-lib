import Langlands.Shimura.Unitary.HarrisClozelArchimedeanRegularity

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.Archimedean
open Langlands.Shimura.ClozelRealPlace
open scoped CompactlySupported InnerProductSpace TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura

attribute [local instance] complexGroup_borelSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

set_option hygiene false in
local notation "G₀" => (harrisArchimedeanInvolution n I d).unitary
set_option hygiene false in
local notation "G₁" => (noncompactInvolution n).unitary
set_option hygiene false in
local notation "D" => (compactInvolution n).unitary
set_option hygiene false in
local notation "J" => {i : I // i ≠ d}
set_option hygiene false in
local notation "Kc" => harrisFactorComplement n d

variable {W : Type} [AddCommGroup W] [Module ℂ W]
  {ξK : Representation ℂ G₀ W} {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace HarrisClozelArchimedeanTests

set_option hygiene false in
local notation "FactorInv" => AlgebraInvolution ℝ (MatrixAlgebra n)

variable (σ : I → FactorInv) (hd : σ d = noncompactInvolution n)
  (hc : ∀ i : J, σ i = compactInvolution n)

private def move {α β : FactorInv} (h : α = β) (B : FactorInv → Type) (x : B β) : B α :=
  Eq.rec (motive := fun γ _ => B γ) x h.symm

private theorem move_apply {α β : FactorInv} (h : α = β) (f : β.unitary → ℂ)
    (x : α.unitary) (y : β.unitary)
    (hxy : (x : ComplexGroup n).val () = (y : ComplexGroup n).val ()) :
    move h (fun γ => γ.unitary → ℂ) f x = f y := by
  subst β
  have : x = y := Subtype.ext (Units.ext (funext fun u => by cases u; exact hxy))
  rw [this]
  rfl

private theorem move_assoc {α β : FactorInv} (h : α = β) {μ : Measure (ComplexGroup n)}
    {ν : Measure β.unitary} {φ : ComplexGroup n → ℂ} {f : β.unitary → ℂ}
    (ha : IsAssociated β μ ν φ f) :
    IsAssociated α μ (move h (fun γ => Measure γ.unitary) ν) φ
      (move h (fun γ => γ.unitary → ℂ) f) := by
  subst β
  exact ha

private theorem move_haar {α β : FactorInv} (h : α = β) (ν : Measure β.unitary)
    [ν.IsHaarMeasure] [ν.IsMulRightInvariant] :
    (move h (fun γ => Measure γ.unitary) ν).IsHaarMeasure ∧
    (move h (fun γ => Measure γ.unitary) ν).IsMulRightInvariant := by
  subst β
  exact ⟨inferInstanceAs ν.IsHaarMeasure, inferInstanceAs ν.IsMulRightInvariant⟩

variable (μU : Measure G₁) (ν : J → Measure D)

/-- The factor measures in the signature chart, independent of the tests. -/
def factorMeasure (i : I) : Measure (σ i).unitary :=
  if h : i = d then move ((congrArg σ h).trans hd) (fun γ => Measure γ.unitary) μU
  else move (hc ⟨i, h⟩) (fun γ => Measure γ.unitary) (ν ⟨i, h⟩)

omit [Fintype I] in
theorem factorMeasure_haar [μU.IsHaarMeasure] [μU.IsMulRightInvariant]
    [∀ j, (ν j).IsHaarMeasure] [∀ j, (ν j).IsMulRightInvariant] (i : I) :
    (factorMeasure σ hd hc μU ν i).IsHaarMeasure ∧
    (factorMeasure σ hd hc μU ν i).IsMulRightInvariant := by
  unfold factorMeasure
  split <;> exact move_haar _ _

variable {μU ν} {κ : I → Fin n → ℤ} {hξ : IsHarrisUnitaryDifferential ξK ξ}
  {μG : I → Measure (ComplexGroup n)}
  (tests : HarrisClozelArchimedeanTests κ hξ μG μU ν)

/-- The unitary functions paired with the twisted factors in the signature chart. -/
def unitaryFactor (i : I) : (σ i).unitary → ℂ :=
  if h : i = d then move ((congrArg σ h).trans hd) (fun γ => γ.unitary → ℂ)
    tests.unitaryAtDistinguished
  else move (hc ⟨i, h⟩) (fun γ => γ.unitary → ℂ)
    (fun u : D => (tests.definiteRep ⟨i, h⟩).character u / ((ν ⟨i, h⟩ Set.univ).toReal : ℂ))

theorem associated_factor (i : I) :
    IsAssociated (σ i) (μG i) (factorMeasure σ hd hc μU ν i)
      (tests.twistedTest i) (tests.unitaryFactor σ hd hc i) := by
  unfold factorMeasure unitaryFactor
  by_cases hi : i = d
  · subst i
    rw [dite_eq_left rfl, dite_eq_left rfl, twistedTest_distinguished]
    exact move_assoc hd tests.distinguishedPair.2.2.2.2.2.2.1
  · rw [dite_eq_right hi, dite_eq_right hi, twistedTest_of_ne _ hi]
    exact move_assoc (hc ⟨i, hi⟩) (tests.definitePair ⟨i, hi⟩).2.2.2

variable [FiniteDimensional ℂ W] [BorelSpace D] [MeasurableSpace Kc] [BorelSpace Kc]
  [∀ i, (ν i).IsHaarMeasure]

/-- The cohomological test is the product of the associated unitary factors
whenever the matrices at the individual coordinates agree. -/
theorem unitaryTest_eq_prod (g : G₀) (x : ∀ i, (σ i).unitary)
    (hx : ∀ i, (x i : ComplexGroup n).val () =
      (g : (I → Matrix (Fin n) (Fin n) ℂ)ˣ).val i) :
    tests.unitaryTest g = ∏ i : I, tests.unitaryFactor σ hd hc i (x i) := by
  let e := harrisUnitaryProductEquiv (n := n) (I := I) (d := d)
  have he := tests.unitaryTest_apply_product (e.symm g).1 (e.symm g).2
  change tests.unitaryTest (e (e.symm g)) = _ at he
  rw [e.apply_symm_apply] at he
  rw [he, Fintype.prod_eq_mul_prod_subtype_ne _ d]
  congr 1
  · unfold unitaryFactor
    rw [dite_eq_left rfl]
    exact (move_apply hd _ _ _ (hx d)).symm
  · apply Finset.prod_congr rfl
    intro j _
    unfold unitaryFactor
    rw [dite_eq_right j.property]
    symm
    apply move_apply (hc j) _ _ (harrisCompactCoordinates (e.symm g).2 j)
    exact (hx j).trans (harrisFactorComplementPart_val_of_ne g j.property).symm

end HarrisClozelArchimedeanTests
end Langlands.Shimura
