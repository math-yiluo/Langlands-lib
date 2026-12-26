import Langlands.Stabilization.Ordinary.Spectral.OccurrenceSplit

/-! Regrouping the coefficient of a fixed constituent by Levi and outside label. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500

open Langlands.TraceFormula.Ordinary
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral

open LeviInputs.Level OutsideRatios

universe u v w k l r

namespace InducingSum

variable (A : InducingSum.{u,v})

def mass (x : A.Occ) : ℝ := ∑' σ, ‖A.term x σ‖

/-- Joint absolute summability before the Weyl weight. -/
structure Absolute : Prop where
  outside : ∀ x, Summable (A.term x)
  total : Summable A.mass

theorem absolute_of_finite [Finite A.Occ] (h : ∀ x, Summable (A.term x)) : A.Absolute := by
  let _ := Fintype.ofFinite A.Occ
  exact ⟨h, (hasSum_fintype A.mass).summable⟩

variable {A} {B : InducingSum.{k,l}} {T : A.Inclusion B}

theorem Inclusion.mass_eq (h : T.Discrete) : B.mass ∘ T.occ = A.mass := by
  funext x
  rw [Function.comp_apply, mass, mass, ← Inclusion.term_eq h x]
  exact ((T.outside x).injective.tsum_eq (f := fun σ => ‖B.term (T.occ x) σ‖) (by
    intro σ hn
    by_contra he
    exact hn (by simp [term, h.extra x σ he]))).symm

theorem Inclusion.absolute (h : T.Discrete) (ha : A.Absolute) : B.Absolute := by
  constructor
  · intro y
    by_cases hy : y ∈ Set.range T.occ
    · obtain ⟨x,rfl⟩ := hy
      exact ((Inclusion.hasSum_term h x _).mp (ha.outside x).hasSum).summable
    · have hz : B.term y = 0 := funext fun σ => by simp [term, h.missing y hy]
      rw [hz]
      exact summable_zero
  · rw [← T.occ.injective.summable_iff (fun y hy => by simp [mass, term, h.missing y hy]),
        Inclusion.mass_eq h]
    exact ha.total

end InducingSum

/-- At a fixed target representation, `Row M` indexes all occurrences
from the Levi `M`, including twists and constituent multiplicities. -/
structure GroupedInduction where
  Levi : Type u
  [finite : Fintype Levi]
  Row : Levi → Type v
  Label : Levi → Type w
  weight : Levi → ℂ
  disc : ∀ M, Row M → Label M → ℂ
  ratio : ∀ M, Row M → Label M → ℂ

namespace GroupedInduction

attribute [local instance] finite

variable (Y : GroupedInduction.{u,v,w})

def occurrences : InducingSum where
  Occ := Σ M, Y.Row M
  Outside x := Y.Label x.1
  weight x := Y.weight x.1
  disc x := Y.disc x.1 x.2
  factor x := Y.ratio x.1 x.2

def product (M : Y.Levi) (x : Y.Row M) (c : Y.Label M) : ℂ :=
  Y.disc M x c * Y.ratio M x c

def contribution (M : Y.Levi) : ℂ :=
  Y.weight M * ∑' c, ∑' x, Y.product M x c

def expansion : ℂ := ∑ M, Y.contribution M

theorem joint (h : Y.occurrences.Absolute) (M : Y.Levi) :
    Summable (Function.uncurry (Y.product M)) := by
  apply Summable.of_norm
  exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    ⟨fun x => (h.outside ⟨M,x⟩).norm, h.total.sigma_factor M⟩

theorem atLevi (h : Y.occurrences.Absolute) (M : Y.Levi) :
    HasSum (fun x : Y.Row M => Y.occurrences.row ⟨M,x⟩) (Y.contribution M) := by
  rw [contribution, (Y.joint h M).tsum_comm]
  exact (Y.joint h M).prod.hasSum.mul_left _

theorem hasSum (h : Y.occurrences.Absolute) :
    HasSum Y.occurrences.row Y.expansion := by
  refine (hasSum_fintype Y.contribution).sigma_of_hasSum (Y.atLevi h) (Summable.of_norm ?_)
  exact (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr
    ⟨fun M => (Y.atLevi h M).summable.norm, (hasSum_fintype _).summable⟩

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

open InducingSum

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
    {t : ℝ} {C : GlobalLabels.{r} P t} (D : OutsideData C) (N : S.Levi) (π : L.Rep N)

/-- Comparison with an expansion in Levi and outside label order.
Only the ordinary proper occurrences need an absolute estimate. -/
theorem compare {X : Type*} {d : X → ℂ} (hd : DiagonalMatch C N π d)
    {T : (proper D N π).Inclusion Y.occurrences} (h : T.Discrete)
    (ha : (proper D N π).Absolute) {a : ℂ} (he : a - ∑' σ, d σ = Y.expansion) :
    a = spectralCoefficient D N π :=
  InducingSum.compare D N π hd h (he.symm ▸ Y.hasSum (Inclusion.absolute h ha))

attribute [local instance] OutsideData.normed OutsideData.inner OutsideData.finite

/-- Extend the ratio arbitrarily by zero off the finite-order locus.
All labels with nonzero discrete coefficient are in that locus. -/
def outsideRatio {M : S.Levi} (h : M ≤ N) (ξ : L.RelativeTwists h)
    (c : (C.labels M).Label) : ℂ :=
  if hc : Satake.FiniteOrder (D.adjoint M) c then
    Satake.r D.R (D.a M) (D.adjoint M) c hc (D.a N) (D.parameter h ξ)
  else 0

theorem outsideRatio_label {M : S.Levi} (h : M ≤ N) (ξ : L.RelativeTwists h)
    (σ : C.Spherical M) :
    outsideRatio D N h ξ ((C.labels M).outside σ) = D.ratio M N σ (D.parameter h ξ) := by
  rw [outsideRatio, dite_eq_left (D.products M σ)]
  rfl

abbrev Branch (P : L.InducingFamilies.{0}) (N : S.Levi) (π : L.Rep N)
    (M : ↥(Set.Iio N)) :=
  Σ ρ : P.disc M.val, Σ ξ : L.RelativeTwists M.property.le,
    Fin ((P.constituents M.property.le ρ ξ).count π)

def ordinary : GroupedInduction where
  Levi := ↥(Set.Iio N)
  Row := Branch P N π
  Label M := (C.labels M.val).Label
  weight M := S.weight N M.val
  disc M x := (C.labels M.val).coefficient (C.classes M.val x.1)
  ratio M x := outsideRatio D N M.property.le x.2.1

def branches : (proper D N π).Occ ≃ (ordinary D N π).occurrences.Occ where
  toFun x := ⟨⟨x.val.source, lt_of_le_of_ne x.val.le x.property⟩,
    x.val.rho, x.val.twist, x.val.copy⟩
  invFun y := ⟨⟨y.1.val, y.1.property.le, y.2.1, y.2.2.1, y.2.2.2⟩, y.1.property.ne⟩
  left_inv _ := rfl
  right_inv _ := rfl

def labels : (proper D N π).Inclusion (ordinary D N π).occurrences where
  occ := (branches D N π).toEmbedding
  outside x := ⟨_, (C.labels x.val.source).label_injective (C.classes _ x.val.rho)⟩
  weight _ := rfl
  factor x σ := outsideRatio_label D N x.val.le x.val.twist σ.val

theorem discrete : (labels D N π).Discrete where
  same x σ := (C.labels x.val.source).coefficient_label (C.classes _ x.val.rho) σ
  extra x c hc := by
    by_contra hn
    apply hc
    exact ((C.labels x.val.source).support_coefficient (C.classes _ x.val.rho)).le hn
  missing y hy := False.elim (hy ((branches D N π).surjective y))

theorem spectral (ha : (proper D N π).Absolute) :
    spectralCoefficient D N π =
      diagonal C N π + (ordinary D N π).expansion := by
  symm
  apply recover
  rw [add_sub_cancel_left]
  exact (Inclusion.hasSum_row (discrete D N π) _).mpr
    ((ordinary D N π).hasSum (Inclusion.absolute (discrete D N π) ha))

/-- A finite transpose at the given constituent only requires estimates
for the outside series along the proper branches. -/
theorem spectral_finite [Finite (P.Occurrence N π)]
    (hs : ∀ x : P.Occurrence N π, x.source ≠ N →
      Summable (fun σ : C.Fibre x.rho => D.term x.le σ.val x.twist)) :
    spectralCoefficient D N π - diagonal C N π =
      ∑ M : ↥(Set.Iio N), S.weight N M.val *
        ∑' c : (C.labels M.val).Label, ∑' x : Branch P N π M,
          (C.labels M.val).coefficient (C.classes _ x.1) c *
            outsideRatio D N M.property.le x.2.1 c := by
  have : Finite (proper D N π).Occ :=
    inferInstanceAs (Finite ↥((diagonalSet P N π)ᶜ : Set _))
  have ha := (proper D N π).absolute_of_finite (fun x => hs x.val x.property)
  rw [spectral D N π ha, add_sub_cancel_left]
  rfl

end GroupedInduction
end Langlands.Stabilization.Ordinary.Spectral
