import Langlands.Endoscopy.Global.CoefficientProof
import Langlands.Endoscopy.Global.CentreCoordinatesProof
import Langlands.Endoscopy.Data.StandardOutKernelProof
import Langlands.Stabilization.Coefficient.ComparisonProof
import Langlands.Stabilization.Global.HeckeProper

/-! # Ordinary global coefficients with a locally trivial cocycle -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.Data
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Coefficient
open Langlands.Stabilization.Ordinary.Spectral DiscreteInduction
open Multiplicative Representation

namespace Langlands.Stabilization.Global.HeckeOrdinaryWeight

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}

/-- Restriction to a single place sees the full dual group and the inner action.
The local datum is standard even if the global cocycle is nontrivial. -/
theorem out (d : S.Datum) (hr : S.L.IsReductiveModel) : d.datum.outKernel = d.datum.dual := by
  let v : Place F := Sum.inl (Classical.arbitrary (NumberField.InfinitePlace F))
  let L := S.L.weilPullback (S.localization v).toMonoidHom
  let e : StandardEndoscopicDatum L := d.localizeStandard v
  have hd : e.dual = d.datum.dual := d.localize_dual v
  have ha : L.dual = S.dual := dual_weilPullback _ _
  have hr' : L.IsReductiveModel := by
    unfold MatrixLGroup.IsReductiveModel MatrixLGroup.Algebraic
    rw [ha]
    exact hr
  apply le_antisymm _ d.datum.dual_le_outKernel
  rintro x ⟨hx, y, hy, hxy⟩
  have hm : y⁻¹ * x ∈ e.dual := by
    refine StandardOutKernel.mem_dual_of_commute hr' e ?_ ?_
    · change _ ∈ L.dual
      rw [ha]
      exact S.dual.mul_mem (S.dual.inv_mem (d.datum.dual_le hy)) hx.1
    · intro z hz
      change ComplexGL S.L.untwisted.n at z
      rw [hd] at hz
      calc z * (y⁻¹ * x) = y⁻¹ * (y * z * y⁻¹) * x := by group
           _ = y⁻¹ * (x * z * x⁻¹) * x := by rw [hxy z hz]
           _ = y⁻¹ * x * z := by group
  rw [hd] at hm
  simpa using d.datum.dual.mul_mem hy hm

theorem defect (d : S.Datum) (hr : S.L.IsReductiveModel) : centralDefect d.datum = 1 := by
  unfold centralDefect
  rw [out d hr]
  exact Subgroup.relIndex_eq_one.mpr le_sup_left

private theorem ext_lattice {Y : Type} [AddCommGroup Y] [Module.Free ℤ Y] {x y : Y}
    (h : ∀ χ : Multiplicative Y →* ℂˣ, χ (ofAdd x) = χ (ofAdd y)) : x = y := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℤ (x - y)).mp
  intro f
  let a : ℂˣ := Units.mk0 2 two_ne_zero
  have e : a ^ f x = a ^ f y := h ((zpowersHom ℂˣ a).comp f.toAddMonoidHom.toMultiplicative)
  have e' : (2 : ℂ) ^ f x = 2 ^ f y := by simpa [a] using congrArg Units.val e
  rw [map_sub, sub_eq_zero]
  apply zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)
  apply Complex.ofReal_injective
  simpa using e'

private theorem free_mod_torsion (M : Type) [AddCommGroup M] [Module.Finite ℤ M] :
    Module.Free ℤ (M ⧸ Submodule.torsion ℤ M) := inferInstance

theorem theta (A : GlobalData F d.datum) : A.θ = 1 := by
  have : Module.Free ℤ A.G.splitLattice := @free_mod_torsion (Coinvariants A.G.ρ) _
    (Coinvariants.instFinite A.G.ρ)
  have hs : Function.Surjective A.G.splitMap :=
    (Submodule.torsion ℤ (Coinvariants A.G.ρ)).mkQ_surjective.comp (Coinvariants.mk_surjective A.G.ρ)
  ext x
  obtain ⟨m, rfl⟩ := hs x
  rw [A.descends]
  apply ext_lattice
  intro χ
  obtain ⟨z, hz⟩ := A.G.eval.surjective (χ.comp A.G.splitMap.toAddMonoidHom.toMultiplicative)
  obtain ⟨y, hy, hev⟩ := A.twist z
  have h : y = z := Subtype.ext (by
    change y.val = 1 * z.val * 1⁻¹ at hy
    simpa using hy)
  specialize hev m
  rw [h, hz] at hev
  exact hev.symm

theorem compare (A : GlobalData F d.datum) (hr : S.L.IsReductiveModel)
    (hc : HasDiagonalCartan d.datum.dual) :
    mwCoefficient A = arthurCoefficient A ∧ 0 < arthurCoefficient A := by
  obtain ⟨_, _, hp, _, _, _, _, _, h, _⟩ := mwArthurCoefficient A hr hc
  have hs := (arthurDeterminant A).2.2.2.2.2.2 (Or.inl (theta A))
  exact ⟨h.mpr ⟨hs.1, defect d hr⟩, hp⟩

open CoefficientProof

private theorem kernels {W : Type} [Group W] [TopologicalSpace W] {n : ℕ}
    {p q : W →* Gal(AlgebraicClosure F/F)}
    {B C : Subgroup (ComplexGL n × W)} {Z T : Subgroup (ComplexGL n)}
    (U : CentreModel p B Z) (V : CentreModel q C T)
    (hp : DenseRange p) (he : p = q) (g : ComplexGL n)
    (hZ : ∀ z ∈ Z, g * z * g⁻¹ ∈ T) (hT : ∀ z ∈ T, g⁻¹ * z * g ∈ Z)
    (hs : ∀ w, ∃ b ∈ B, b.2 = w) (hB : ∀ b ∈ B, (g * b.1 * g⁻¹, b.2) ∈ C) :
    U.kernelOrder = V.kernelOrder := by
  subst q
  exact kernelOrder_eq hp U V g hZ hT hs hB

/-- Equality of both localization kernel orders under a change of representative
and of coordinates, with a common Galois projection. -/
theorem orders {e : S.Datum} (A : GlobalData F d.datum) (B : GlobalData F e.datum)
    (hp : A.projection = B.projection) {g : ComplexGL S.L.untwisted.n}
    (hg : d.IsEquivalence e g) :
    A.G.kernelOrder = B.G.kernelOrder ∧ A.H.kernelOrder = B.H.kernelOrder := by
  obtain ⟨σ, _, hσ⟩ := d.datum.split
  constructor
  · refine kernels A.G B.G A.dense hp 1 (fun z hz => by simpa using hz)
      (fun z hz => by simpa using hz)
      (fun w => ⟨σ w, d.datum.le (hσ w).1, (hσ w).2⟩) ?_
    intro b hb
    simpa using hb
  · refine kernels A.H B.H A.dense hp g
      (fun z hz => conj_mem_centreH hg hz)
      (fun z hz => by simpa only [inv_inv] using conj_mem_centreH hg.symm hz)
      (fun w => ⟨σ w, (hσ w).1, (hσ w).2⟩) ?_
    intro b hb
    convert Setting.mem_group_of_isEquivalence hg hb using 1
    ext <;> simp

theorem arthur (A : GlobalData F d.datum) (hp : A.projection = S.projection.toMonoidHom)
    (hd : S.IsEllipticRelevant d) :
    arthurCoefficient A = S.iota (Setting.ClassesWith.mk d hd) := by
  obtain ⟨R⟩ := Setting.nonempty_realizedRepresentative centreCoordinates
    (Setting.ClassesWith.mk d hd)
  obtain ⟨g, hg⟩ : d.Equivalent R.datum := Quotient.exact R.class_eq.symm
  let B := R.realization.globalData R.property.2 R.centreG R.centreH
  obtain ⟨hG, hH⟩ := orders A B hp hg
  rw [Setting.iota_eq S.coefficientIndependence R]
  change arthurCoefficient A = arthurCoefficient B
  simp only [arthurCoefficient, k]
  rw [hG, hH, barredCentreOrder_eq hg, card_out_eq hg]

theorem weight (A : GlobalData F d.datum) (hp : A.projection = S.projection.toMonoidHom)
    (hd : S.IsEllipticRelevant d) (hr : S.L.IsReductiveModel)
    (hc : HasDiagonalCartan d.datum.dual) :
    mwCoefficient A = S.iota (Setting.ClassesWith.mk d hd) ∧
      0 < S.iota (Setting.ClassesWith.mk d hd) := by
  rw [← arthur A hp hd]
  exact compare A hr hc

universe r u

theorem proper {Idx : Type u} {A : Diagram.{r,u} F Idx} (D : HeckeDiagram A) (i : Idx)
    (c : ProperClass (A.site i).S) (B : GlobalData F (A.link i c).rep.datum.datum)
    (hp : B.projection = (A.site i).S.projection.toMonoidHom)
    (hr : (A.site i).S.L.IsReductiveModel)
    (hc : HasDiagonalCartan (A.link i c).rep.datum.datum.dual) :
    (mwCoefficient B : ℂ) = (D.proper i).iota c ∧ 0 < (A.site i).S.iota c.val := by
  have hw := weight B hp (A.link i c).rep.property hr hc
  rw [(A.link i c).rep.class_eq] at hw
  exact ⟨congrArg (fun q : ℚ => (q : ℂ)) hw.1, hw.2⟩

end Langlands.Stabilization.Global.HeckeOrdinaryWeight

namespace Langlands.Stabilization.Global

universe r u

/-- The ordinary normalization for global data with a locally trivial cocycle,
including the exact coefficient on every proper link. -/
def HeckeOrdinaryWeightStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F],
    (∀ {S : Setting F} (d : S.Datum) (A : GlobalData F d.datum),
      A.θ = 1 ∧
      (S.L.IsReductiveModel → d.datum.outKernel = d.datum.dual ∧ centralDefect d.datum = 1 ∧
        (HasDiagonalCartan d.datum.dual → mwCoefficient A = arthurCoefficient A ∧
          0 < arthurCoefficient A)) ∧
      (A.projection = S.projection.toMonoidHom → ∀ hd : S.IsEllipticRelevant d,
        arthurCoefficient A = S.iota (Setting.ClassesWith.mk d hd)) ∧
      ∀ (e : S.Datum) (B : GlobalData F e.datum), A.projection = B.projection →
        d.Equivalent e → A.G.kernelOrder = B.G.kernelOrder ∧ A.H.kernelOrder = B.H.kernelOrder) ∧
    ∀ {Idx : Type u} {A : Diagram.{r,u} F Idx} (D : HeckeDiagram A) (i : Idx)
      (c : ProperClass (A.site i).S) (B : GlobalData F (A.link i c).rep.datum.datum),
      B.projection = (A.site i).S.projection.toMonoidHom →
      (A.site i).S.L.IsReductiveModel → HasDiagonalCartan (A.link i c).rep.datum.datum.dual →
      (mwCoefficient B : ℂ) = (D.proper i).iota c ∧ 0 < (A.site i).S.iota c.val

end Langlands.Stabilization.Global
