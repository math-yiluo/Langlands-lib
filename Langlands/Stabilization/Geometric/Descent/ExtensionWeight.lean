import Langlands.Stabilization.Geometric.Descent.PermutationCentre
import Langlands.Stabilization.Geometric.Descent.OuterExtension
import Langlands.Stabilization.Coefficient.DeltaProof
import Langlands.Endoscopy.Global.CoefficientProof

/-! # The elliptic endoscopic weight in a comparison of central extensions -/

noncomputable section

namespace Langlands.Stabilization.Geometric.Descent

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Endoscopy.Global
open Endoscopy.LocalDuality Representation Multiplicative Coefficient

variable {F : Type} [Field F] [NumberField F]
  {W W' : Type} [Group W] [Group W'] [TopologicalSpace W] [TopologicalSpace W']
  {L : MatrixLGroup W} {R : MatrixLGroup W'}
  {a : W → ComplexGL L.untwisted.n} {b : W' → ComplexGL R.untwisted.n}
  {D : EndoscopicDatum L.untwisted a} {E : EndoscopicDatum R.untwisted b}
  {A : GlobalData F D} {B : GlobalData F E}

/-- The map of character modules for the inclusion of ambient into
endoscopic dual centre. Evaluation agrees as matrices in the ambient group. -/
structure DualCentreMap (A : GlobalData F D) where
  pull : IntertwiningMap A.H.ρ A.G.ρ
  matrix : ∀ z : Multiplicative A.G.M →* ℂˣ, (A.H.eval.symm
    (z.comp pull.toLinearMap.toAddMonoidHom.toMultiplicative)).val = (A.G.eval.symm z).val

namespace DualCentreMap

/-- The relative index in Arthur's coefficient is the index of the map
on fixed complex characters. -/
theorem index (f : DualCentreMap A) :
    barredCentreOrder D = (fixedDualPullback f.pull).range.index := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, _⟩ := fixedCoordinates A
  have he (t : fixedG L.untwisted) :
      (A.H.eval.symm (fixedDualPullback f.pull (u t)).val).val = t.val :=
    (f.matrix (u t).val).trans (hu t)
  have h : ((fixedG L.untwisted).subgroupOf (fixedH D)).map v.toMonoidHom =
      (fixedDualPullback f.pull).range := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨u ⟨x.val, hx⟩, Subtype.ext (A.H.eval.symm.injective (Subtype.ext ?_))⟩
      exact (he ⟨x.val, hx⟩).trans (hv x).symm
    · rintro ⟨y, rfl⟩
      obtain ⟨t, rfl⟩ := u.surjective y
      let z := fixedDualPullback f.pull (u t)
      obtain ⟨x, hx⟩ := v.surjective z
      refine ⟨x, ?_, hx⟩
      have ht : x.val = t.val := (hv x).symm.trans (by rw [hx]; exact he t)
      change x.val ∈ fixedG L.untwisted
      rw [ht]
      exact t.property
  rw [← h]
  exact (Subgroup.index_map_equiv _ v.toMulEquiv).symm

end DualCentreMap

/-- Character rows over the same induced torus, with commuting inclusions
of dual centres, and the map of endoscopic automorphism groups. -/
structure ExtensionWeight (A : GlobalData F D) (B : GlobalData F E) where
  K : Type
  [add : AddCommGroup K]
  κ : Representation ℤ Gal(AlgebraicClosure F/F) K
  G : PermutationCentre κ B.G.ρ A.G.ρ
  H : PermutationCentre κ B.H.ρ A.H.ρ
  old : DualCentreMap A
  new : DualCentreMap B
  square : ∀ x, G.p (new.pull x) = old.pull (H.p x)
  torus : ∀ k, new.pull (H.i k) = G.i k
  outer : OuterExtension D E

attribute [instance] ExtensionWeight.add

namespace ExtensionWeight

variable (P : ExtensionWeight A B)

theorem square_fixed (x : fixedDual A.G.ρ) :
    fixedDualPullback P.new.pull (fixedDualPullback P.G.p x) =
      fixedDualPullback P.H.p (fixedDualPullback P.old.pull x) := by
  apply Subtype.ext
  exact MonoidHom.ext fun y => congrArg (fun t => x.val (ofAdd t)) (P.square y.toAdd)

theorem torus_fixed (x : fixedDual B.G.ρ) :
    fixedDualPullback P.H.i (fixedDualPullback P.new.pull x) =
      fixedDualPullback P.G.i x := by
  apply Subtype.ext
  exact MonoidHom.ext fun y => congrArg (fun t => x.val (ofAdd t)) (P.torus y.toAdd)

/-- Pullback to the original fixed endoscopic centre detects exactly
the original fixed ambient centre. -/
theorem comap_range :
    (fixedDualPullback P.new.pull).range.comap (fixedDualPullback P.H.p) =
      (fixedDualPullback P.old.pull).range := by
  ext y
  constructor
  · rintro ⟨x, hx⟩
    have he : fixedDualPullback P.G.i x = 1 := by
      rw [← P.torus_fixed, hx]
      exact (P.H.exact_iff _).mpr ⟨y, rfl⟩
    obtain ⟨t, rfl⟩ := (P.G.exact_iff x).mp he
    exact ⟨t, P.H.injective ((P.square_fixed t).symm.trans hx)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, P.square_fixed x⟩

/-- Lift the common torus coordinate into the ambient centre and divide it out. -/
theorem sup_range :
    (fixedDualPullback P.H.p).range ⊔ (fixedDualPullback P.new.pull).range = ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨x, hx⟩ := P.G.surjective B.G.smooth (fixedDualPullback P.H.i y)
  let z := fixedDualPullback P.new.pull x
  have hz : fixedDualPullback P.H.i z = fixedDualPullback P.H.i y :=
    (P.torus_fixed x).trans hx
  have h : y / z ∈ (fixedDualPullback P.H.p).range :=
    (P.H.exact_iff _).mp (by rw [map_div]; exact div_eq_one.mpr hz.symm)
  have hh := Subgroup.mul_mem_sup h (show z ∈ (fixedDualPullback P.new.pull).range from ⟨x, rfl⟩)
  rwa [div_mul_cancel] at hh

include P in
theorem barred : barredCentreOrder D = barredCentreOrder E := by
  rw [P.old.index, P.new.index, ← P.comap_range, Subgroup.index_comap,
    ← Subgroup.relIndex_sup_right, P.sup_range, Subgroup.relIndex_top_right]

include P in
theorem localization : k A = k B := by
  rw [k, k, CentreModel.kernelOrder, CentreModel.kernelOrder,
    P.H.kernelOrder B.H.smooth A.H.smooth, P.G.kernelOrder B.G.smooth A.G.smooth]
  rfl

omit [TopologicalSpace W] in
private theorem untwisted (T : MatrixLGroup W) : componentOrder (kappaG T.untwisted) = 1 := by
  have he : kappaG T.untwisted = neutral (fixedG T.untwisted) := by
    apply inf_eq_left.mpr
    intro x _
    rw [Subgroup.mem_centralizer_iff]
    rintro y (rfl : y = T.untwisted.twist)
    change (1 : ComplexGL T.untwisted.n) * x = x * 1
    rw [one_mul, mul_one]
  rw [he, ← Delta.neutral_relIndex, Subgroup.relIndex_eq_one]
  exact Delta.neutral_le_neutral le_rfl

include P in
/-- Arthur II (2.2) from the centre diagram and central enlargement. -/
theorem coefficient : arthurCoefficient A = arthurCoefficient B := by
  rw [arthurCoefficient, arthurCoefficient, untwisted, untwisted, P.localization,
    P.barred, Nat.card_congr P.outer.equiv.toEquiv]

variable {S T : Setting F} {c : S.Eell} {d : T.Eell}

/-- Global coefficient data of a realized representative. -/
abbrev data (x : S.RealizedRepresentative c) :=
  x.realization.globalData x.property.2 x.centreG x.centreH

theorem iota (x : S.RealizedRepresentative c) (y : T.RealizedRepresentative d)
    (h : ExtensionWeight (data x) (data y)) : S.iota c = T.iota d := by
  rw [Setting.iota_eq S.coefficientIndependence x, Setting.iota_eq T.coefficientIndependence y]
  exact h.coefficient

end ExtensionWeight
end Langlands.Stabilization.Geometric.Descent
