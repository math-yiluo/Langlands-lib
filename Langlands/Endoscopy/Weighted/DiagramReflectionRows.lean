import Batteries.Tactic.OpenPrivate
import Langlands.Endoscopy.Weighted.DiagramWordTransport
import Langlands.Endoscopy.Weighted.DiagramNeutral
import Langlands.Endoscopy.Weighted.AdjacentWordData

/-! # Reflection cases and pinning scales of the numerical rows -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits

namespace PinnedArgument.Row
variable {E : Type*} [Field E] (e : Row)

/-- Signs on geometric and dual root values in a first-root direction. -/
def ReflectionCase (x : Eˣ) (z : ℂˣ) : Prop :=
  (x = 1 ∧ z = 1) ∨ (e.multiple ∧ x = 1 ∧ z = -1) ∨ (e.multiple ∧ x = -1 ∧ z = 1)

variable [CharZero E]

/-- Rational pinning coefficient on the positive geometric side. -/
def coefficient (E : Type*) [Field E] [CharZero E] : Eˣ :=
  Units.mk0 ((e.adjustment : E) * e.scale) (mul_ne_zero
    (by exact_mod_cast e.adjustment_pos.ne') (by exact_mod_cast e.scale_pos.ne'))

theorem coefficient_fixed (σ : E →+* E) : σ (e.coefficient E : E) = e.coefficient E := by
  simp [coefficient]

theorem coefficient_sq (hm : e.multiple) :
    e.coefficient E ^ 2 = (e.argument (1 : Eˣ) ^ exponent e.multiple) * FoldedLift.twoUnit E := by
  rw [argument_pow]
  apply Units.ext
  simp only [coefficient,Units.val_pow_eq_pow_val,Units.val_mk0,Units.val_mul,
    parameter,hm,Units.val_one,ite_true,FoldedLift.twoUnit]
  rw [mul_pow,mul_assoc,div_mul_cancel₀ _ two_ne_zero]

theorem dual_coefficient (d : ℂˣ) (hd : d ^ 2 = FoldedLift.twoUnit ℂ) :
    d ^ 2 = WeilInversion.argument e.multiple 1 * FoldedLift.twoUnit ℂ := by
  rw [WeilInversion.argument_one _ _ (Or.inl rfl),one_mul,hd]

end PinnedArgument.Row

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}
namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {U V : Type*} [CommGroup U] [CommGroup V]
  {X : TorusComplex Gal(Ω/F) U V}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W : Type} {U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z)

variable (n : R.Index → ℤ) (r : NormRoots X R)

open WeylCup
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable [TopologicalSpace U'] (u : q.DualNormRoots p Y z) [Normal F K]
  {Λ : Type} [Group Λ] {a : DiagramRootSymmetry C Λ}
  {M N M' N' : Type*} [CommGroup M] [CommGroup N] [CommGroup M'] [CommGroup N']
  {Z : TorusComplex Λ M N} {Z' : TorusComplex Λ M' N'}
  {δ : Λ →* MulAut Ωˣ} {c : a.orientation.Evaluation δ Z}
  {c' : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z'}
  {L : SignedAction W a.orientation.signs}
namespace Placement
variable {q b r u} (Dg : q.Placement b R.powers r u (L := L) (c := c) (c' := c'))
  (ε : rationalPoints S.toGrp)

/-- The actual primitive orbit used at this placed direction. -/
def rowOrbit (j : a.Pos) : DiagramRootOrbit C :=
  R.orbit (q.allPlace b (Dg.idx.symm j).val).1

omit [Normal F K] [TopologicalSpace U'] in
private theorem geom_signs (k : R.Place Ω) :
    (q.positiveNorm b ε k = 1 ↔ ((R.point ε (R.orbit k.1).χ).toMul : K) = 1) ∧
    (q.positiveNorm b ε k = -1 ↔ ((R.point ε (R.orbit k.1).χ).toMul : K) = -1) := by
  have h₁ : k.2 (R.value ε k.1) = 1 ↔ R.value ε k.1 = 1 := by
    rw [← k.2.injective.eq_iff (a := R.value ε k.1) (b := 1),map_one]
    rfl
  have h₂ : k.2 (R.value ε k.1) = -1 ↔ R.value ε k.1 = -1 := by
    rw [← k.2.injective.eq_iff (a := R.value ε k.1) (b := -1),map_neg,map_one]
    rfl
  have he : R.value ε k.1 = 1 ↔ ((R.point ε (R.orbit k.1).χ).toMul : K) = 1 := by
    rw [← R.value_eq,← (R.rootField k.1).val.injective.eq_iff,map_one]
    rfl
  have hn : R.value ε k.1 = -1 ↔ ((R.point ε (R.orbit k.1).χ).toMul : K) = -1 := by
    rw [← R.value_eq,← (R.rootField k.1).val.injective.eq_iff,map_neg,map_one]
    rfl
  constructor
  · rw [← Units.val_inj,Units.val_one,q.positiveNorm_eq]
    split <;> simp [h₁,he]
  · rw [← Units.val_inj,Units.val_neg,Units.val_one,q.positiveNorm_eq]
    split <;> simp [inv_eq_iff_eq_inv,h₂,hn]

open private Langlands.Endoscopy.Weighted.DiagramTransferRoots.Placement.test_dual from
  Langlands.Endoscopy.Weighted.DiagramPlacementRows

/-- The sign cases for a reflection can be read on the two transported
points, even when the geometric point includes a boundary shift. -/
theorem reflectionCase (v : V) (hv : r.HasValues ε v) (hz : Y.IsCycle z)
    (v₀ : N) (t₀ : M) (hv₀ : Dg.g.f₁ v = v₀ * Z.d t₀)
    (v' : N') (t : U') (hv' : z.2 = Dg.f.f₁ v' * Y.d t) (i : a.Pos) :
    (Dg.rows ε i).ReflectionCase (c.coordinates.root i v₀) (c'.coordinates.root i v') ↔
      ∃ ψ, (Dg.rowOrbit i).First (R.point ε) q.s ψ := by
  have he : c.coordinates.root i v₀ = c.coordinates.root i (Dg.g.f₁ v) := by
    rw [hv₀,map_mul,c.coordinates.kills,mul_one]
  rw [he]
  obtain ⟨k,rfl⟩ := Dg.idx.surjective i
  let l := q.allPlace b k.val
  have hg := geom_signs (q := q) (b := b) ε l
  have hd := Langlands.Endoscopy.Weighted.DiagramTransferRoots.Placement.test_dual
    (q := q) (b := b) l 1 (by simp)
  have hn := Langlands.Endoscopy.Weighted.DiagramTransferRoots.Placement.test_dual
    (q := q) (b := b) l (-1) (by simp)
  rw [Dg.positive_value ε v hv k,Dg.dual_value hz v' t hv' k,rows,rowOrbit,Equiv.symm_apply_apply]
  unfold PinnedArgument.Row.ReflectionCase
  rw [hg.1,hg.2,hd,hn]
  change (_ ∨ ((R.orbit l.1).Multipliable ∧ _) ∨ ((R.orbit l.1).Multipliable ∧ _)) ↔ _
  unfold DiagramRootOrbit.First
  constructor
  · rintro (⟨h₁,h₂⟩ | ⟨hm,h₁,h₂⟩ | ⟨hm,h₁,h₂⟩)
    · by_cases hm : (R.orbit l.1).Multipliable
      · exact ⟨_,Or.inr ⟨hm,h₂,rfl,Or.inl h₁⟩⟩
      · exact ⟨_,Or.inl ⟨h₁,rfl,Or.inl ⟨hm,h₂⟩⟩⟩
    · exact ⟨_,Or.inl ⟨h₁,rfl,Or.inr ⟨hm,h₂⟩⟩⟩
    · exact ⟨_,Or.inr ⟨hm,h₂,rfl,Or.inr h₁⟩⟩
  · rintro ⟨_,⟨h₁,_,⟨_,h₂⟩ | ⟨hm,h₂⟩⟩ | ⟨hm,h₂,_,h₁ | h₁⟩⟩
    · exact Or.inl ⟨h₁,h₂⟩
    · exact Or.inr (Or.inl ⟨hm,h₁,h₂⟩)
    · exact Or.inl ⟨h₁,h₂⟩
    · exact Or.inr (Or.inr ⟨hm,h₁,h₂⟩)

end Placement
end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
