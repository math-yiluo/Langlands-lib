import Langlands.Endoscopy.Weighted.DiagramChange
import Langlands.Endoscopy.Weighted.DiagramAdapted

/-! # Lifting the semisimple norm values to the root fields -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits

namespace RootFactor
variable {L : Type*} [NormedField L] [CharZero L] (r : RootFactor L) (z : L) (b : Lˣ)

/-- The argument after comparison with the Lie factor, including the type 3 constant. -/
def residualLift : Lˣ := Units.mk0 (r.residualArgument z b) (r.residualArgument_ne_zero z b)

theorem reversal_mul (τ : L ≃+* L) (hz : z ≠ 0) (ht : τ z = z⁻¹)
    (ha : τ r.a = -r.a.val) (hb : τ b = -b.val) (hk : r.kind = .ordinary ∨ r.kind = .doubled) :
    τ (r.residualLift z b) * z = (r.residualLift z b : L) := by
  simp only [residualLift, Units.val_mk0, residualArgument, active, argument]
  rcases hk with hk | hk
  · simp only [hk]
    by_cases h : z = 1
    · simp [h, map_div₀, ha, hb]
    simp [h, map_div₀, ha, ht]
    field_simp
    ring
  · simp only [hk]
    by_cases h : z = -1
    · simp [h, hb]
    simp [h, ht]
    field_simp
    ring

end RootFactor

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots

variable (q : DiagramTransferRoots R)

/-- Symmetric representatives on which the dual norm is nontrivial. -/
def support : Finset R.Index :=
  Finset.univ.filter fun i => R.Symmetric i ∧ (R.orbit i).dualNorm q.s ≠ 1

theorem mem_support (i : R.Index) :
    i ∈ q.support ↔ R.Symmetric i ∧ (R.orbit i).dualNorm q.s ≠ 1 := by
  simp [support]

variable [CharZero K] (ε : rationalPoints S.toGrp)

/-- A preimage of the root norm under the quotient by the sign involution
on the contributing symmetric orbits. -/
def lift (i : R.Index) : (R.rootField i)ˣ :=
  (q.factor i).residualLift (R.value ε i) (q.denominator ε i)

theorem leading_lift (ha : ∀ i, ¬R.Symmetric i → ∀ z, z ≠ 0 → q.χ i z = 1) :
    (q.leading ε : ℂ) * typeThreeCorrection q.factor =
      ∏ i ∈ q.support, q.χ i (q.lift ε i) := by
  rw [leading, rootConstant_mul_correction]
  symm
  change (∏ i ∈ q.support, (q.factor i).χ ((q.factor i).residualArgument
    (R.value ε i) (q.denominator ε i))) = _
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  by_cases h : R.Symmetric i
  · have he : (R.orbit i).dualNorm q.s = 1 :=
      Classical.byContradiction fun hn => hi ((q.mem_support i).mpr ⟨h, hn⟩)
    have hk : (q.factor i).kind = .omitted := by
      simp [factor, DiagramRootOrbit.kind, restrictedRootCase, he]
    simp [RootFactor.residualArgument, RootFactor.active, RootFactor.argument, hk]
  · exact ha i h _ ((q.factor i).residualArgument_ne_zero _ _)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] {Ω : Type} [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
  [Algebra K Ω] [IsScalarTower F K Ω]
  {W U V U' V' : Type*} [Group W] [TopologicalSpace W] [CommGroup U] [CommGroup V]
  [CommGroup U'] [CommGroup V'] {X : TorusComplex Gal(Ω/F) U V} {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (c : R.CorootSystem hp reg Q q.s z) (hz : Y.IsCycle z)

private local instance rootGalois (i : R.Index) : IsGalois (R.rootField i) Ω :=
  IsGalois.tower_top_of_isGalois F (R.rootField i) Ω

include c hz in
omit [CharZero K] in
theorem dual_neg (i : R.Index) (hi : i ∈ q.support) : (R.orbit i).dualNorm q.s = -1 := by
  obtain ⟨h, hn⟩ := (q.mem_support i).mp hi
  rw [← c.dual i h] at hn ⊢
  exact (c.symmetric i h).eval_neg hz _ hn

include c hz in
theorem lift_quotient (i : R.Index) (hi : i ∈ q.support) (h : R.Symmetric i)
    (ha : h.signAut (q.a i) = -(q.a i : R.rootField i))
    (hb : h.signAut (q.denominator ε i) = -(q.denominator ε i : R.rootField i)) :
    (q.lift ε i : R.rootField i) / h.signAut (q.lift ε i) = R.value ε i := by
  have hk : (q.factor i).kind = .ordinary ∨ (q.factor i).kind = .doubled := by
    by_cases hm : (R.orbit i).Multipliable <;>
      simp [factor, DiagramRootOrbit.kind, restrictedRootCase, q.dual_neg c hz i hi, hm]
  have hv : R.value ε i ≠ 0 := by
    intro he
    have hm := R.value_eq ε i
    rw [he] at hm
    exact (R.point ε (R.orbit i).χ).toMul.ne_zero hm.symm
  rw [div_eq_iff ((map_ne_zero h.signAut).mpr (q.lift ε i).ne_zero), mul_comm]
  exact ((q.factor i).reversal_mul _ _ h.signAut hv (h.reverses.involution_value ε) ha hb hk).symm

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
