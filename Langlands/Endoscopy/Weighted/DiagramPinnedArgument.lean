import Langlands.Endoscopy.Weighted.PinnedArgument
import Langlands.Endoscopy.Weighted.DiagramPinnedWord
import Langlands.Endoscopy.Weighted.DiagramFullProduct

/-! # Geometric inversion arguments on a descended diagram -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

open PinnedArgument

namespace DiagramRootChart

def powers (R : DiagramRootChart C K S) (i : R.Index) : ℤ := exponent (R.orbit i).Multipliable

theorem powers_odd (R : DiagramRootChart C K S) (i : R.Index) : Odd (R.powers i) := odd _

end DiagramRootChart

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

def adjustment (i : R.Index) : ℕ := if (R.orbit i).kind q.s = .squared then 2 else 1

def AdaptedData [CharZero K] (ε : rationalPoints S.toGrp) : Prop :=
  ∀ i, Adapted (R.orbit i).Multipliable (R.value ε i) (q.a i) (q.b i)
    ((R.orbit i).scale (R.value ε i)) (q.adjustment i)

end DiagramTransferRoots

namespace DiagramRootChart.NormCharacters
open DiagramTransferRoots
variable [CharZero K] (N : NormCharacters R) (e : ∀ i, N.Extension i)
  (s : D.Y →+ Additive ℂˣ) (ε : rationalPoints S.toGrp) (d : ∀ i, (R.rootField i)ˣ)

/-- At the two signs use the original denominator, everywhere else use
an antisymmetric difference of the two norm values. -/
def pinned := N.adapted e s ε (fun i => PinnedArgument.denominator (normUnit R ε i) (d i))

theorem pinned_adapted : (N.pinned e s ε d).AdaptedData ε := by
  intro i
  let z := normUnit R ε i
  let l := (R.orbit i).scaleUnit (R.value ε i)
  have h := PinnedArgument.denominator_adapted (R.orbit i).Multipliable
    ((N.pinned e s ε d).adjustment i : R.rootField i) z (d i) l
  have he : ((N.pinned e s ε d).a i : R.rootField i) =
      ((N.pinned e s ε d).adjustment i : R.rootField i) * PinnedArgument.denominator z (d i) := by
    by_cases hk : (R.orbit i).kind s = .squared <;>
      simp [pinned,adapted,roots,adjustment,RestrictedRootCase.adjusted,hk,z]
  rw [he]
  exact h

theorem pinned_signs (hs : ∀ i (h : R.Symmetric i), h.signAut (d i) = -(d i : R.rootField i)) :
    (N.pinned e s ε d).AllSigns ε := by
  have h₀ (i : R.Index) (h : R.Symmetric i) := PinnedArgument.denominator_sign
    (normUnit R ε i) (d i) h.signAut (h.reverses.involution_value ε) (hs i h)
  refine ⟨fun i h => RestrictedRootCase.adjusted_sign _ _ _ (h₀ i h),fun i h => ?_⟩
  unfold pinned
  rw [N.denominator_adapted]
  exact h₀ i h

end DiagramRootChart.NormCharacters

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {U V : Type*} [CommGroup U] [CommGroup V]
  {X : TorusComplex Gal(Ω/F) U V}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z)

variable (ε : rationalPoints S.toGrp)

/-- Evaluate the semisimple norm in the selected orientation. -/
def positiveNorm (k : R.Place Ω) : Ωˣ :=
  let x := Units.map k.2.toMonoidHom (normUnit R ε k.1)
  if q.copy b k then x⁻¹ else x

theorem positiveData_eq (a : ∀ i, (R.rootField i)ˣ) (k : R.Place Ω) :
    (b.positiveData a k : Ω) = if q.copy b k then -k.2 (a k.1) else k.2 (a k.1) := by
  unfold DiagramRootChart.CorootSystem.positiveData copy
  split
  · rfl
  · rename_i h
    by_cases ht : k.2 ∈ b.positive k.1 h <;> simp [ht,Units.coe_map]

theorem positiveNorm_eq (k : R.Place Ω) : (q.positiveNorm b ε k : Ω) =
    if q.copy b k then (k.2 (R.value ε k.1))⁻¹ else k.2 (R.value ε k.1) := by
  unfold positiveNorm
  split
  · exact Units.val_inv_eq_inv_val _
  · rfl

variable [CharZero K] [CharZero Ω]

theorem positive_adapted (h : q.AdaptedData ε) (k : R.Place Ω) :
    Adapted (R.orbit k.1).Multipliable (q.positiveNorm b ε k : Ω) (b.positiveData q.a k)
      (b.positiveData q.b k) ((R.orbit k.1).scale (R.value ε k.1)) (q.adjustment k.1) := by
  have he := Adapted.map _ _ _ _ _ _ k.2.toRingHom (h k.1)
  rw [q.positiveNorm_eq, q.positiveData_eq, q.positiveData_eq]
  simp only [map_natCast, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at he
  split
  · exact Adapted.opp _ _ _ _ _ _ he
  · exact he

theorem fullData_val (k : R.Place Ω) :
    (q.fullData b R.powers ε k : Ω) = residual (R.orbit k.1).Multipliable
      (q.positiveNorm b ε k : Ω) (b.positiveData q.a k) (b.positiveData q.b k)
      ((R.orbit k.1).scale (R.value ε k.1)) ^ R.powers k.1 := by
  have he : (q.auxLift ε k.1 : R.rootField k.1) = residual (R.orbit k.1).Multipliable
      (R.value ε k.1) (q.a k.1) (q.b k.1) ((R.orbit k.1).scale (R.value ε k.1)) :=
    residual_eq _ _ _ _ ((R.orbit k.1).scaleUnit _) _
  have hm := map_residual (R.orbit k.1).Multipliable (R.value ε k.1) (q.a k.1) (q.b k.1)
    ((R.orbit k.1).scale (R.value ε k.1)) k.2.toRingHom
  rw [← he,map_natCast] at hm
  rw [fullData,Units.val_zpow_eq_zpow_val,q.positiveNorm_eq,q.positiveData_eq,q.positiveData_eq]
  congr 1
  split
  · have hn : k.2 (R.value ε k.1) ≠ 0 := (Units.map k.2.toMonoidHom (normUnit R ε k.1)).ne_zero
    rw [residual_opp _ _ _ _ _ hn]
    change k.2 ((q.auxLift ε k.1 / normUnit R ε k.1 : (R.rootField k.1)ˣ) : R.rootField k.1) = _
    rw [Units.val_div_eq_div_val,map_div₀]
    exact congrArg (· / k.2 (R.value ε k.1)) hm
  · exact hm

/-- The group argument in the shifted pinning, and the Lie splitting
argument, both expressed on the norm coroot. -/
def groupData (k : R.Place Ω) : Ωˣ :=
  if (R.orbit k.1).Multipliable then b.positiveData q.a k ^ 2 else b.positiveData q.a k

def lieData (k : R.Place Ω) : Ωˣ :=
  if (q.positiveNorm b ε k : Ω) = 1 then
    (if (R.orbit k.1).Multipliable then b.positiveData q.b k ^ 2 else b.positiveData q.b k)
  else if (R.orbit k.1).Multipliable ∧ (q.positiveNorm b ε k : Ω) = -1 then b.positiveData q.b k
  else 1

/-- The argument remaining after geometric reduction. -/
def combinedData (k : R.Place Ω) : Ωˣ :=
  q.groupData b k * q.fullData b R.powers ε k / q.lieData b ε k

theorem combinedData_val (h : q.AdaptedData ε) (k : R.Place Ω) :
    (q.combinedData b ε k : Ω) = parameter (R.orbit k.1).Multipliable (q.positiveNorm b ε k : Ω)
      ((R.orbit k.1).scale (R.value ε k.1)) (q.adjustment k.1) := by
  have hl : (((R.orbit k.1).scale (R.value ε k.1) : ℕ) : Ω) ≠ 0 := by
    exact_mod_cast ((R.orbit k.1).scale_pos (R.value ε k.1)).ne'
  rw [combinedData,Units.val_div_eq_div_val,Units.val_mul,q.fullData_val,
    ← combine _ _ _ _ _ _ (b.positiveData q.a k).ne_zero (b.positiveData q.b k).ne_zero hl
      (q.positive_adapted b ε h k)]
  simp only [groupData,groupArg,lieData,lie,apply_ite Units.val,Units.val_pow_eq_pow_val,
    Units.val_one,DiagramRootChart.powers]

omit [CharZero K] [CharZero Ω] in
theorem special_product (σ : Gal(Ω/F)) : b.special q.a σ = b.product (q.groupData b) σ := by
  rw [DiagramRootChart.CorootSystem.special,DiagramRootChart.CorootSystem.doubleInversions,
    Finset.prod_filter,DiagramRootChart.CorootSystem.product,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hm : (R.orbit k.1).Multipliable <;> simp [groupData,hm,sq]

omit [CharZero Ω] in
theorem combined_product (σ : Gal(Ω/F)) :
    b.special q.a σ * b.product (q.fullData b R.powers ε) σ / b.product (q.lieData b ε) σ =
      b.product (q.combinedData b ε) σ := by
  rw [q.special_product,← b.product_mul]
  simp only [DiagramRootChart.CorootSystem.product,combinedData,Pi.mul_apply,map_div,
    Finset.prod_div_distrib]

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
