import Langlands.Endoscopy.Weighted.DiagramPinnedWord

/-! # The absolute factor with the type 3 correction -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard Principal TwistedConjugacy LocalDuality StableOrbit RootCharacter

section
variable {Γ W U V U' V' J J' Y' L M : Type*} [Group Γ] [Group W] [CommGroup U] [CommGroup V]
  [CommGroup U'] [CommGroup V'] [Group J] [Group J'] [MulDistribMulAction Γ J] [MulAction Γ Y']
  [Group L] [Group M] [MulDistribMulAction W L] [MulDistribMulAction W M]
  {B : TwistedSpace J' Y'} {π : J →* J'} {ρ : L →* M}
  {X : TorusComplex Γ U V} {Y : TorusComplex W U' V'}
  (Q : TorusComplex.Pairing X Y) (t : PinnedTorus X B π) (Z : WeilTorus Y ρ)
  {I : Type*} [Fintype I] {E : I → Type*} [∀ i, Field (E i)] [∀ i, CharZero (E i)]
  (r : ∀ i, RootFactor (E i)) (ν : ∀ i, E i) (hr : ∀ i, (r i).Regular (ν i))
  (lam₁ lamZ : ℂˣ)

/-- The product of the type 3 values at two. -/
def typeThreeUnit : ℂˣ :=
  Units.mk0 (typeThreeCorrection r) (Finset.prod_ne_zero_iff.mpr fun i _ => (r i).correction_ne_zero)

/-- Divide the explicit terms in case (c) by the values at two, keeping
the geometric cochain and the two extensions unchanged. -/
def correctedAbsolute : ℂˣ :=
  mwAbsolute Q t Z r ν hr lam₁ lamZ / typeThreeUnit r

theorem correctedAbsolute_eq :
    (correctedAbsolute Q t Z r ν hr lam₁ lamZ : ℂ) =
      correctedDeltaII r ν *
        ((lam₁⁻¹ * lamZ * (Q.pair t.representative Z.representative)⁻¹ : ℂˣ) : ℂ) := by
  rw [correctedAbsolute, mwAbsolute, mul_div_right_comm, Units.val_mul, Units.val_div_eq_div_val,
    correctedDeltaII_eq]
  rfl

theorem correctedAbsolute_eq_mw_iff :
    correctedAbsolute Q t Z r ν hr lam₁ lamZ = mwAbsolute Q t Z r ν hr lam₁ lamZ ↔
      typeThreeCorrection r = 1 := by
  rw [correctedAbsolute, div_eq_iff_eq_mul]
  constructor
  · intro h
    have e : typeThreeUnit r = 1 := mul_left_cancel (h.symm.trans (mul_one _).symm)
    exact congrArg Units.val e
  · intro h
    rw [show typeThreeUnit r = 1 from Units.ext h, mul_one]

theorem correctedAbsolute_unramified (v : ∀ i, E i → ℤ)
    (hχ : ∀ i, (r i).Unramified (v i)) (h₂ : ∀ i, v i 2 = 0) :
    correctedAbsolute Q t Z r ν hr lam₁ lamZ = mwAbsolute Q t Z r ν hr lam₁ lamZ :=
  (correctedAbsolute_eq_mw_iff Q t Z r ν hr lam₁ lamZ).mpr
    (Finset.prod_eq_one fun i _ => (hχ i).correction_eq_one (h₂ i))

theorem correctedAbsolute_eq_mw_single (i : I) (hi : (r i).kind = .doubled)
    (h : ∀ j, j ≠ i → (r j).correction = 1) :
    correctedAbsolute Q t Z r ν hr lam₁ lamZ = mwAbsolute Q t Z r ν hr lam₁ lamZ ↔
      (r i).χ 2 = 1 := by
  rw [correctedAbsolute_eq_mw_iff, typeThreeCorrection, Finset.prod_eq_single_of_mem i
    (Finset.mem_univ i) (fun j _ hj => h j hj), RootFactor.correction, ite_eq_left hi]

end

namespace DiagramRootChart.CorootSystem
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] {Ω : Type} [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
  [Algebra K Ω] [IsScalarTower F K Ω]
  {W U V U' V' : Type*} [Group W] [TopologicalSpace W] [CommGroup U] [CommGroup V]
  [CommGroup U'] [CommGroup V'] {X : TorusComplex Gal(Ω/F) U V} {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  {s : D.Y →+ Additive ℂˣ} [CharZero K]
  (N : R.NormCharacters) (e : ∀ i, N.Extension i) (a c : ∀ i, (R.rootField i)ˣ)

/-- The ratio on this row is two in the multipliable case and one otherwise. -/
def NonNormRow (R : DiagramRootChart C K S) (s : D.Y →+ Additive ℂˣ) (i : R.Index) : Prop :=
  (R.orbit i).dualNorm s ≠ 1 ∧ ∃ h : R.Symmetric i,
    R.typeThreeRatios.scalar i h ∉ (relativeNorm h.signAut h.involutive).range

include N in
theorem correction_row (b : R.CorootSystem hp reg Q s z) (hz : Y.IsCycle z) (i : R.Index) :
    ((N.roots e s a c).factor i).correction = if NonNormRow R s i then -1 else 1 := by
  rw [← b.pair_two hz N e a c]
  by_cases h : R.Symmetric i
  · rw [b.pair_symmetric R.typeThreeRatios hz N i h]
    by_cases hd : (R.orbit i).dualNorm s = 1
    · simp [NonNormRow, hd]
    let u := R.typeThreeRatios.scalar i h
    have he : NonNormRow R s i ↔ N.character i h u ≠ 1 := by
      rw [ne_eq, N.kernel]
      exact ⟨fun ⟨_, _, he⟩ => he, fun he => ⟨hd, h, he⟩⟩
    rw [ite_eq_right hd]
    change (N.character i h u : ℂ) = _
    split
    · rename_i hn
      have hsq : N.character i h u ^ 2 = 1 := by
        rw [← map_pow]
        exact (N.kernel i h _).mpr ⟨u.val, relativeNorm_fixed h.signAut h.involutive _⟩
      have hc : (N.character i h u : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hsq]; rfl
      exact (sq_eq_one_iff.mp hc).resolve_left (fun h' => he.mp hn (Units.ext h'))
    · rename_i hn
      rw [not_not.mp (mt he.mpr hn)]
      rfl
  · rw [b.pair_row R.typeThreeRatios hz N e i, (e i).asymmetric h]
    simp [NonNormRow, h]

theorem correction_parity (b : R.CorootSystem hp reg Q s z) (hz : Y.IsCycle z) :
    typeThreeCorrection (N.roots e s a c).factor =
      (-1 : ℂ) ^ (Finset.univ.filter (NonNormRow R s)).card := by
  rw [typeThreeCorrection, Finset.prod_congr rfl
    (fun i _ => b.correction_row N e a c hz i), ← Finset.prod_filter, Finset.prod_const]

variable {J J' Y' L M : Type*} [Group J] [Group J'] [MulDistribMulAction Gal(Ω/F) J] [MulAction Gal(Ω/F) Y']
  [Group L] [Group M] [MulDistribMulAction W L] [MulDistribMulAction W M]
  {B₀ : TwistedSpace J' Y'} {π : J →* J'} {ρ : L →* M}
  (t : PinnedTorus X B₀ π) (Z : WeilTorus Y ρ)
  (b : R.CorootSystem hp reg Q s Z.representative) (hl : IsLocallyConstant t.v)

include b in
theorem sign_unit :
    typeThreeUnit (N.roots e s a c).factor = pairChange reg Q Z.cycle (b.change R.typeThreeRatios) :=
  Units.ext (b.pair_typeThree Z.cycle N e a c).symm

theorem shifted_absolute (ν : ∀ i, R.rootField i)
    (hr : ∀ i, ((N.roots e s a c).factor i).Regular (ν i)) (lam₁ lamZ : ℂˣ) :
    mwAbsolute Q (b.shifted t Z hl) Z (N.roots e s a c).factor ν hr lam₁ lamZ =
      correctedAbsolute Q t Z (N.roots e s a c).factor ν hr lam₁ lamZ := by
  have he := b.inverse_pair N Z.cycle _ _ t.cycle (b.shifted t Z hl).cycle
    (t.shift_representative reg hl _)
  have h := b.pair_sq R.typeThreeRatios Z.cycle N
  rw [pow_two] at h
  rw [correctedAbsolute, b.sign_unit N e a c Z, div_eq_mul_inv, inv_eq_of_mul_eq_one_right h,
    mwAbsolute, mwAbsolute, he]
  ac_rfl

variable {S₀ Y₀ A₀ : Type*} [Group S₀] [MulDistribMulAction Gal(Ω/F) S₀] [MulAction Gal(Ω/F) Y₀]
  [MulAction S₀ Y₀] [SMulDistribClass Gal(Ω/F) S₀ Y₀] {x₀ : MulAction.fixedPoints Gal(Ω/F) Y₀}
  [CommGroup A₀] [MulDistribMulAction Gal(Ω/F) A₀] (l : LieSplitting S₀ x₀ A₀)
  (ε : rationalPoints S.toGrp) (j : KernelTorusMap A₀ X)

theorem shifted_relative :
    (N.roots e s a c).relativeConstant Q (b.shifted t Z hl) Z l ε j =
      ((N.roots e s a c).leading ε : ℂ) *
        ((Q.pair (t.relative j l.inverse) Z.representative)⁻¹ : ℂˣ) := by
  have hl' : IsLocallyConstant (b.shifted t Z hl).v :=
    (b.change R.typeThreeRatios).property.1.mul hl
  have he := b.inverse_pair N Z.cycle _ _
    (t.relative_cycle j l.inverse l.inverse_lc (reg _ (t.relative_lc j l.inverse l.inverse_lc hl)))
    ((b.shifted t Z hl).relative_cycle j l.inverse l.inverse_lc
      (reg _ ((b.shifted t Z hl).relative_lc j l.inverse l.inverse_lc hl')))
    (t.shift_relative reg hl _ j _)
  have h := b.pair_sq R.typeThreeRatios Z.cycle N
  rw [pow_two] at h
  rw [DiagramTransferRoots.relativeConstant, he, ← b.pair_typeThree Z.cycle N e a c, mul_assoc,
    ← Units.val_mul, ← mul_assoc, h, one_mul]

end DiagramRootChart.CorootSystem
end Langlands.Endoscopy.Weighted
