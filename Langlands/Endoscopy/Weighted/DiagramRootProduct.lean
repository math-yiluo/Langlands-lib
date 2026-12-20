import Langlands.Endoscopy.Weighted.DiagramRootDifferential
import Langlands.Endoscopy.Weighted.AbsoluteTorusFactor

/-! # The explicit root product on a diagram torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CharZeroLocalField
open Principal TwistedConjugacy LocalDuality

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

/-- Data at the representatives used for the explicit factor. `a` is the
original denominator and `b` the one used with centralizer roots. -/
structure DiagramTransferRoots (R : DiagramRootChart C K S) where
  s : D.Y →+ Additive ℂˣ
  a : ∀ i, (R.rootField i)ˣ
  χ : ∀ i, R.rootField i →*₀ ℂ
  b : ∀ i, (R.rootField i)ˣ

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

def factor (i : R.Index) : RootFactor (R.rootField i) :=
  ⟨(R.orbit i).kind q.s, q.a i, q.χ i⟩

theorem regular {g : rationalPoints S.toGrp} (hg : DiagramGroupRegular C (R.point g)) :
    ∀ i, (q.factor i).Regular (R.value g i) := R.regular hg q.s q.factor (fun _ => rfl)

variable [CharZero K] (ε : rationalPoints S.toGrp)

def denominator (i : R.Index) : (R.rootField i)ˣ :=
  (R.orbit i).scaleUnit (R.value ε i) * q.b i

/-- The constant left by the corrected explicit factor. -/
def leading : ℂˣ := rootConstant q.factor (R.value ε) (q.denominator ε)

variable [IsAffineHom S.toGrp.X.hom]

/-- Linear product with the denominators for the actual centralizer roots. -/
def lieProduct (X : Additive (lieKernel S.toGrp F)) : ℂ :=
  rootLinearProduct q.factor (R.value ε) q.b (R.lieValue ε X)

theorem linear_eq (X : Additive (lieKernel S.toGrp F)) :
    rootLinearProduct q.factor (R.value ε) (q.denominator ε)
      (fun i => rootFieldDifferential K S (R.character i) X) = q.lieProduct ε X := by
  unfold lieProduct rootLinearProduct
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [RootFactor.linear, DiagramRootChart.lieValue, denominator, Units.val_mul, div_div]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [IsUltrametricDist K] [CompleteSpace K] [FiniteDimensional F K]
  (hexp : TorusExponentialStatement.{0}) (hc : Continuous (algebraMap F K))
  (hs : IsSplitTorus (baseChanged F K S.toGrp)) (hb : WaldspurgerGroupBound F S.toGrp)
  (ho : 2 < residueChar F) {n : ℕ} (hn : ¬residueChar F ∣ n) (hε : ε ^ n = 1)
  {X : Additive (lieKernel S.toGrp F)} {g : rationalPoints S.toGrp}
  (hX : IsTopNilpotent S.toGrp X) (hg : IsLieExponential S.toGrp X g)
  (hr : DiagramGroupRegular C (R.point (ε * g)))

include hexp hc hs hb ho hn hε

theorem normalization (hperiod : ¬residueChar F ∣ T.n)
    (hu : ∀ i (z : R.rootField i), ‖z‖ = 1 → q.χ i z = 1)
    (ha : ∀ i, ‖(q.a i : R.rootField i)‖ = 1) (hb' : ∀ i, ‖(q.b i : R.rootField i)‖ = 1) :
    q.leading ε = 1 ∧ typeThreeCorrection q.factor = 1 := by
  have hp (i : R.Index) : ‖(residueChar F : R.rootField i)‖ < 1 := by
    have he : ‖(residueChar F : R.rootField i)‖ = ‖(residueChar F : K)‖ :=
      congrArg norm (map_natCast (R.rootField i).val _)
    exact he.trans_lt (hexp F K hc S hs hb).1
  have : ∀ i, IsUltrametricDist (R.rootField i) := fun _ => IsUltrametricDist.subtype _
  constructor
  · apply rootConstant_eq_one _ _ _ hu hp ho
    · exact fun i => primeToRoot_rootFieldValue K S (R.character i) hn hε
    · exact ha
    · intro i
      rw [denominator, Units.val_mul, norm_mul, (R.orbit i).scale_norm _ (hp i) hperiod,
        hb', mul_one]
  · apply Finset.prod_eq_one
    intro i _
    unfold RootFactor.correction
    split
    · apply hu
      simpa using norm_natCast_eq_one_of_not_dvd (hp i) (Nat.not_dvd_of_pos_of_lt (by decide) ho)
    · rfl

include hX hg

theorem corrected_eq (ht : ∀ i, TameRootCharacter (q.χ i)) :
    correctedDeltaII q.factor (R.value (ε * g)) = (q.leading ε : ℂ) * q.lieProduct ε X := by
  rw [← q.linear_eq]
  exact rootField_correctedDeltaII K S hexp hc hs hb hX hg ho hn hε R.character q.factor
    (q.denominator ε) ht

include hr

theorem lieProduct_ne_zero : q.lieProduct ε X ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hr' := (rootField_regular_iff K S (R.character i) hexp hc hs hb hX hg ho hn hε
    (q.factor i)).mp (q.regular hr i)
  unfold RootFactor.linear DiagramRootChart.lieValue
  split
  · next ha => simp [hr' ha]
  · exact one_ne_zero

variable {Γ W U V U' V' J J' Y L M : Type*} [Group Γ] [Group W]
  [CommGroup U] [CommGroup V] [CommGroup U'] [CommGroup V']
  [Group J] [Group J'] [MulDistribMulAction Γ J] [MulAction Γ Y]
  [Group L] [Group M] [MulDistribMulAction W L] [MulDistribMulAction W M]
  {C₀ : TorusComplex Γ U V} {D₀ : TorusComplex W U' V'}
  {B₀ : TwistedSpace J' Y} {π : J →* J'} {ρ : L →* M}
  (Q : TorusComplex.Pairing C₀ D₀) (t : PinnedTorus C₀ B₀ π) (Z : WeilTorus D₀ ρ)

/-- Absolute product, retaining the sign compensating for the division
in the type three term of the corrected explicit factor. -/
theorem absolute_eq (ht : ∀ i, TameRootCharacter (q.χ i)) (lam₁ lamZ : ℂˣ) :
    (mwAbsolute Q t Z q.factor (R.value (ε * g)) (q.regular hr) lam₁ lamZ : ℂ) =
      (q.leading ε : ℂ) * q.lieProduct ε X * typeThreeCorrection q.factor *
        ((lam₁⁻¹ * lamZ * (Q.pair t.representative Z.representative)⁻¹ : ℂˣ) : ℂ) := by
  rw [mwAbsolute_corrected, q.corrected_eq ε hexp hc hs hb ho hn hε hX hg ht]

/-- With unramified root data, normalized extended characters and a
trivial pairing, the absolute group value is the linear product. -/
theorem absolute_unramified (hperiod : ¬residueChar F ∣ T.n)
    (hu : ∀ i (z : R.rootField i), ‖z‖ = 1 → q.χ i z = 1)
    (ha : ∀ i, ‖(q.a i : R.rootField i)‖ = 1) (hb' : ∀ i, ‖(q.b i : R.rootField i)‖ = 1)
    (hpair : Q.pair t.representative Z.representative = 1) :
    (mwAbsolute Q t Z q.factor (R.value (ε * g)) (q.regular hr) 1 1 : ℂ) = q.lieProduct ε X := by
  have : ∀ i, IsUltrametricDist (R.rootField i) := fun _ => IsUltrametricDist.subtype _
  have ht (i) : TameRootCharacter (q.χ i) := by
    intro z hz
    apply hu
    have h : ‖z - 1‖ < ‖(1 : R.rootField i)‖ := by simpa using hz
    have he := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
    rwa [max_eq_right h.le, sub_add_cancel, norm_one] at he
  obtain ⟨hl, hcorr⟩ := q.normalization ε hexp hc hs hb ho hn hε hperiod hu ha hb'
  rw [q.absolute_eq ε hexp hc hs hb ho hn hε hX hg hr Q t Z ht, hl, hcorr, hpair]
  simp

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
