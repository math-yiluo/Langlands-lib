import Langlands.Endoscopy.Weighted.DiagramRootProduct

/-! # The explicit product with torsion in the individual root fields -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.DiagramRootChart
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CharZeroLocalField
open Principal TwistedConjugacy LocalDuality

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

/-- The two evaluations needed for transfer, without a rational lift of the shift. -/
structure RootShift (R : DiagramRootChart C K S) (g : rationalPoints S.toGrp) where
  torsion : ∀ i, R.rootField i
  group : ∀ i, R.rootField i
  order : ∃ n : ℕ, 0 < n ∧ (residueChar F).Coprime n ∧ ∀ i, torsion i ^ n = 1
  product : ∀ i, group i = torsion i * R.value g i

namespace RootShift
variable {g : rationalPoints S.toGrp} (v : R.RootShift g) (q : DiagramTransferRoots R)

theorem prime (i : R.Index) : PrimeToRoot (residueChar F) (v.torsion i) := by
  obtain ⟨n, -, hp, he⟩ := v.order
  exact ⟨n, (Nat.Prime.coprime_iff_not_dvd (residueChar_prime F)).mp hp, he i⟩

variable [CharZero K]

def denominator (i : R.Index) : (R.rootField i)ˣ :=
  (R.orbit i).scaleUnit (v.torsion i) * q.b i

def leading : ℂˣ := rootConstant q.factor v.torsion (v.denominator q)

variable [IsAffineHom S.toGrp.X.hom]

def lieValue (X : Additive (lieKernel S.toGrp F)) (i : R.Index) : R.rootField i :=
  rootFieldDifferential K S (R.character i) X / ((R.orbit i).scaleUnit (v.torsion i)).val

def lieProduct (X : Additive (lieKernel S.toGrp F)) : ℂ :=
  rootLinearProduct q.factor v.torsion q.b (v.lieValue X)

theorem linear_eq (X : Additive (lieKernel S.toGrp F)) :
    rootLinearProduct q.factor v.torsion (v.denominator q)
      (fun i => rootFieldDifferential K S (R.character i) X) = v.lieProduct q X := by
  unfold lieProduct rootLinearProduct
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [RootFactor.linear, lieValue, denominator, Units.val_mul, div_div]

variable [CharZero F] [IsUltrametricDist K] [CompleteSpace K] [FiniteDimensional F K]
  (hexp : TorusExponentialStatement.{0}) (hc : Continuous (algebraMap F K))
  (hs : IsSplitTorus (baseChanged F K S.toGrp)) (hb : WaldspurgerGroupBound F S.toGrp)
  (ho : 2 < residueChar F) {X : Additive (lieKernel S.toGrp F)}
  (hX : IsTopNilpotent S.toGrp X) (hg : IsLieExponential S.toGrp X g)
  (hr : ∀ i, (q.factor i).Regular (v.group i))

include hexp hc hs hb ho

theorem normalization (hperiod : ¬residueChar F ∣ T.n)
    (hu : ∀ i (z : R.rootField i), ‖z‖ = 1 → q.χ i z = 1)
    (ha : ∀ i, ‖(q.a i : R.rootField i)‖ = 1) (hb' : ∀ i, ‖(q.b i : R.rootField i)‖ = 1) :
    v.leading q = 1 ∧ typeThreeCorrection q.factor = 1 := by
  have hp (i : R.Index) : ‖(residueChar F : R.rootField i)‖ < 1 := by
    have he : ‖(residueChar F : R.rootField i)‖ = ‖(residueChar F : K)‖ :=
      congrArg norm (map_natCast (R.rootField i).val _)
    exact he.trans_lt (hexp F K hc S hs hb).1
  have : ∀ i, IsUltrametricDist (R.rootField i) := fun _ => IsUltrametricDist.subtype _
  constructor
  · apply rootConstant_eq_one _ _ _ hu hp ho v.prime ha
    intro i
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
    correctedDeltaII q.factor v.group = (v.leading q : ℂ) * v.lieProduct q X := by
  have h i := rootField_exponential K S (R.character i) hexp hc hs hb hX hg
  have : ∀ i, CompleteSpace (R.rootField i) :=
    fun i => torusCharacterField_complete K S (R.character i) hc
  have : ∀ i, IsUltrametricDist (R.rootField i) := fun _ => IsUltrametricDist.subtype _
  have he : v.group = fun i => v.torsion i *
      NormedSpace.exp (rootFieldDifferential K S (R.character i) X) := by
    funext i
    rw [v.product, ← (h i).2.2]
    rfl
  rw [he, ← v.linear_eq]
  exact correctedDeltaII_factor _ _ _ _ ht (fun i => (h i).1) ho v.prime (fun i => (h i).2.1)

include hr

theorem lieProduct_ne_zero : v.lieProduct q X ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have : CompleteSpace (R.rootField i) := torusCharacterField_complete K S (R.character i) hc
  have : IsUltrametricDist (R.rootField i) := IsUltrametricDist.subtype _
  obtain ⟨hp, hx, he⟩ := rootField_exponential K S (R.character i) hexp hc hs hb hX hg
  have hn := hr i
  rw [v.product, value, he] at hn
  have hd := ((q.factor i).regular_mul_exp_iff hp ho (v.prime i) hx).mp hn
  unfold RootFactor.linear lieValue
  split
  · next ha => simp [hd ha]
  · exact one_ne_zero

variable {Γ W U V U' V' J J' Y L M : Type*} [Group Γ] [Group W]
  [CommGroup U] [CommGroup V] [CommGroup U'] [CommGroup V']
  [Group J] [Group J'] [MulDistribMulAction Γ J] [MulAction Γ Y]
  [Group L] [Group M] [MulDistribMulAction W L] [MulDistribMulAction W M]
  {C₀ : TorusComplex Γ U V} {D₀ : TorusComplex W U' V'}
  {B₀ : TwistedSpace J' Y} {π : J →* J'} {ρ : L →* M}
  (Q : TorusComplex.Pairing C₀ D₀) (t : PinnedTorus C₀ B₀ π) (Z : WeilTorus D₀ ρ)

theorem absolute_eq (ht : ∀ i, TameRootCharacter (q.χ i)) (lam₁ lamZ : ℂˣ) :
    (mwAbsolute Q t Z q.factor v.group hr lam₁ lamZ : ℂ) =
      (v.leading q : ℂ) * v.lieProduct q X * typeThreeCorrection q.factor *
        ((lam₁⁻¹ * lamZ * (Q.pair t.representative Z.representative)⁻¹ : ℂˣ) : ℂ) := by
  rw [mwAbsolute_corrected, v.corrected_eq q hexp hc hs hb ho hX hg ht]

end RootShift
end Langlands.Endoscopy.Weighted.DiagramRootChart
