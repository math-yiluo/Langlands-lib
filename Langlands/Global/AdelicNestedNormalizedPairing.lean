import Langlands.Global.AdelicNestedSplitDensity
import Langlands.Global.AdelicNormOneQuotientIso

/-! # Normalized pairings in successive Levi coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option quotPrecheck false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints PositiveRealTorus AdelicGroupPoints.ParabolicIwasawaMeasure

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {I Q : StandardIndex F G fam.i fam.ν} (hIQ : I ≤ Q)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

local notation "M" => fam.M Q
local notation "j" => (fam.l Q ≫ fam.p Q)
local instance : IsAffineHom (fam.M Q).X.hom := (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
local notation "low" => fam.intrinsicStandardFamily Q
local notation "L" => fam.intrinsicStandardIndex Q I hIQ
local notation "Kₗ" => K.comap (map F M G j).toMonoidHom
local notation "A" => AdelicGroupPoints F G
local notation "Qₗ" => NormOneRationalQuotient F ((low).M L)
local notation "Qᵢ" => NormOneRationalQuotient F (fam.M I)
local notation "e" => fam.intrinsicNestedLeviIso Q I hIQ
local notation "dk" => compactHaarProbability F G K hK.isCompact
local notation "C[" f "," J "]" => ((f).relativeSimpleRoots J → ℝ)
local notation "splitPoint[" f "," J "," x "]" =>
  (f).relativeParabolicSplitPoint J (((f).relativeSplitCoordinatesEquiv J).symm x)

/-- The normalized restriction to the outer Levi after translating its positive split point. -/
def normalizedRelativeLeviSlice (x : C[fam,Q]) (k : K) (f : A → ℂ)
    (m : AdelicGroupPoints F M) : ℂ :=
  (fam.halfModulus Q (splitPoint[fam,Q,x] * map F M (fam.P Q) (fam.l Q) m))⁻¹ *
    f (fam.relativeSplitAdelicPoint Q x * map F M G j m * k.val)

private theorem normalizedRelativeLeviSlice_of_normOne (x : C[fam,Q]) (k : K) (f : A → ℂ)
    {m : AdelicGroupPoints F M} (hm : m ∈ normOneSubgroup F M) :
    fam.normalizedRelativeLeviSlice x k f m = (fam.halfModulus Q splitPoint[fam,Q,x])⁻¹ *
      f (fam.relativeSplitAdelicPoint Q x * map F M G j m * k.val) := by
  unfold normalizedRelativeLeviSlice halfModulus
  rw [InducedInnerProductIntegrable.parameterPower_mul,
    InducedInnerProductIntegrable.parameterPower_map_of_mem_normOne _ _ hm, mul_one]

private def mergeCompact (v : K × Kₗ) : K :=
  (⟨map F M G j v.2.val, v.2.property⟩ : K) * v.1

private theorem measurePreserving_mergeCompact
    (hKₗ : IsIwasawaCompact ((low).p (low).bot) Kₗ) :
    MeasurePreserving (fam.mergeCompact (Q := Q))
      ((dk).prod (compactHaarProbability F M Kₗ hKₗ.isCompact)) dk := by
  let dL := compactHaarProbability F M Kₗ hKₗ.isCompact
  let i (k : Kₗ) : K := ⟨map F M G j k.val, k.property⟩
  have hi : Continuous i := ((map F M G j).continuous.comp continuous_subtype_val).subtype_mk _
  have h := (MeasurePreserving.id dL).skew_product (g := fun k v => i k * v)
    ((hi.measurable.comp measurable_fst).mul measurable_snd) (Filter.Eventually.of_forall fun k =>
      (measurePreserving_mul_left dk (i k)).map_eq)
  have hs : MeasurePreserving Prod.swap ((dk).prod dL) (dL.prod dk) := Measure.measurePreserving_swap
  exact measurePreserving_snd.comp (h.comp hs)

private theorem eval_ambientPairingRepresentative (f : A → ℂ)
    (hf : ∀ (r : RationalGroupPoints F (fam.M I)) (g : A),
      f (map F (fam.M I) G (fam.l I ≫ fam.p I) (rational F (fam.M I) r) * g) = f g)
    (c : C[fam,I]) (k : K) (q : Qₗ) :
    f (fam.relativeSplitAdelicPoint I c * map F (fam.M I) G (fam.l I ≫ fam.p I)
      ((normOneQuotientIso e q).out : normOneSubgroup F (fam.M I)).val * k.val) =
    f (fam.relativeSplitAdelicPoint I c * map F (fam.M I) G (fam.l I ≫ fam.p I)
      (normOnePointsIso e (q.out : normOneSubgroup F ((low).M L))).val * k.val) := by
  let m := normOnePointsIso e (q.out : normOneSubgroup F ((low).M L))
  let Γ := rationalNormOneSubgroup F (fam.M I)
  have hq : normOneQuotientIso e q = LeftCosetSpace.mk Γ m := by
    rw [← show LeftCosetSpace.mk (rationalNormOneSubgroup F ((low).M L)) q.out = q from Quotient.out_eq q,
      normOneQuotientIso_mk]
  rw [hq]
  let Ψ (t : normOneSubgroup F (fam.M I)) :=
    f (fam.relativeSplitAdelicPoint I c * map F (fam.M I) G (fam.l I ≫ fam.p I) t.val * k.val)
  change Ψ (Quotient.out (LeftCosetSpace.mk Γ m)) = Ψ m
  apply LeftCosetSpace.out_mk_of_invariant
  rintro _ ⟨r, rfl⟩ t
  have hc : Commute (fam.relativeSplitAdelicPoint I c)
      (map F (fam.M I) G (fam.l I ≫ fam.p I) (rational F (fam.M I) r)) := by
    unfold relativeSplitAdelicPoint
    exact (positivePointMap_commute F (fam.M I) (fam.A I) (fam.a I)
      (fam.isCompatible I).splitComponent.1.2 ((fam.relativeSplitCoordinatesEquiv I).symm c).val
      (rational F (fam.M I) r)).map (map F (fam.M I) G (fam.l I ≫ fam.p I))
  simp only [Ψ, Subgroup.coe_mul, map_mul]
  change f (fam.relativeSplitAdelicPoint I c *
      (map F (fam.M I) G (fam.l I ≫ fam.p I) (rational F (fam.M I) r) *
        map F (fam.M I) G (fam.l I ≫ fam.p I) t.val) * k.val) = _
  rw [← mul_assoc, hc.eq]
  simp only [mul_assoc]
  exact hf r _

private theorem inverseHalfModulusSquare_nested (x : C[fam,Q]) (y : C[low,L]) :
    ((low).halfModulus L splitPoint[low,L,y] ^ 2)⁻¹ *
        (fam.halfModulus Q splitPoint[fam,Q,x] ^ 2)⁻¹ =
      (fam.halfModulus I splitPoint[fam,I,fam.nestedRelativeSplitAdd hIQ (x, y)] ^ 2)⁻¹ := by
  have h := congrArg (fun z : ℝ≥0∞ => (z.toReal : ℂ)) (fam.nestedSplitDensity hIQ x y)
  simp only [relativeSplitCoordinateDensity, ENNReal.toReal_mul, Complex.ofReal_mul, relativePositiveDensity_toReal] at h
  rw [mul_comm]
  exact h.symm

private theorem splitCoefficient_mul (a b f g : ℂ) :
    a * ((b * f) * (b * g)) = (a * (b * b)) * (f * g) := by ring

/-- Averaging the inner normalized pairing of the translated outer Levi restrictions gives
    the ambient pairing at the sum of the split vectors, with the Levi Haar scale. -/
def NestedNormalizedPairingStatement
    (hKₗ : IsIwasawaCompact ((low).p (low).bot) Kₗ) : Prop :=
  ∀ (s : ℝ≥0), MeasurePreserving (normOneQuotientIso e)
    (normOneRationalQuotientHaarMeasure F ((low).M L))
    ((s : ℝ≥0∞) • normOneRationalQuotientHaarMeasure F (fam.M I)) →
  ∀ (f g : A → ℂ),
    (∀ (r : RationalGroupPoints F (fam.M I)) (z : A),
      f (map F (fam.M I) G (fam.l I ≫ fam.p I) (rational F (fam.M I) r) * z) = f z) →
    (∀ (r : RationalGroupPoints F (fam.M I)) (z : A),
      g (map F (fam.M I) G (fam.l I ≫ fam.p I) (rational F (fam.M I) r) * z) = g z) →
    ∀ (x : C[fam,Q]) (y : C[low,L]),
      let p := splitPoint[fam,I,fam.nestedRelativeSplitAdd hIQ (x, y)]
      Integrable (fam.squareIntegrablePairingIntegrand K I p f g)
        (fam.squareIntegrablePairingMeasure K hK.isCompact I) →
      (∫ k, (low).normalizedPairing Kₗ hKₗ.isCompact L splitPoint[low,L,y]
        (fam.normalizedRelativeLeviSlice x k f) (fam.normalizedRelativeLeviSlice x k g) ∂dk) =
        (s : ℂ) * fam.normalizedPairing K hK.isCompact I p f g

set_option maxHeartbeats 3200000 in
theorem nestedNormalizedPairing (hKₗ : IsIwasawaCompact ((low).p (low).bot) Kₗ) :
    fam.NestedNormalizedPairingStatement hIQ hK hKₗ := by
  intro s hIso f g hf hg x y p hI
  let dL := compactHaarProbability F M Kₗ hKₗ.isCompact
  let dQL := normOneRationalQuotientHaarMeasure F ((low).M L)
  let c := fam.nestedRelativeSplitAdd hIQ (x, y)
  let Ψ (z : K × (Kₗ × Qₗ)) : K × Qᵢ :=
    (fam.mergeCompact (Q := Q) (z.1, z.2.1), normOneQuotientIso e z.2.2)
  have hΨ : MeasurePreserving Ψ ((dk).prod (dL.prod dQL))
      ((s : ℝ≥0∞) • fam.squareIntegrablePairingMeasure K hK.isCompact I) := by
    have h := ((fam.measurePreserving_mergeCompact (Q := Q) hK hKₗ).prod hIso).comp
      ((measurePreserving_prodAssoc dk dL dQL).symm MeasurableEquiv.prodAssoc)
    rw [Measure.prod_smul_right] at h
    exact h
  let a := (fam.halfModulus I p ^ 2)⁻¹
  let b := ((low).halfModulus L splitPoint[low,L,y] ^ 2)⁻¹
  let Gₗ (z : K × (Kₗ × Qₗ)) := b * (low).squareIntegrablePairingIntegrand Kₗ L splitPoint[low,L,y]
    (fam.normalizedRelativeLeviSlice x z.1 f) (fam.normalizedRelativeLeviSlice x z.1 g) z.2
  let Gᵢ (z : K × Qᵢ) := a * fam.squareIntegrablePairingIntegrand K I p f g z
  have hEq : Gₗ = Gᵢ ∘ Ψ := by
    funext z
    let m := z.2.2.out
    let k := fam.mergeCompact (Q := Q) (z.1, z.2.1)
    let m' := (low).relativeSplitAdelicPoint L y *
      map F ((low).M L) M ((low).l L ≫ (low).p L) (m : normOneSubgroup F ((low).M L)).val * z.2.1.val
    have hm' : m' ∈ normOneSubgroup F M := by
      have ht : (low).relativeSplitAdelicPoint L y ∈ normOneSubgroup F M :=
        (((low).relativeSplitCoordinatesEquiv L).symm y).property
      exact (normOneSubgroup F M).mul_mem ((normOneSubgroup F M).mul_mem ht
        (mapNormOne F ((low).M L) M ((low).l L ≫ (low).p L) m).property)
        (compactSubgroup_le_normOneSubgroup F M Kₗ hKₗ.isCompact z.2.1.property)
    have hmI : fam.relativeSplitAdelicPoint Q x * map F M G j m' * z.1.val =
        fam.relativeSplitAdelicPoint I c * map F (fam.M I) G (fam.l I ≫ fam.p I)
          (normOnePointsIso e m).val * k.val := by
      have he : map F (fam.M I) G (fam.l I ≫ fam.p I) (normOnePointsIso e m).val =
          map F M G j (map F ((low).M L) M ((low).l L ≫ (low).p L) m.val) := by
        change map F (fam.M I) G (fam.l I ≫ fam.p I)
          (map F ((low).M L) (fam.M I) (e).hom m.val) = _
        rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, fam.intrinsicNestedLeviIso_hom_comp Q I hIQ]
      rw [show c = fam.nestedRelativeSplitAdd hIQ (x, y) from rfl, (fam.nestedSplitHaarCoordinates hIQ).2.2, he]
      simp only [m', k, mergeCompact, Subgroup.coe_mul, map_mul, mul_assoc]
    change b * (low).squareIntegrablePairingIntegrand Kₗ L splitPoint[low,L,y]
      (fam.normalizedRelativeLeviSlice x z.1 f) (fam.normalizedRelativeLeviSlice x z.1 g) z.2 =
      a * fam.squareIntegrablePairingIntegrand K I p f g (k, normOneQuotientIso e z.2.2)
    simp only [squareIntegrablePairingIntegrand, map_relativeParabolicSplitPoint]
    have hp : map F (fam.P I) G (fam.p I) p = fam.relativeSplitAdelicPoint I c :=
      fam.map_relativeParabolicSplitPoint I c
    rw [fam.normalizedRelativeLeviSlice_of_normOne x z.1 f hm',
      fam.normalizedRelativeLeviSlice_of_normOne x z.1 g hm', hp,
      fam.eval_ambientPairingRepresentative hIQ f hf c k z.2.2,
      fam.eval_ambientPairingRepresentative hIQ g hg c k z.2.2, hmI]
    have hreal : starRingEnd ℂ (fam.halfModulus Q splitPoint[fam,Q,x]) =
        fam.halfModulus Q splitPoint[fam,Q,x] := by
      rw [fam.halfModulus_eq_sqrt Q]
      exact Complex.conj_ofReal _
    rw [map_mul, map_inv₀, hreal]
    have ha : b * (fam.halfModulus Q splitPoint[fam,Q,x] ^ 2)⁻¹ = a :=
      fam.inverseHalfModulusSquare_nested hIQ x y
    rw [← ha, pow_two, mul_inv_rev]
    exact splitCoefficient_mul _ _ _ _
  have hInt : Integrable Gᵢ ((s : ℝ≥0∞) • fam.squareIntegrablePairingMeasure K hK.isCompact I) :=
    (hI.const_mul a).smul_measure ENNReal.coe_ne_top
  have hJ : Integrable Gₗ ((dk).prod (dL.prod dQL)) := hEq.symm ▸ hΨ.integrable_comp_of_integrable hInt
  calc
    _ = ∫ z, Gₗ z ∂((dk).prod (dL.prod dQL)) := by
      rw [integral_prod _ hJ]
      simp only [normalizedPairing, Gₗ, b, squareIntegrablePairingMeasure, integral_const_mul, dL, dQL]
    _ = ∫ z, Gᵢ z ∂((s : ℝ≥0∞) • fam.squareIntegrablePairingMeasure K hK.isCompact I) := by
      rw [hEq, ← hΨ.map_eq]
      exact (integral_map hΨ.measurable.aemeasurable (hΨ.map_eq.symm ▸ hInt.aestronglyMeasurable)).symm
    _ = _ := by
      rw [integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul]
      dsimp only [Gᵢ, normalizedPairing, a]
      rw [integral_const_mul]

end Langlands.Global.StandardParabolicFamily
