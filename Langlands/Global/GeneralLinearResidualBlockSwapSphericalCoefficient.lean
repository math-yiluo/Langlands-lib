import Langlands.Automorphic.ContragredientSphericalSpectrum
import Langlands.Global.GeneralLinearResidualBlockSwapCompactAverage
import Langlands.Global.Factors.CuspidalPairEisensteinOneplaceLaw
import Langlands.Representation.Unramified.SphericalBorelCoefficient

/-! # Compact spherical coefficients of cuspidal inducing forms -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory NumberField

namespace Langlands.Global.GeneralLinearResidual

open Automorphic Automorphic.ContinuousRationalFunctions
open CuspidalPairEisenstein.Oneplace (adelicAt)
open FiniteAdelicGL (localIntegral)
open HarmonicAnalysis.Distribution.RenardHecke (integral_probabilityHaar)
open Unramified
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)
open GeneralLinear.Iwasawa (IsUniformizingElement)

universe u uQ

variable {F : Type u} [Field F] [NumberField F] {r : ℕ}

private local instance (v : FinitePlace F) : ValuativeRel (FiniteCompletion F v) :=
  (CompletionPadic.topologicalData v).valuativeRel
private local instance (v : FinitePlace F) : IsNonarchimedeanLocalField (FiniteCompletion F v) :=
  (CompletionPadic.topologicalData v).localField
private local instance (v : FinitePlace F) (n : ℕ) : MeasurableSpace (localIntegral F n v) := borel _
private local instance (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (StableAutomorphicFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

/-- Integrating on the local integral subgroup with probability Haar is the same as
restricting the volume-one spherical Haar measure to that subgroup. -/
theorem integral_localIntegralProbabilityHaar (v : FinitePlace F)
    (f : FiniteLocalGL F (r + 1) v → ℂ) :
    ∫ k : localIntegral F (r + 1) v, f k.val ∂localIntegralProbabilityHaar v (r + 1) =
      ∫ k in (sphericalOpenSubgroup (CompletionPadic.padicField v) r : Set _),
        f k ∂sphericalHaar (CompletionPadic.padicField v) r := by
  let E := CompletionPadic.padicField v
  let G := FiniteLocalGL F (r + 1) v
  let K := (localIntegral F (r + 1) v).toSubgroup
  let ν := localIntegralProbabilityHaar v (r + 1)
  let t₀ : TopologicalSpace G := inferInstanceAs (TopologicalSpace (FiniteLocalGL F (r + 1) v))
  let t₁ := E.canonicalGeneralLinearTopology (r + 1)
  have ht : t₀ = t₁ := FiniteAdelicGL.localGL_topology_eq F v (r + 1)
  let liftTopology (t : TopologicalSpace G) : TopologicalSpace K :=
    TopologicalSpace.induced Subtype.val t
  let mK : MeasurableSpace K :=
    inferInstanceAs (MeasurableSpace (localIntegral F (r + 1) v))
  have hk : liftTopology t₀ = liftTopology t₁ := congrArg liftTopology ht
  have hν₀ : @Measure.IsHaarMeasure K _ (liftTopology t₀) mK ν :=
    instIsHaarMeasureSubtypeFiniteLocalGLMemOpenSubgroupLocalIntegralLocalIntegralProbabilityHaar v (r + 1)
  have hν : @Measure.IsHaarMeasure K _ (liftTopology t₁) mK ν :=
    (congrArg (fun t => @Measure.IsHaarMeasure K _ t mK ν) hk).mp hν₀
  have hB : @BorelSpace K (liftTopology t₁) mK :=
    @BorelSpace.mk K (liftTopology t₁) mK (congrArg (@borel K) hk)
  have hKo₀ : @IsOpen G t₀ (K : Set G) := @OpenSubgroup.isOpen G _ t₀ (localIntegral F (r + 1) v)
  have hK₀ : @IsCompact G t₀ (K : Set G) := FiniteAdelicGL.isCompact_localIntegral F (r + 1) v
  have hKo : @IsOpen G t₁ (K : Set G) := (congrArg (fun t => @IsOpen G t (K : Set G)) ht).mp hKo₀
  have hK : @IsCompact G t₁ (K : Set G) :=
    (congrArg (fun t => @IsCompact G t (K : Set G)) ht).mp hK₀
  have hKC : @CompactSpace K (liftTopology t₁) := by
    let : TopologicalSpace G := t₁
    exact isCompact_iff_compactSpace.mp hK
  have hprob : @IsProbabilityMeasure K mK ν :=
    inferInstanceAs (IsProbabilityMeasure (localIntegralProbabilityHaar v (r + 1)))
  have heq : (K : Set G) = (sphericalOpenSubgroup E r : Set G) :=
    congrArg (fun J : Subgroup G => (J : Set G)) (FiniteAdelicGL.localIntegral_eq_sphericalSubgroup F v r)
  have hBG : @BorelSpace G t₁ (@borel G t₁) := @BorelSpace.mk G t₁ (@borel G t₁) rfl
  have hi := @integral_probabilityHaar G _ t₁
    (E.canonicalGeneralLinearTopologicalGroup (r + 1)) (@borel G t₁) hBG
    (sphericalHaar E r) (sphericalHaar_isHaar E r) K hKo hK mK hB hKC ν hν hprob f
  rw [heq, sphericalHaar_real_self, Complex.ofReal_one, inv_one, one_mul] at hi
  exact hi

variable [CompactSpace (AdeleQuotient F)] {T : CuspidalOperatorRealization F r}

/-- The compact average of a realized cusp form over translates by the integral group
at one finite place. -/
def averagedCuspidalCoefficient (v : FinitePlace F) (x : T.realization.Space)
    (a : AdelicGL F (r + 1)) (g : FiniteLocalGL F (r + 1) v) : ℂ :=
  ∫ k : localIntegral F (r + 1) v,
    evaluate F (r + 1) (T.realization.toContinuous x) (a * adelicAt F (r + 1) v (k.val * g))
      ∂localIntegralProbabilityHaar v (r + 1)

set_option maxHeartbeats 600000 in
/-- On the full local restriction of the cuspidal realization, the compact average of
an integral-fixed cusp form is its value at the base point times the normalized
spherical coefficient for the presented Satake spectrum. -/
theorem averagedCuspidalCoefficient_eq (D : CuspidalSpectralPresentation.{u, uQ} T)
    (v : FinitePlace F) (hv : v ∉ D.exceptional) {π : (FiniteCompletion F v)ˣ}
    (hπ : IsUniformizingElement (ValuativeRel.valuation (FiniteCompletion F v)) π)
    {q : ℕ} (hq : IsResidueCardinality (F := FiniteCompletion F v) q)
    (z : Fin (r + 1) → ℂˣ) (hz : Eigenvalues.ofTuple z = D.spectralSystem.eigenvalues v hv)
    (x : T.realization.Space) (hx : ∀ k ∈ localIntegral F (r + 1) v,
      T.realization.localRepresentation v k x = x)
    (a : AdelicGL F (r + 1)) (g : FiniteLocalGL F (r + 1) v) :
    averagedCuspidalCoefficient v x a g =
      averagedBorelSphericalSection (CompletionPadic.padicField v) hπ hq z g *
        evaluate F (r + 1) (T.realization.toContinuous x) a := by
  let E := CompletionPadic.padicField v
  let S := T.realization
  let ρ := S.localRepresentation v
  have hfix (k : FiniteLocalGL F (r + 1) v) (hk : k ∈ Correspondence.sphericalSubgroup E r) :
      ρ k x = x :=
    hx k ((SetLike.ext_iff.mp (FiniteAdelicGL.localIntegral_eq_sphericalSubgroup F v r) k).mpr hk)
  let : TopologicalSpace (FiniteLocalGL F (r + 1) v) := E.canonicalGeneralLinearTopology (r + 1)
  let hρ := S.localRepresentation_isSmooth_canonical v
  let L : S.Space →ₗ[ℂ] ℂ :=
    { toFun := fun y => evaluate F (r + 1) (S.toContinuous y) a
      map_add' := fun y y' => congrArg (fun w => evaluate F (r + 1) w a) (map_add S.toContinuous y y')
      map_smul' := fun c y => congrArg (fun w => evaluate F (r + 1) w a) (map_smul S.toContinuous c y) }
  let y : fixedVectors ρ (Correspondence.sphericalSubgroup E r) := ⟨x, fun k => hfix k.val k.property⟩
  have hs : ∀ i w, PairedHecke.corner E ρ hρ (standardHeckeElement E r i) w =
      standardHeckeScalar E (Eigenvalues.ofTuple z) i • w := by
    intro i w
    exact (D.corner_eq_smul v hv w i).trans
      (congrArg (fun s => standardHeckeScalar E s i • w) hz.symm)
  have h := integral_translate_eq_averagedBorelSphericalSection_mul E hπ hq z hρ hs y L g
  exact (integral_localIntegralProbabilityHaar v
    (fun k => evaluate F (r + 1) (S.toContinuous x) (a * adelicAt F (r + 1) v (k * g)))).trans h

end Langlands.Global.GeneralLinearResidual
