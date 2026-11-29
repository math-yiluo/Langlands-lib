import Langlands.Global.IntertwiningDifference.ConstantTermConjugation
import Langlands.Global.AdelicEisensteinConvergenceProof
import Langlands.Global.EisensteinConstantTerm.Height
import Langlands.Global.AdelicSubgroupHaarMeasure

/-! # Continuity of Eisenstein series and linearity of compact constant terms -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

/-- The integrand of the constant term of a continuous left `G(F)`-invariant function along a
subgroup functor `A` is continuous on the rational quotient `A(F) \ A(𝔸)`. -/
theorem continuous_out_mul (A : GroupScheme.SubgroupFunctor G) {f : AdelicGroupPoints F G → ℂ}
    (hf : Continuous f) (hinv : ∀ z ∈ rationalSubgroup F G, ∀ x, f (z * x) = f x)
    (g : AdelicGroupPoints F G) :
    Continuous fun x : AdelicSubgroupPoints.RationalQuotient F G A =>
      f ((Quotient.out x : AdelicSubgroupPoints.adelicPoints F G A).val * g) := by
  let := QuotientGroup.rightRel (AdelicSubgroupPoints.rationalSubgroup F G A)
  have hwd : ∀ a b : AdelicSubgroupPoints.adelicPoints F G A,
      a ≈ b → f (a.val * g) = f (b.val * g) := by
    intro a b hab
    have hrel : b * a⁻¹ ∈ AdelicSubgroupPoints.rationalSubgroup F G A :=
      QuotientGroup.rightRel_apply.mp hab
    obtain ⟨r, hr⟩ := hrel
    have hγ : ((b * a⁻¹ : AdelicSubgroupPoints.adelicPoints F G A) : AdelicGroupPoints F G) ∈
        rationalSubgroup F G := by
      rw [← hr]
      exact ⟨r.val, rfl⟩
    have hb : b.val * g = ((b * a⁻¹ : AdelicSubgroupPoints.adelicPoints F G A) :
        AdelicGroupPoints F G) * (a.val * g) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    rw [hb, hinv _ hγ]
  have heq : (fun x : AdelicSubgroupPoints.RationalQuotient F G A =>
      f ((Quotient.out x : AdelicSubgroupPoints.adelicPoints F G A).val * g)) =
      Quotient.lift (fun y : AdelicSubgroupPoints.adelicPoints F G A => f (y.val * g)) hwd := by
    funext x
    induction x using Quotient.inductionOn with
    | _ u => exact apply_out_mk_mul A hinv u g
  rw [heq]
  exact continuous_quot_lift _ (hf.comp (continuous_subtype_val.mul continuous_const))

variable [LocallyOfFiniteType G.X.hom]

/-- Along a closed subgroup with compact rational quotient, the normalized constant term is linear
on finite combinations of continuous left `G(F)`-invariant functions. -/
theorem subgroupConstantTerm_finset_sum {H : GroupScheme (Spec (CommRingCat.of F))} (j : H ⟶ G)
    [IsAffine H.X.left] [IsClosedImmersion j.hom.hom.left]
    [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range j))]
    {Ix : Type*} (S : Finset Ix) (c : Ix → ℂ) (f : Ix → AdelicGroupPoints F G → ℂ)
    (hf : ∀ v ∈ S, Continuous (f v))
    (hinv : ∀ v ∈ S, ∀ z ∈ rationalSubgroup F G, ∀ x, f v (z * x) = f v x)
    (g : AdelicGroupPoints F G) :
    subgroupConstantTerm F j (fun x => ∑ v ∈ S, c v * f v x) g =
      ∑ v ∈ S, c v * subgroupConstantTerm F j (f v) g := by
  have : IsClosed (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) :
      Set (AdelicGroupPoints F G)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  have : BorelSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range j)) :=
    AdelicSubgroupPoints.rationalQuotientBorelSpace F G _
  have : IsProbabilityMeasure (AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G
      (SubgroupFunctor.range j)) :=
    AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G _
  unfold subgroupConstantTerm
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun v _ => ?_
    exact integral_const_mul _ _
  · intro v hv
    exact ((continuous_out_mul _ (hf v hv) (hinv v hv) g).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _

end Langlands.Global.AdelicGroupPoints

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M}

/-- Let `G` be connected reductive with a closed matrix representation, `P` standard with
geometric unipotent radical `U`, and `K` a maximal compact with Iwasawa coverage for `P`. Above a
regularity threshold the Eisenstein series of an automorphic form on `U(𝔸) M(F) \ G(𝔸)` for `K` is
a continuous function on `G(𝔸)`: its terms are continuous and normally dominated on compact
sets. -/
theorem exists_continuous_eisensteinSeries (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (hmax : IsMaximalCompactSubgroup F G K) (hrho : IsClosedSubgroup rho)
    {φ : AdelicGroupPoints F G → ℂ}
    (hφ : IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F p iU l)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ) :
    ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
      Continuous (hK.eisensteinSeries φ lam) := by
  obtain ⟨R, hR⟩ := eisensteinAbsoluteConvergence F G P M U A p iU l a r hA hT hG hU K hK rho
    hsmooth hcalc φ hmax hrho hφ
  obtain ⟨n, ⟨e⟩⟩ := exists_complexParameterEquiv hG r.isCompatible.parabolic
  refine ⟨R, fun lam hlam => continuous_iff_continuousAt.2 fun g₀ => ?_⟩
  obtain ⟨C, hCc, hCn⟩ := exists_compact_mem_nhds g₀
  have hsingle : ∀ s ∈ ({e.symm lam} : Set (Fin n → ℂ)),
      r.IsRegularParameter hA hT R (e s) := by
    intro s hs
    rw [Set.mem_singleton_iff.mp hs, e.apply_symm_apply]
    exact hlam
  obtain ⟨b, hb, hbound⟩ := hR C hCc n e {e.symm lam} isCompact_singleton hsingle
  have hcont : ContinuousOn (hK.eisensteinSeries φ lam) C := by
    unfold IsIwasawaCompact.eisensteinSeries
    refine continuousOn_tsum (fun c => ?_) hb (fun c g hg => ?_)
    · exact ((hK.continuous_parameterTwist hφ.2.1.1 lam).comp
        (continuous_const.mul continuous_id)).continuousOn
    · simpa only [e.apply_symm_apply] using hbound c g hg (e.symm lam) rfl
  exact hcont.continuousAt hCn

end Langlands.Global
