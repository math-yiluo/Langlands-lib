import Langlands.Global.AdelicIntertwiningInvertedRootReduction
import Langlands.Global.AdelicIntertwiningInvertedRootTubeReduction
import Langlands.Global.AdelicIntertwiningReflectedRegionProof
import Langlands.Global.AdelicRootHyperplaneReduction
import Mathlib.Analysis.Convex.Topology

/-! # Restricted tested intertwining terms from the inverted-root expansion -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory Set TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme AdelicGroupPoints Langlands.Aubert.General.RationalPointFamily

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (𝓕 : StandardParabolicFamily F G) [Fintype (relativeWeylGroup 𝓕.i)]
  [∀ L, Mono (CommGroupScheme.groupHom (𝓕.f L)).hom.hom.left]

private abbrev maximalSplitTorus : IsSplitTorus 𝓕.T.toGrp :=
  𝓕.maximalSplit.isSplitSubtorus.1

private abbrev leviSplitTorus (L : StandardIndex F G 𝓕.i 𝓕.ν) : IsSplitTorus (𝓕.A L).toGrp :=
  (𝓕.isCompatible L).splitComponent.isCentralSplitTorus.1.1

local notation "split" => maximalSplitTorus 𝓕
local notation "central[" L "]" => leviSplitTorus 𝓕 L
local notation "r[" L "]" => 𝓕.rootPresentation L

private def realForm (L : StandardIndex F G 𝓕.i 𝓕.ν) (β : characterLattice (𝓕.A L)) :
    ComplexCharacterParameter F (𝓕.P L) →ₗ[ℝ] ℝ :=
  ((r[L]).realRootFunctional central[L] split β).comp (parameterRealPart F (𝓕.P L))

private theorem realForm_zero (L : StandardIndex F G 𝓕.i 𝓕.ν)
    (mu : ComplexCharacterParameter F (𝓕.P L)) :
    𝓕.realForm L 0 mu = 0 := by
  simp [realForm, ParabolicRootPresentation.realRootFunctional]

/-- A sufficiently regular parameter of `P_I`, restricted to `P_{I'}`, is the midpoint of
a source-regular and a reflected-regular parameter for the intertwining term. The reflected
endpoint can be fixed once for the whole restricted regular region. -/
theorem exists_restricted_regular_midpoints {I I' J : StandardIndex F G 𝓕.i 𝓕.ν}
    (f : 𝓕.P I' ⟶ 𝓕.P I) (hf : f ≫ 𝓕.p I = 𝓕.p I')
    (n : normalizerPoints 𝓕.i) (c : 𝓕.M J ⟶ 𝓕.M I') (π : 𝓕.P J ⟶ 𝓕.M J)
    (hW : IsWeylConjugation (𝓕.p I') (𝓕.l I') (𝓕.p J) (𝓕.l J) n.val c)
    (hπ : 𝓕.l J ≫ π = 𝟙 (𝓕.M J))
    (hpos : ∀ α ∈ I.val, schemeWeylCharacterAction 𝓕.i (QuotientGroup.mk n) α ∈
      positiveRelativeRoots 𝓕.i 𝓕.ν)
    (Rsource Rreflected : ℝ) :
    ∃ v : ComplexCharacterParameter F (𝓕.P I'),
      (r[J]).IsRegularParameter central[J] split Rreflected
        (-weylParameter (𝓕.l I') c π v) ∧
      ∃ R : ℝ, ∀ lam, (r[I]).IsRegularParameter central[I] split R lam →
        (r[I']).IsRegularParameter central[I'] split Rsource
          ((2 : ℝ) • parameterRestrict f lam - v) := by
  let : IsIso c := hW.isIso
  obtain ⟨W, hWeyl⟩ := exists_weylParameter_linearEquiv (𝓕.l I') (𝓕.l J)
    (𝓕.isCompatible I').levi (𝓕.isCompatible J).levi c π hπ
  obtain ⟨eta, heta⟩ := (r[J]).exists_regularParameter central[J] split
    (max Rsource Rreflected)
  let v := W.symm (-eta)
  have hv : -weylParameter (𝓕.l I') c π v = eta := by
    rw [← hWeyl]
    change -W (W.symm (-eta)) = eta
    rw [W.apply_symm_apply, neg_neg]
  have hvreg : (r[J]).IsRegularParameter central[J] split Rreflected
      (-weylParameter (𝓕.l I') c π v) := by
    rw [hv]
    exact fun β hβ => (le_max_right Rsource Rreflected).trans_lt (heta β hβ)
  have hfinite : (r[I']).unipotentRoots.Finite :=
    (((maximalSplitTorus 𝓕).finite_positiveRelativeRoots 𝓕.i 𝓕.ν).image (𝓕.f I' ≫ ·)).subset
      (fun _ h => h.2)
  obtain ⟨B, hB⟩ := (hfinite.image fun β => 𝓕.realForm I' β v).bddAbove
  refine ⟨v, hvreg, max 0 (Rsource + B), ?_⟩
  intro lam hlam
  rintro _ ⟨hχ', χ, hχ, rfl⟩
  let β := 𝓕.f I' ≫ χ
  have hβ : β ∈ (r[I']).unipotentRoots := ⟨hχ', χ, hχ, rfl⟩
  change Rsource < 𝓕.realForm I' β ((2 : ℝ) • parameterRestrict f lam - v)
  rw [map_sub, map_smul, smul_eq_mul]
  have hrestrict : 𝓕.realForm I' β (parameterRestrict f lam) =
      𝓕.realForm I (𝓕.f I ≫ χ) lam := by
    change (r[I']).realRootFunctional central[I'] split β
      (parameterRealPart F (𝓕.P I') (parameterRestrict f lam)) = _
    rw [parameterRealPart_parameterRestrict]
    exact 𝓕.realRootFunctional_restrictReal f hf χ (parameterRealPart F (𝓕.P I) lam)
  rw [hrestrict]
  by_cases hχI : 𝓕.f I ≫ χ = 0
  · have hspan : (1 : ℝ) ⊗ₜ[ℤ] χ ∈
        Submodule.span ℝ ((fun θ : characterLattice 𝓕.T => (1 : ℝ) ⊗ₜ[ℤ] θ) '' I.val) := by
      rw [← 𝓕.ker_restrictReal_splitComponent I, LinearMap.mem_ker]
      change (1 : ℝ) ⊗ₜ[ℤ] (𝓕.f I ≫ χ) = 0
      rw [hχI, TensorProduct.tmul_zero]
    let w : relativeWeylGroup 𝓕.i := QuotientGroup.mk n
    let chiW := schemeWeylCharacterAction 𝓕.i w χ
    have hγ : chiW ∈ positiveRelativeRoots 𝓕.i 𝓕.ν := by
      by_contra hneg
      exact 𝓕.one_tmul_notMem_span_of_inverted hpos hχ hneg hspan
    have hback : relativeWeylLatticeAction 𝓕.i w⁻¹ chiW = χ := by
      change relativeWeylLatticeAction 𝓕.i w⁻¹ (relativeWeylLatticeAction 𝓕.i w χ) = χ
      rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    have htransport (x : ComplexCharacterParameter F (𝓕.P I')) :
        𝓕.realForm J (𝓕.f J ≫ chiW) (weylParameter (𝓕.l I') c π x) = 𝓕.realForm I' β x := by
      change (r[J]).realRootFunctional central[J] split (𝓕.f J ≫ chiW)
        (parameterRealPart F (𝓕.P J) (weylParameter (𝓕.l I') c π x)) =
        (r[I']).realRootFunctional central[I'] split β (parameterRealPart F (𝓕.P I') x)
      rw [← 𝓕.re_rootFunctional J, ← 𝓕.re_rootFunctional I',
        𝓕.rootFunctional_weylParameter n.property hW hπ]
      change ((r[I']).rootFunctional central[I'] split
        (𝓕.f I' ≫ relativeWeylLatticeAction 𝓕.i w⁻¹ chiW) x).re = _
      rw [hback]
    have hγJ : 𝓕.f J ≫ chiW ∈ (r[J]).unipotentRoots := by
      refine ⟨?_, chiW, hγ, rfl⟩
      intro hzero
      obtain ⟨x, hx⟩ := (r[I']).exists_regularParameter central[I'] split 0
      have h := htransport x
      rw [hzero, 𝓕.realForm_zero] at h
      exact (hx β hβ).ne h
    have hη : max Rsource Rreflected < 𝓕.realForm J (𝓕.f J ≫ chiW) eta := heta _ hγJ
    rw [← hv, map_neg, htransport] at hη
    rw [hχI, 𝓕.realForm_zero, mul_zero, zero_sub]
    exact (le_max_left Rsource Rreflected).trans_lt hη
  · have hreg : max 0 (Rsource + B) < 𝓕.realForm I (𝓕.f I ≫ χ) lam :=
      hlam _ ⟨hχI, χ, hχ, rfl⟩
    have hshift : 𝓕.realForm I' β v ≤ B := hB ⟨β, hβ, rfl⟩
    linarith [lt_of_le_of_lt (le_max_left 0 (Rsource + B)) hreg,
      lt_of_le_of_lt (le_max_right 0 (Rsource + B)) hreg]

end Langlands.Global.StandardParabolicFamily

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Analysis.SeveralComplex Langlands.Aubert.General.RationalPointFamily

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- The inverted-root expansion suffices for the cuspidal-test continuation at restricted
parameters. -/
def IntertwiningRestrictedCuspidalTestFromExpansionStatement : Prop :=
  IntertwiningInvertedRootExpansionStatement.{u} →
    IntertwiningRestrictedCuspidalTestContinuationStatement.{u}

/-- The convex hull of the source and reflected regular regions is a region of absolute
convergence and contains every sufficiently regular restricted parameter. The expansion
extends to that hull, and its coefficients pull back with poles along the unipotent roots
of `P_I`. -/
theorem intertwiningRestrictedCuspidalTestFromExpansion :
    IntertwiningRestrictedCuspidalTestFromExpansionStatement.{u} := by
  classical
  intro hexp F _ _ G _ _ _ 𝓕 _ _ K h₀ hKmax hLevi N d rho hsmooth hrho I I' J f n c π hf hW
    hπ hpos φ' hφ'
  let hK := 𝓕.isIwasawaCompact_of_minimal h₀ I'
  let hK' := 𝓕.isIwasawaCompact_of_minimal h₀ J
  let hG := 𝓕.connectedReductive
  let : Smooth G.X.hom := hG.smooth
  let hU := 𝓕.isUnipotentRadical I'
  let hV := 𝓕.isUnipotentRadical J
  let hT := 𝓕.maximalSplit.isSplitSubtorus.1
  let hA := (𝓕.isCompatible I').splitComponent.isCentralSplitTorus.1.1
  let hA' := (𝓕.isCompatible J).splitComponent.isCentralSplitTorus.1.1
  let r := 𝓕.rootPresentation I'
  let r' := 𝓕.rootPresentation J
  let hcalc := adelicDifferentialCommutator_of_smooth F G hsmooth
  obtain ⟨Rsource, hRsource⟩ := intertwiningIntegrability F G (𝓕.P I') (𝓕.M I') (𝓕.U I')
    (𝓕.P J) (𝓕.M J) (𝓕.U J) (𝓕.A I') (𝓕.p I') (𝓕.iU I') (𝓕.l I') (𝓕.a I') r
    hA hT (𝓕.p J) (𝓕.iU J) (𝓕.l J) n.val c hG hU r'.isCompatible.parabolic hV
    r'.isCompatible.levi (r'.isIso_subgroupMultiplication_of_radical hV) hW
    K hK rho hsmooth hcalc φ' hKmax hrho hφ'
  obtain ⟨Rreflected, hRreflected⟩ := intertwiningReflectedRegionIntegrability F G
    (𝓕.P I') (𝓕.M I') (𝓕.U I') (𝓕.P J) (𝓕.M J) (𝓕.U J) (𝓕.A I') (𝓕.A J)
    (𝓕.p I') (𝓕.iU I') (𝓕.l I') (𝓕.a I') r hA hT (𝓕.p J) (𝓕.iU J) (𝓕.l J)
    (𝓕.a J) r' hA' hT π n.val c hG hU hV hπ hW K hK hK' rho hsmooth hcalc φ'
    hKmax hrho hφ'
  let X := ComplexCharacterParameter F (𝓕.P I')
  let S : Set X := {mu | r.IsRegularParameter hA hT Rsource mu}
  let S' : Set X := {mu | r'.IsRegularParameter hA' hT Rreflected
    (-weylParameter (𝓕.l I') c π mu)}
  let Tset := convexHull ℝ (S ∪ S')
  have hTc (m : ℕ) (e : (Fin m → ℂ) ≃ₗ[ℂ] X) : Convex ℝ (e ⁻¹' Tset) :=
    (convex_convexHull ℝ _).linear_preimage (e.toLinearMap.restrictScalars ℝ)
  have hpreimage (m : ℕ) (e : (Fin m → ℂ) ≃ₗ[ℂ] X) :
      e ⁻¹' Tset = convexHull ℝ (e ⁻¹' (S ∪ S')) := by
    rw [← e.image_symm_eq_preimage Tset, ← e.image_symm_eq_preimage (S ∪ S')]
    exact (e.symm.toLinearMap.restrictScalars ℝ).image_convexHull (S ∪ S')
  have hTo (m : ℕ) (e : (Fin m → ℂ) ≃ₗ[ℂ] X) : IsOpen (e ⁻¹' Tset) := by
    let : IsIso c := hW.isIso
    obtain ⟨Weyl, hWeyl⟩ := exists_weylParameter_linearEquiv (𝓕.l I') (𝓕.l J)
      r.isCompatible.levi r'.isCompatible.levi c π hπ
    let e' := e.trans (Weyl.trans (LinearEquiv.neg (M := ComplexCharacterParameter F (𝓕.P J)) ℂ))
    have he' (s : Fin m → ℂ) : e' s = -weylParameter (𝓕.l I') c π (e s) :=
      congrArg Neg.neg (LinearMap.congr_fun hWeyl (e s))
    have hs : IsOpen (e ⁻¹' S) := r.isOpen_regularParameter_inCoordinates hA hT Rsource e
    have hs' : IsOpen (e ⁻¹' S') := by
      change IsOpen {s | r'.IsRegularParameter hA' hT Rreflected
        (-weylParameter (𝓕.l I') c π (e s))}
      simp only [← he']
      exact r'.isOpen_regularParameter_inCoordinates hA' hT Rreflected e'
    rw [hpreimage m e, preimage_union]
    exact (hs.union hs').convexHull
  have hsource (mu : X) (hmu : r.IsRegularParameter hA hT Rsource mu) : mu ∈ Tset :=
    subset_convexHull ℝ _ (Or.inl hmu)
  let j := 𝓕.iU J ≫ 𝓕.p J
  let Γ := intertwiningRationalSubgroup F (𝓕.p I') (𝓕.iU I') j (innerAdelicPoint F G n.val)
  let measure := intertwiningMeasure F (𝓕.p I') (𝓕.iU I') j (innerAdelicPoint F G n.val)
  have hint (mu : X) (hmu : mu ∈ Tset) (g : AdelicGroupPoints F G) :
      Integrable (hK.intertwiningIntegrand (𝓕.iU I') j n.val φ' mu g) measure := by
    obtain ⟨m, ⟨e⟩⟩ := exists_complexParameterEquiv hG r.isCompatible.parabolic
    have hclosed := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
    let : LocallyCompactSpace (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)) :=
      hclosed.locallyCompactSpace
    let : PolishSpace (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)) :=
      hclosed.polishSpace
    let : BorelSpace (LeftCosetSpace Γ) := LeftCosetSpace.discreteQuotientBorelSpace Γ
      (isDiscrete_intertwiningRationalSubgroup F (𝓕.p I') (𝓕.iU I') j (innerAdelicPoint F G n.val))
    let integrand (s : Fin m → ℂ) := hK.intertwiningIntegrand (𝓕.iU I') j n.val φ' (e s) g
    have hinv : IsLeftInvariantUnder F G (parabolicUnipotentImage F (𝓕.p I') (𝓕.iU I')) φ' :=
      fun x hx y => hφ'.1 x (Subgroup.mem_sup_left hx) y
    have hmeas (s : Fin m → ℂ) : AEStronglyMeasurable (integrand s) measure :=
      (hK.continuous_intertwiningIntegrand (𝓕.iU I') j n.val hU.1.isUnipotent
        hinv hφ'.2.1.1 (e s) g).aestronglyMeasurable
    have hnorm (x : LeftCosetSpace Γ) : ConvexOn ℝ univ (fun s => ‖integrand s x‖) := by
      let y := (innerAdelicPoint F G n.val)⁻¹ *
        ((Quotient.out x :
          AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)) : AdelicGroupPoints F G) * g
      exact convexOn_norm_mul_cexp_linear (φ' y)
        (((complexParameterPairing F (𝓕.P I')).flip (hK.height y)).comp e.toLinearMap)
    have hunion : e ⁻¹' (S ∪ S') ⊆ {s | Integrable (integrand s) measure} := by
      intro s hs
      change e s ∈ S ∪ S' at hs
      rcases hs with hs | hs
      · exact hRsource (e s) hs g
      · exact hRreflected (e s) hs g
    have hHull := convexHull_min hunion (convex_setOf_integrable hmeas hnorm)
    have hmem : e.symm mu ∈ e ⁻¹' Tset := by simpa only [mem_preimage, e.apply_symm_apply] using hmu
    rw [hpreimage m e] at hmem
    have h := hHull hmem
    change Integrable (hK.intertwiningIntegrand (𝓕.iU I') j n.val φ' (e (e.symm mu)) g) measure at h
    rwa [e.apply_symm_apply] at h
  obtain ⟨v, hv, R, hR⟩ := 𝓕.exists_restricted_regular_midpoints f hf n c π hW hπ hpos
    Rsource Rreflected
  obtain ⟨k, Φ, coeff, D, hmer, hpoles, hD, hagree⟩ :=
    exists_invertedRootCuspidalTestExpansion_on hexp 𝓕 h₀ hKmax hLevi rho hsmooth hrho n c π
      hW hπ φ' hφ' Tset Rsource hTo hTc hsource hint
  obtain ⟨coeff', D', hmer', hpoles', heq⟩ :=
    𝓕.exists_restrict_invertedRootCoefficients f hf hpos coeff D hmer hpoles
  refine ⟨k, Φ, coeff', D', hmer', hpoles', R, fun lam hlam ψ hψ g => ?_⟩
  let mu := parameterRestrict f lam
  have hx : (2 : ℝ) • mu - v ∈ Tset := hsource _ (hR lam hlam)
  have hy : v ∈ Tset := subset_convexHull ℝ _ (Or.inr hv)
  have hmid : midpoint ℝ ((2 : ℝ) • mu - v) v = mu := by
    rw [midpoint_eq_smul_add, sub_add_cancel, smul_smul, invOf_mul_self, one_smul]
  have hmu : mu ∈ Tset := hmid ▸ (convex_convexHull ℝ (S ∪ S')).midpoint_mem hx hy
  rw [hagree mu hmu ψ hψ g]
  exact Finset.sum_congr rfl fun i _ => by rw [heq i lam (hD hmu)]

end Langlands.Global
