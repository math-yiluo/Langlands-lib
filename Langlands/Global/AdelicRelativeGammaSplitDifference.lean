import Langlands.Global.AdelicRelativeGammaAllRootTerm
import Langlands.Global.AdelicRelativeChamberEdgeCoordinates
import Langlands.Global.AdelicRelativeTruncationGammaTermSplitIntegral

/-! # The translated difference in the relative split integral

After averaging the second form over the radical, the difference between
two displacements has only proper intermediate exponents. The normalized
edge condition excludes the zero map from these exponents.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Finset
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurParabolicSpaces
open Langlands.Analysis (IsPolyExpWithin)

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν

set_option quotPrecheck false

local notation "Q[" R "]" => (Fam).finsetIndex R
local notation "M[" R "]" => (Fam).M Q[R]
local notation "low[" R "]" => (Fam).intrinsicStandardFamily Q[R]
local notation "L[" SQ "," SR "," h "]" => (Fam).intrinsicStandardIndex Q[SQ] Q[SR] h
local notation "incl[" R "]" => map F (M[R]) G ((Fam).l Q[R] ≫ (Fam).p Q[R])
local notation "H₀" => height hi hK hρ

/-- The lower Levi integrand integrated in the relative split coordinates
after taking the constant term of the second factor. -/
def relativeGammaSplitIntegral {SR SQ : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hle : Q[SR] ≤ Q[SQ])
    (Tp : V T) (φ ψ : Points → ℂ) (y : Points) (Y : V T) : ℂ :=
  let chart := Equiv.piCongrLeft (fun _ => ℝ) (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle)
  ∫ x : (SQ \ SR : Finset Roots) → ℝ,
    ((((low[SQ]).relativeSplitCoordinateDensity L[SQ,SR,hle] (chart x)).toReal : ℝ) : ℂ) *
      (relativeTruncation hG hi D hK hρ SR Tp φ
        (incl[SQ] ((low[SQ]).relativeSplitAdelicPoint L[SQ,SR,hle] (chart x)) * y) *
        (ArthurRelative.gammaPrime hG hi ν D SR SQ
          (H₀ (incl[SQ] ((low[SQ]).relativeSplitAdelicPoint L[SQ,SR,hle] (chart x)) * y) - Tp) Y : ℂ) *
        (starRingEnd ℂ) ((Fam).constantTerm Q[SR] ψ
          (incl[SQ] ((low[SQ]).relativeSplitAdelicPoint L[SQ,SR,hle] (chart x)) * y)))

/-- The exponent set for the shifted-minus-unshifted relative split integral. -/
def properRelativeGammaExponents {SR SQ : Finset Roots} {k k' : ℕ}
    (lam : Fin k → ComplexCharacterParameter F ((Fam).P Q[SR]))
    (lam' : Fin k' → ComplexCharacterParameter F ((Fam).P Q[SR])) :
    Set (V T →ₗ[ℝ] ℂ) :=
  {ℓ | ∃ J' : Set Roots, (SR : Set Roots) ⊆ J' ∧ J' ⊂ (SQ : Set Roots) ∧
    ∃ j j', ℓ = relativeGammaTermExponent F i ν hG hi hν D (SQ : Set Roots) J' Q[SR]
      (lam j) (lam' j')}

local notation "Lbs[" R "," k "]" => Fin k → ComplexCharacterParameter F ((Fam).P Q[R])
local notation "E₀[" P "," R "," x "," y "]" =>
  relativeTruncatedInnerProductExponent F i ν hG hi hν D (P : Set Roots) Q[R] x y

/-- The edge test for a pair of finite families at the lower parabolic. -/
def HasRegularRelativePairLabels {SR SQ : Finset Roots} {k k' : ℕ}
    (lam : Lbs[SR,k]) (lam' : Lbs[SR,k']) : Prop :=
  ∀ j j' (α : Roots), α ∈ SQ → α ∉ SR →
    ∀ H : V T, (∀ β ∈ SR, eval T β H = 0) →
    ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) H = 0 →
    (∀ β ∈ SQ, β ∉ SR → eval T β H = if β = α then 1 else 0) →
    E₀[SQ,SR,lam j,lam' j'] H ≠ 0

omit [NumberField F] in
private theorem splitDifference_roots {SR : Finset Roots} (hSR : SR ⊆ simpleFinset ν hG hi) :
    (Q[SR].val : Set Roots) = (SR : Set Roots) := by
  change (SR : Set Roots) ∩ Δ = (SR : Set Roots)
  exact Set.inter_eq_left.mpr fun _ hr => (mem_simpleFinset hG hi).mp (hSR hr)

theorem zero_notMem_properRelativeGammaExponents {SR SQ : Finset Roots} {k k' : ℕ}
    (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ simpleFinset ν hG hi)
    {lam : Lbs[SR,k]} {lam' : Lbs[SR,k']}
    (hedge : HasRegularRelativePairLabels hG hi hν D (SQ := SQ) lam lam') :
    0 ∉ properRelativeGammaExponents hG hi hν D (SQ := SQ) lam lam' := by
  intro hz
  obtain ⟨J', hRJ, hJQ, j, j', h⟩ := hz
  have hSR := splitDifference_roots hG hi hν (hRQ.trans hSQ)
  have hK' : (SQ : Set Roots) ⊆ Δ := fun _ ha => (mem_simpleFinset hG hi).mp (hSQ ha)
  have hn := relativeGammaTermExponent_ne_zero_of_edge hG hi hν D hK' hJQ Q[SR]
    (hSR.symm ▸ hRJ) (lam j) (lam' j') (fun α ha haR H hR hQ hH => by
      rw [hSR] at haR hR hH
      exact hedge j j' α ha haR H hR hQ hH)
  exact hn h.symm

omit [NumberField F] in
theorem properRelativeGamma_union_image {R P : Finset Roots} (hRP : R ⊆ P)
    {S : Finset (P \ R : Finset Roots)} (hS : S ≠ Finset.univ) :
    ((R ∪ S.image Subtype.val : Finset Roots) : Set Roots) ⊂ (P : Set Roots) := by
  obtain ⟨a, ha⟩ : ∃ a : (P \ R : Finset Roots), a ∉ S := by
    by_contra! h
    exact hS (Finset.eq_univ_of_forall h)
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro b hb
    rcases Finset.mem_union.mp hb with hb | hb
    · exact hRP hb
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_sdiff.mp j.property).1
  · intro he
    have hmem : a.val ∈ R ∪ S.image Subtype.val := by
      change a.val ∈ ((R ∪ S.image Subtype.val : Finset Roots) : Set Roots)
      rw [he]
      exact (Finset.mem_sdiff.mp a.property).1
    rcases Finset.mem_union.mp hmem with hmem | hmem
    · exact (Finset.mem_sdiff.mp a.property).2 hmem
    · obtain ⟨j, hj, hj'⟩ := Finset.mem_image.mp hmem
      exact ha (Subtype.ext hj' ▸ hj)

set_option maxHeartbeats 3500000 in
/-- The relative split integral difference has only the nonzero exponents
of proper intermediate parabolics on the regular exponent domain. -/
theorem relativeGammaSplitIntegral_sub_translate {SR SQ : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (hle : Q[SR] ≤ Q[SQ])
    (Tp : V T) {φ ψ : Points → ℂ} (hφ : Continuous φ)
    (hinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((Fam).p Q[SQ])
      ((Fam).iU Q[SQ]) ((Fam).l Q[SQ])) φ)
    {k k' n : ℕ} {lam : Lbs[SR,k]} {lam' : Lbs[SR,k']}
    {f : Fin k → Points → ℂ} {f' : Fin k' → Points → ℂ}
    (hf : ∀ j, (Fam).HasPolynomialOrbit Q[SR] (lam j) n (f j))
    (hf' : ∀ j, (Fam).HasPolynomialOrbit Q[SR] (lam' j) n (f' j))
    (hdec : (Fam).constantTerm Q[SR] φ = ∑ j, f j)
    (hdec' : (Fam).constantTerm Q[SR] ψ = ∑ j, f' j)
    (hedge : HasRegularRelativePairLabels hG hi hν D (SQ := SQ) lam lam') (y : Points) (B : V T) :
    let m := (2 ^ Fintype.card (SQ \ SR : Finset Roots) - 1) * (n + n + 1)
    IsPolyExpWithin (properRelativeGammaExponents hG hi hν D (SQ := SQ) lam lam')
      (k * k' * (m + m))
      (fun X => relativeGammaSplitIntegral hG hi hν D hK hρ hSQ hle Tp φ ψ y (X + B) -
        relativeGammaSplitIntegral hG hi hν D hK hρ hSQ hle Tp φ ψ y X) := by
  intro m
  have hKs : (SQ : Set Roots) ⊆ Δ := fun _ ha => (mem_simpleFinset hG hi).mp (hSQ ha)
  have hRs := splitDifference_roots hG hi hν (hRQ.trans hSQ)
  obtain ⟨p, q, hp, hq, hexp⟩ := relativeTruncation_mul_conj_constantTerm_expansion hG hi hν D hK hρ
    hRQ hSQ Tp hφ hinv hf hf' hdec hdec' y
  let Xco := (SQ \ SR : Finset Roots) → ℝ
  let v : Xco →ₗ[ℝ] V T := ArthurRelative.splitCoordinateVector hG hi ν D SR SQ hKs
  let Z := H₀ y - Tp
  let Lc : Xco →ₗ[ℝ] RealCharacterDual F ((Fam).P Q[SR]) :=
    (toCharacterDual F i ν (Q[SR]).val).comp v
  let unnorm (jj : Fin k × Fin k') :=
    lam jj.1 + parameterConj F _ (lam' jj.2) - (2 : ℂ) • halfModulusParameter F ((Fam).P Q[SR])
  let Λ (jj : Fin k × Fin k') : V T →ₗ[ℝ] ℂ :=
    (complexParameterPairing F ((Fam).P Q[SR]) (unnorm jj)).comp
      (toCharacterDual F i ν (Q[SR]).val)
  let P (jj : Fin k × Fin k') (x : Xco) := p jj.1 (Lc x) * (starRingEnd ℂ) (q jj.2 (Lc x))
  have hP (jj : Fin k × Fin k') : P jj ∈ polynomialFunctions Xco (n + n) :=
    Langlands.Analysis.PolyExpLimit.mul_mem_pol (polynomialFunctions_comp_linear Lc (hp jj.1))
      (polynomialFunctions_conj (polynomialFunctions_comp_linear Lc (hq jj.2)))
  let term (jj : Fin k × Fin k') (X : V T) (x : Xco) :=
    Complex.exp (Λ jj (v x)) * P jj x * (ArthurRelative.gammaPrime hG hi ν D SR SQ (v x + Z) X : ℂ)
  have hintegral (X : V T) :
      relativeGammaSplitIntegral hG hi hν D hK hρ hSQ hle Tp φ ψ y X =
        ∑ jj : Fin k × Fin k', ∫ x : Xco, term jj X x := by
    unfold relativeGammaSplitIntegral
    dsimp only
    have hx (x : Xco) := relativeSplitPoint_spec hG hi hν D hK hρ hSQ hRQ hle hKs x
    choose a ha hpt hH hHy hδ using hx
    simp_rw [hpt, hδ, hHy, add_sub_assoc]
    have horbit (x : Xco) := hexp ⟨a x, ha x⟩
    have hlog (x : Xco) : characterLog F ((Fam).P Q[SR]) (a x) = Lc x := by
      rw [characterLog_eq_toCharacterDual_height hG hi hν hK hρ Q[SR] (a x), hH x]
      rfl
    simp only at horbit
    simp_rw [hlog] at horbit
    have hprod (x : Xco) :
        (∑ jj : Fin k × Fin k', Complex.exp (Λ jj (v x)) * P jj x) =
          ∑ j, ∑ j', parameterPower F ((Fam).P Q[SR]) (unnorm (j,j')) (a x) *
            (p j (Lc x) * (starRingEnd ℂ) (q j' (Lc x))) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
      simp only [parameterPower, hlog, Λ, P, Lc]
      rfl
    trans ∫ x : Xco, ∑ jj : Fin k × Fin k', term jj X x
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [term, ← Finset.sum_mul, hprod x, unnorm, ← horbit x, Z, v]
      ring
    · exact integral_finsetSum _ fun jj _ =>
        ArthurRelative.gammaTerm_integrable hG hi D hν hRQ hKs ((Λ jj).comp v)
          (Langlands.Analysis.ConeIntegral.continuous_of_mem_pol (hP jj)) Z X
  let e := Langlands.Analysis.ConeIntegral.coneEquiv
    (ArthurRelative.mixed_bijective hG hi D hν hRQ hKs) Finset.univ
  have hΛ (jj : Fin k × Fin k') (α : (SQ \ SR : Finset Roots)) :
      Λ jj (v (e (Langlands.Analysis.ConeIntegral.bvec α))) ≠ 0 := by
    let H := -(v (e (Langlands.Analysis.ConeIntegral.bvec α)))
    have hEdge := ArthurRelative.allRootCone_normalizedEdge hG hi D hν hRQ hKs α
    change (∀ β ∈ SR, eval T β H = 0) ∧
      ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) H = 0 ∧ _ at hEdge
    have hopen := hedge jj.1 jj.2 α.val (Finset.mem_sdiff.mp α.property).1
      (Finset.mem_sdiff.mp α.property).2 H hEdge.1 hEdge.2.1 hEdge.2.2
    change Λ jj (H - ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) H) ≠ 0 at hopen
    rw [hEdge.2.1, sub_zero, show H = -v (e (Langlands.Analysis.ConeIntegral.bvec α)) from rfl,
      map_neg, neg_ne_zero] at hopen
    exact hopen
  have hterm (jj : Fin k × Fin k') :
      IsPolyExpWithin (properRelativeGammaExponents hG hi hν D (SQ := SQ) lam lam')
        (m + m) (fun X => (∫ x, term jj (X + B) x) - ∫ x, term jj X x) := by
    refine (ArthurRelative.relativeGammaIntegral_sub_translate hG hi D hν hRQ hKs
      (Λ jj) (hΛ jj) Z B (hP jj)).mono_exponents ?_
    rintro ℓ ⟨S, hS, rfl⟩
    refine ⟨((SR ∪ S.image Subtype.val : Finset Roots) : Set Roots), ?_,
      properRelativeGamma_union_image hRQ hS, jj.1, jj.2, rfl⟩
    exact fun α ha => Finset.mem_union_left _ ha
  have hsum := IsPolyExpWithin.finset_sum (Finset.univ : Finset (Fin k × Fin k'))
    (fun jj _ => hterm jj)
  simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using
    hsum.congr (fun X => by rw [Finset.sum_sub_distrib, hintegral, hintegral])

end Langlands.Global.ArthurTruncation
