import Langlands.Global.AdelicRelativeTruncationGammaTermConeFit
import Langlands.Global.AdelicRelativeTruncationGammaTermPolyExpStatement
import Langlands.Global.AdelicWeakConstantTermPairingPolynomials

/-! # The integral over the relative split component of a `Γ'` term

For standard parabolic subgroups `R ⊆ Q` of the canonical standard parabolic family, the relative
split coordinates of the intrinsic family of `M_Q` (Library `relativeSplitVector`) are the
coordinates `splitCoordinateVector` of `𝔞_R^Q` used for the cone integral. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme

/-- Membership in the relative simple roots of a standard index. -/
theorem mem_relativeSimpleRoots_iff {F : Type} [Field F] [NumberField F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [IsAffine H.X.left]
    [LocallyOfFiniteType H.X.hom] (f : StandardParabolicFamily F H)
    (J : StandardIndex F H f.i f.ν) (α : characterLattice f.T) :
    α ∈ f.relativeSimpleRoots J ↔ α ∈ simpleRelativeRoots f.i f.ν \ J.val := by
  classical
  have : Mono f.i.hom.hom.left := f.maximalSplit.isSplitSubtorus.mono
  unfold relativeSimpleRoots
  rw [Finset.mem_filter, ArthurTruncation.mem_simpleFinset]
  rfl

end Langlands.Global.StandardParabolicFamily

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme AdelicGroupPoints RealTorusSpace ArthurParabolicSpaces
  Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S
set_option quotPrecheck false in
local notation "low[" SQ "]" => (𝓕).intrinsicStandardFamily ((𝓕).finsetIndex SQ)
set_option quotPrecheck false in
local notation "L[" SQ "," SR "," h "]" =>
  (𝓕).intrinsicStandardIndex ((𝓕).finsetIndex SQ) ((𝓕).finsetIndex SR) h

/-- The relative simple roots of the intrinsic index of `R ⊆ Q` are the roots of `Δ_0^Q ∖ Δ_0^R`. -/
theorem mem_intrinsic_relativeSimpleRoots_iff [IsAffine G.X.left] {SR SQ : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hle : Q[SR] ≤ Q[SQ]) (α : Roots) :
    α ∈ (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) ↔ α ∈ SQ ∧ α ∉ SR := by
  have hroots := ((𝓕).intrinsicStandardRootData Q[SQ]).2.2.1
  have hΔ : ∀ β ∈ SQ, β ∈ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have hr : α ∈ simpleRelativeRoots ((𝓕).torus Q[SQ]) ν ↔ α ∈ SQ ∧ α ∈ Δ :=
    Set.ext_iff.mp hroots α
  have hR : α ∈ ((Q[SR]).val : Set Roots) ↔ α ∈ SR ∧ α ∈ Δ := Iff.rfl
  have hfil := (low[SQ]).mem_relativeSimpleRoots_iff (L[SQ, SR, hle]) α
  refine hfil.trans ⟨fun h => ?_, fun h => ?_⟩
  · have h1' := hr.mp h.1
    exact ⟨h1'.1, fun h3 => h.2 (hR.mpr ⟨h3, h1'.2⟩)⟩
  · exact ⟨hr.mpr ⟨h.1, hΔ α h.1⟩, fun h3 => h.2 (hR.mp h3).1⟩

open scoped Classical in
/-- The identification of `Δ_0^Q ∖ Δ_0^R` with the relative simple roots of the intrinsic index. -/
def intrinsicRelativeSimpleRootsEquiv [IsAffine G.X.left] {SR SQ : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hle : Q[SR] ≤ Q[SQ]) :
    (SQ \ SR : Finset Roots) ≃ (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) :=
  Equiv.subtypeEquivRight fun α => by
    rw [Finset.mem_sdiff]
    exact (mem_intrinsic_relativeSimpleRoots_iff hG hi hν hSQ hle α).symm

open scoped Classical in
/-- **The relative split coordinates of the intrinsic family are the cone coordinates.** For
`R ⊆ Q`, the vector `∑_β y_β (β^∨)_R` of the relative split coordinates of the intrinsic family of
`M_Q` (Library `relativeSplitVector`, built from the coroots of `M_Q`) is
`splitCoordinateVector`, built from the coroots of `D`, at the same coordinates indexed by
`Δ_0^Q ∖ Δ_0^R`. The projected coroots agree by the Library theorem `nestedProjectedCoroots`. -/
theorem relativeSplitVector_intrinsic_eq [IsAffine G.X.left] {SR SQ : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (hle : Q[SR] ≤ Q[SQ])
    (hK : (SQ : Set Roots) ⊆ Δ) (x : (SQ \ SR : Finset Roots) → ℝ) :
    (low[SQ]).relativeSplitVector (L[SQ, SR, hle])
        (Equiv.piCongrLeft (fun _ => ℝ) (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) x) =
      ArthurRelative.splitCoordinateVector hG hi ν D SR SQ hK x := by
  have : IsAffineHom ((𝓕).M Q[SQ]).X.hom :=
    ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive.isAffineHom
  have : Mono (low[SQ]).i.hom.hom.left := (low[SQ]).maximalSplit.isSplitSubtorus.mono
  have hc : (low[SQ]).i ≫ ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ]) = i := (𝓕).torus_comp Q[SQ]
  have hI : ((L[SQ, SR, hle]).val : Set Roots) = (SR : Set Roots) := by
    change (SR : Set Roots) ∩ Δ = (SR : Set Roots)
    exact Set.inter_eq_left.mpr fun β hβ => hK (hRQ hβ)
  have hnest := @ArthurTruncation.nestedProjectedCoroots F _ G ((𝓕).M Q[SQ]) _ _ T i
    (low[SQ]).i _ (low[SQ]).maximalSplit.isSplitSubtorus.mono hG hi (low[SQ]).connectedReductive
    (low[SQ]).maximalSplit ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ]) ν D (low[SQ]).coroots hc hν
    (low[SQ]).generic (L[SQ, SR, hle]).val (Q[SR]).property (L[SQ, SR, hle]).property
  rw [StandardParabolicFamily.relativeSplitVector_apply,
    ArthurRelative.splitCoordinateVector_apply]
  symm
  refine Fintype.sum_equiv (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) _ _ fun α => ?_
  rw [Equiv.piCongrLeft_apply_apply]
  congr 1
  have h2 := hnest.2 ⟨α.1, StandardParabolicFamily.mem_relativeRoots_of_mem_relativeSimpleRoots _ _
      (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle α)⟩
    ⟨α.1, simpleRelativeRoots_subset_relativeRoots i ν (hK (Finset.mem_sdiff.mp α.2).1)⟩ rfl
  refine Eq.trans ?_ h2.symm
  exact congrArg (fun I => ArthurRelative.levelProjection hG hi ν D I
    (D.realCoroot ⟨α.1, simpleRelativeRoots_subset_relativeRoots i ν
      (hK (Finset.mem_sdiff.mp α.2).1)⟩)) hI.symm

open scoped Classical in
/-- **The split points in the cone coordinates.** Let `x ∈ ℝ^{Δ_0^Q ∖ Δ_0^R}` and let `b` be the point
of the relative positive split component of `R ∩ M_Q` with these relative split coordinates. Its
image `ι(b)` in `G(𝔸)` is the image of a point `a` of the positive split component `A_R` of `P_R`,
with `H_0(a) = v(x)` (`splitCoordinateVector`), and the modular density of the relative Iwasawa
coordinates at `b` is `a^{−2ρ_R}`. -/
theorem relativeSplitPoint_spec [IsAffine G.X.left] {SR SQ : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (hle : Q[SR] ≤ Q[SQ])
    (hKs : (SQ : Set Roots) ⊆ Δ) (x : (SQ \ SR : Finset Roots) → ℝ) :
    ∃ a ∈ (𝓕).positiveSplitComponent Q[SR],
      map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
          ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle])
            (Equiv.piCongrLeft (fun _ => ℝ) (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle)
              x)) =
        map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) a ∧
      height hi hK hρ (map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) a) =
        ArthurRelative.splitCoordinateVector hG hi ν D SR SQ hKs x ∧
      (∀ y : AdelicGroupPoints F G, height hi hK hρ (map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) a * y) =
        ArthurRelative.splitCoordinateVector hG hi ν D SR SQ hKs x + height hi hK hρ y) ∧
      ((((low[SQ]).relativeSplitCoordinateDensity (L[SQ, SR, hle])
          (Equiv.piCongrLeft (fun _ => ℝ) (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle)
            x)).toReal : ℝ) : ℂ) =
        parameterPower F ((𝓕).P Q[SR]) (-((2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SR]))) a := by
  set x' := Equiv.piCongrLeft (fun _ => ℝ) (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) x
    with hx'
  set b := ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle])).symm x' with hb
  set z := (low[SQ]).relativeParabolicSplitPoint (L[SQ, SR, hle]) b with hz
  have hpt : map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
      ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle]) x') =
      map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR])
        (map F ((low[SQ]).P (L[SQ, SR, hle])) ((𝓕).P Q[SR]) ((𝓕).intrinsicNestedParabolicHom hle) z) := by
    rw [← map_comp_apply_of_hom, (𝓕).intrinsicNestedParabolicHom_comp hle, hz,
      StandardParabolicFamily.relativeParabolicSplitPoint,
      StandardParabolicFamily.relativeSplitAdelicPoint]
    simp only [← map_comp_apply_of_hom, Category.assoc]
    rfl
  obtain ⟨t, ht1, ht2⟩ := (low[SQ]).exists_torusPoint_relativeSplitAdelicPoint (L[SQ, SR, hle]) x'
  rw [relativeSplitVector_intrinsic_eq hG hi hν D hSQ hRQ hle hKs x] at ht2
  have hti : map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
      ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle]) x') = map F T.toGrp G i t.val := by
    rw [ht1, ← map_comp_apply_of_hom]
    exact congrArg (fun f => map F T.toGrp G f t.val) ((𝓕).torus_comp Q[SQ])
  refine ⟨_, (𝓕).intrinsicNestedParabolicHom_positive hle
    ((low[SQ]).relativeParabolicSplitPoint_mem (L[SQ, SR, hle]) b), hpt, ?_, fun y => ?_, ?_⟩
  · rw [← hpt, hti]
    exact height_torus_eq hi hK hρ t.val ht2
  · rw [← hpt, hti, height_torus_mul hi hK hρ t.val y, height_torus_eq hi hK hρ t.val ht2]
  · have hd := (𝓕).relativePositiveDensity_toReal_eq hle b
    rw [← (𝓕).inv_norm_halfModulus_sq Q[SR]]
    exact congrArg (fun r : ℝ => (r : ℂ)) hd

open scoped Classical in
/-- **The integral over the relative split component is polynomial exponential.** Let `R ⊆ Q` and
let `φ` be continuous and left invariant under `Q(F) U_Q(𝔸)`. Suppose `φ_R = ∑_{j<k} f_j` and
`ψ_R = ∑_{j'<k'} f'_{j'}`, with polynomial orbits of degree at most `n` for both families and
exponents `λ_j` and `λ'_{j'}`, respectively. Fix `y ∈ G(𝔸)`. In the relative split coordinates
`x ∈ ℝ^{Δ_0^Q ∖ Δ_0^R}` of `R ∩ M_Q`, with split points `ι(b(x))` and modular density `δ(x)`, the
function
`X ↦ ∫ δ(x) Λ^{T,R} φ(ι(b(x)) y) Γ'^Q_R(H_0(ι(b(x)) y) − T, X) conj(ψ_R(ι(b(x)) y)) dx`
lies in `PE_{≤ k k' 2^{|Δ_0^Q ∖ Δ_0^R|} (2n + 1)}` with the exponents `relativeGammaTermExponent`. -/
theorem splitIntegral_isPolyExpWithin [IsAffine G.X.left] {SR SQ : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (hle : Q[SR] ≤ Q[SQ])
    (hKs : (SQ : Set Roots) ⊆ Δ) (Tp : V T) {φ ψ : AdelicGroupPoints F G → ℂ}
    (hc : Continuous φ)
    (hinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p ((𝓕).finsetIndex SQ))
      ((𝓕).iU ((𝓕).finsetIndex SQ)) ((𝓕).l ((𝓕).finsetIndex SQ))) φ)
    {k k' n : ℕ} {lam : Fin k → ComplexCharacterParameter F ((𝓕).P Q[SR])}
    {lam' : Fin k' → ComplexCharacterParameter F ((𝓕).P Q[SR])}
    {f : Fin k → AdelicGroupPoints F G → ℂ} {f' : Fin k' → AdelicGroupPoints F G → ℂ}
    (hf : ∀ j, (𝓕).HasPolynomialOrbit Q[SR] (lam j) n (f j))
    (hf' : ∀ j, (𝓕).HasPolynomialOrbit Q[SR] (lam' j) n (f' j))
    (hdec : (𝓕).constantTerm Q[SR] φ = ∑ j, f j)
    (hdec' : (𝓕).constantTerm Q[SR] ψ = ∑ j, f' j) (y : AdelicGroupPoints F G) :
    Langlands.Analysis.IsPolyExpWithin
      {ℓ | ∃ (SR' : Finset Roots) (_ : SR ⊆ SR') (_ : SR' ⊆ SQ) (j : Fin k) (j' : Fin k'),
        ℓ = relativeGammaTermExponent F i ν hG hi hν D (SQ : Set Roots) (SR' : Set Roots) Q[SR]
          (lam j) (lam' j')}
      (k * k' * (2 ^ Fintype.card (SQ \ SR : Finset Roots) * (n + n + 1)))
      (fun X => ∫ x : (SQ \ SR : Finset Roots) → ℝ,
        ((((low[SQ]).relativeSplitCoordinateDensity (L[SQ, SR, hle])
          (Equiv.piCongrLeft (fun _ => ℝ) (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle)
            x)).toReal : ℝ) : ℂ) *
        (relativeTruncation hG hi D hK hρ SR Tp φ
            (map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
              ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle])
                (Equiv.piCongrLeft (fun _ => ℝ)
                  (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) x)) * y) *
          (ArthurRelative.gammaPrime hG hi ν D SR SQ
            (height hi hK hρ (map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
              ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle])
                (Equiv.piCongrLeft (fun _ => ℝ)
                  (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) x)) * y) - Tp) X : ℂ) *
          (starRingEnd ℂ) ((𝓕).constantTerm Q[SR] ψ
            (map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
              ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle])
                (Equiv.piCongrLeft (fun _ => ℝ)
                  (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) x)) * y)))) := by
  obtain ⟨p, q, hp, hq, hexp⟩ := relativeTruncation_mul_conj_constantTerm_expansion hG hi hν D hK hρ
    hRQ hSQ Tp hc hinv hf hf' hdec hdec' y
  set Z := height hi hK hρ y - Tp with hZ
  set v := ArthurRelative.splitCoordinateVector hG hi ν D SR SQ hKs with hv
  let Lc : ((SQ \ SR : Finset Roots) → ℝ) →ₗ[ℝ] RealCharacterDual F ((𝓕).P Q[SR]) :=
    (toCharacterDual F i ν (Q[SR]).1).comp v
  let Λ : Fin k × Fin k' → V T →ₗ[ℝ] ℂ := fun jj =>
    (complexParameterPairing F ((𝓕).P Q[SR]) (lam jj.1 + parameterConj F _ (lam' jj.2) -
      (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SR]))).comp (toCharacterDual F i ν (Q[SR]).1)
  let P : Fin k × Fin k' → ((SQ \ SR : Finset Roots) → ℝ) → ℂ := fun jj x =>
    p jj.1 (Lc x) * (starRingEnd ℂ) (q jj.2 (Lc x))
  have hP : ∀ jj, P jj ∈ polynomialFunctions ((SQ \ SR : Finset Roots) → ℝ) (n + n) := fun jj =>
    Langlands.Analysis.PolyExpLimit.mul_mem_pol (polynomialFunctions_comp_linear Lc (hp jj.1))
      (polynomialFunctions_conj (polynomialFunctions_comp_linear Lc (hq jj.2)))
  have hpoint : ∀ (X : V T) (x : (SQ \ SR : Finset Roots) → ℝ),
      ((((low[SQ]).relativeSplitCoordinateDensity (L[SQ, SR, hle])
          (Equiv.piCongrLeft (fun _ => ℝ) (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle)
            x)).toReal : ℝ) : ℂ) *
        (relativeTruncation hG hi D hK hρ SR Tp φ
            (map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
              ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle])
                (Equiv.piCongrLeft (fun _ => ℝ)
                  (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) x)) * y) *
          (ArthurRelative.gammaPrime hG hi ν D SR SQ
            (height hi hK hρ (map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
              ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle])
                (Equiv.piCongrLeft (fun _ => ℝ)
                  (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) x)) * y) - Tp) X : ℂ) *
          (starRingEnd ℂ) ((𝓕).constantTerm Q[SR] ψ
            (map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
              ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle])
                (Equiv.piCongrLeft (fun _ => ℝ)
                  (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) x)) * y))) =
      ∑ jj : Fin k × Fin k', Complex.exp (Λ jj (v x)) * P jj x *
        (ArthurRelative.gammaPrime hG hi ν D SR SQ (v x + Z) X : ℂ) := by
    intro X x
    obtain ⟨a, ha, hpt, hH, hHy, hδ⟩ :=
      relativeSplitPoint_spec hG hi hν D hK hρ hSQ hRQ hle hKs x
    rw [hpt, hδ, hHy, add_sub_assoc]
    have he := hexp ⟨a, ha⟩
    have hlog : characterLog F ((𝓕).P Q[SR]) a = Lc x := by
      rw [characterLog_eq_toCharacterDual_height hG hi hν hK hρ Q[SR] a, hH]
      rfl
    simp only at he
    rw [hlog] at he
    have hrhs : ∑ jj : Fin k × Fin k', Complex.exp (Λ jj (v x)) * P jj x *
        (ArthurRelative.gammaPrime hG hi ν D SR SQ (v x + Z) X : ℂ) =
        (∑ j, ∑ j', parameterPower F ((𝓕).P Q[SR])
            (lam j + parameterConj F ((𝓕).P Q[SR]) (lam' j') -
              (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SR])) a *
          (p j (Lc x) * (starRingEnd ℂ) (q j' (Lc x)))) *
          (ArthurRelative.gammaPrime hG hi ν D SR SQ (v x + Z) X : ℂ) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j' _ => ?_
      simp only [parameterPower, hlog, Λ, P, Lc]
      rfl
    rw [hrhs, ← he]
    ring
  have hsum : ∀ X : V T, (∫ x : (SQ \ SR : Finset Roots) → ℝ,
      ((((low[SQ]).relativeSplitCoordinateDensity (L[SQ, SR, hle])
          (Equiv.piCongrLeft (fun _ => ℝ) (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle)
            x)).toReal : ℝ) : ℂ) *
        (relativeTruncation hG hi D hK hρ SR Tp φ
            (map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
              ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle])
                (Equiv.piCongrLeft (fun _ => ℝ)
                  (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) x)) * y) *
          (ArthurRelative.gammaPrime hG hi ν D SR SQ
            (height hi hK hρ (map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
              ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle])
                (Equiv.piCongrLeft (fun _ => ℝ)
                  (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) x)) * y) - Tp) X : ℂ) *
          (starRingEnd ℂ) ((𝓕).constantTerm Q[SR] ψ
            (map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
              ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle])
                (Equiv.piCongrLeft (fun _ => ℝ)
                  (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) x)) * y)))) =
      ∑ jj ∈ (Finset.univ : Finset (Fin k × Fin k')), ∫ x : (SQ \ SR : Finset Roots) → ℝ,
        Complex.exp (Λ jj (v x)) * P jj x *
          (ArthurRelative.gammaPrime hG hi ν D SR SQ (v x + Z) X : ℂ) := by
    intro X
    simp_rw [hpoint X]
    exact MeasureTheory.integral_finsetSum _ fun jj _ =>
      ArthurRelative.gammaTerm_integrable hG hi D hν hRQ hKs ((Λ jj).comp v)
        (Langlands.Analysis.ConeIntegral.continuous_of_mem_pol (hP jj)) Z X
  have hterm : ∀ jj ∈ (Finset.univ : Finset (Fin k × Fin k')),
      Langlands.Analysis.IsPolyExpWithin
        {ℓ | ∃ (SR' : Finset Roots) (_ : SR ⊆ SR') (_ : SR' ⊆ SQ) (j : Fin k) (j' : Fin k'),
          ℓ = relativeGammaTermExponent F i ν hG hi hν D (SQ : Set Roots) (SR' : Set Roots) Q[SR]
            (lam j) (lam' j')}
        (2 ^ Fintype.card (SQ \ SR : Finset Roots) * (n + n + 1))
        (fun X => ∫ x : (SQ \ SR : Finset Roots) → ℝ, Complex.exp (Λ jj (v x)) * P jj x *
          (ArthurRelative.gammaPrime hG hi ν D SR SQ (v x + Z) X : ℂ)) := by
    intro jj _
    refine (ArthurRelative.gammaTerm_integral_isPolyExpWithin_levelProjection hG hi D hν hRQ hKs
      (Λ jj) (hP jj) Z).mono_exponents ?_
    rintro _ ⟨S, rfl⟩
    refine ⟨SR ∪ S.image Subtype.val, Finset.subset_union_left,
      Finset.union_subset hRQ fun β hβ => ?_, jj.1, jj.2, rfl⟩
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp hβ
    exact (Finset.mem_sdiff.mp α.2).1
  refine ((Langlands.Analysis.IsPolyExpWithin.finset_sum _ hterm).congr fun X =>
    (hsum X).symm).mono_bound ?_
  simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

end Langlands.Global.ArthurTruncation
