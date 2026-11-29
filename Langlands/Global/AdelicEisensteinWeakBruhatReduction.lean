import Langlands.Global.AdelicEisensteinWeakBruhatConstantTerm
import Langlands.Global.AdelicWeakBruhatUnitaryAssembly
import Langlands.Global.AdelicAutomorphicExponentDecompositionStatement

/-! # Reduction of the weak Bruhat constant-term formula

Delorme 2023, (4.3), follows from three analytic inputs on the constant term of an Eisenstein
series `E(φ, λ)` along a standard parabolic `P_J`, written as the Bruhat sum of
`StandardBruhatConstantTermStatement` in the convergence chamber (Lapid 2011, Proposition 4):

* `EisensteinFullSourceBruhatContinuationStatement`: the relative Eisenstein summands with full
  source intersection continue meromorphically, holomorphic on a common domain containing the
  imaginary axis, with automorphic imaginary specializations (Lapid 2011, (12));
* `EisensteinProperSourceBruhatExponentStatement`: the sum of the summands with proper source
  intersection has a fixed finite list of affine exponent labels on the convergence chamber, each
  with offset of nonzero real part (Lapid 2011, (13) and Lemma 6);
* `EisensteinImaginaryConstantTermStatement`: the constant term along `P_J` of the continuation is
  pointwise meromorphic, holomorphic on a domain containing the imaginary axis, and automorphic on
  `U_J(𝔸) M_J(F) \ G(𝔸)` at imaginary parameters;

together with the finite exponent decomposition of automorphic functions
(`AutomorphicExponentDecompositionStatement`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

/-- **Continuation of the full-source Bruhat summands** (Lapid 2011, Proposition 4 and (12);
Mœglin–Waldspurger II.1.7 and IV.1.11; Lapid 2011, Proposition 6). The data and hypotheses are
those of `EisensteinWeakBruhatConstantTermStatement` without the Eisenstein continuation `E`
and its domain. For every minimal Weyl element `w` with full source intersection, `P_w = P_I`,
the relative Eisenstein summand `E^{P_J}_{Q_w}(M(w, λ) φ, wλ)` of the standard Bruhat
expansion (`summand`) has a meromorphic continuation in `λ`, pointwise in `g`, with the
summand on a convergence chamber; the continuations are holomorphic on one domain `D`
containing the imaginary axis `i 𝔞_{P_I}^*`, and at every imaginary parameter they are
automorphic on `U_J(𝔸) M_J(F) \ G(𝔸)` for `K_∞ = K ∩ G(𝔸_∞)` and `rho`. -/
def EisensteinFullSourceBruhatContinuationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (I J : StandardIndex F G fam.i fam.ν)
    (b : fam.StandardBruhatConstantTermData I J)
    (K : Subgroup (AdelicGroupPoints F G)) (hKI : IsIwasawaCompact (fam.p I) K)
    (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K),
    IsMaximalCompactSubgroup F G K →
    (∀ L, IsMaximalCompactSubgroup F (fam.M L)
      (K.comap (map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom)) →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom),
      IsClosedSubgroup rho →
    ∀ (φ : AdelicGroupPoints F G → ℂ),
      IsSquareIntegrableInducedForm K hKI.isCompact rho hsmooth
        (adelicDifferentialCommutator_of_smooth F G hsmooth) (fam.p I) (fam.iU I) (fam.l I) φ →
    ∀ [IsClosedImmersion (fam.p I).hom.hom.left]
      (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
      [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
      [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
      (hA : IsSplitTorus (fam.A I).toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    ∃ (term : b.FullSourceIndex → ComplexCharacterParameter F (fam.P I) → AdelicGroupPoints F G → ℂ)
      (D : Set (ComplexCharacterParameter F (fam.P I))),
      Set.range (imaginaryParameter F (fam.P I)) ⊆ D ∧
      (∀ w g, IsMeromorphicInCoordinatesOn (fun lam => term w lam g) D) ∧
      (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
        ∀ w : b.FullSourceIndex, term w lam = b.summand hKmin w.val φ lam) ∧
      ∀ (x : RealCharacterParameter F (fam.P I)) (w : b.FullSourceIndex),
        fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho J
          (term w (imaginaryParameter F (fam.P I) x))

open Classical in
/-- **Nonunitary exponents of the proper-source Bruhat summands** (Lapid 2011, (13) and Lemma 6;
Mœglin–Waldspurger I.4.11). The data and hypotheses are those of
`EisensteinWeakBruhatConstantTermStatement` without the Eisenstein continuation `E` and its
domain. The sum of the summands `E^{P_J}_{Q_w}(M(w, λ) φ_{P_w}, wλ)` over the minimal Weyl
elements `w` whose source intersection `P_w` is a proper parabolic of `P_I` has, on some
convergence chamber, a fixed finite list of affine exponent labels along `𝔄_J` with bounded
polynomial degrees (`HasNonunitaryAffineExponentExpansion`). The labels are `[w(λ + μ)]_J` for
the exponents `μ` of the constant term `φ_{P_w}`; their linear parts preserve imaginary
parameters and, by the square integrability of `φ`, their offsets `[wμ]_J` have nonzero real
part. -/
def EisensteinProperSourceBruhatExponentStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (I J : StandardIndex F G fam.i fam.ν)
    (b : fam.StandardBruhatConstantTermData I J)
    (K : Subgroup (AdelicGroupPoints F G)) (hKI : IsIwasawaCompact (fam.p I) K)
    (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K),
    IsMaximalCompactSubgroup F G K →
    (∀ L, IsMaximalCompactSubgroup F (fam.M L)
      (K.comap (map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom)) →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom),
      IsClosedSubgroup rho →
    ∀ (φ : AdelicGroupPoints F G → ℂ),
      IsSquareIntegrableInducedForm K hKI.isCompact rho hsmooth
        (adelicDifferentialCommutator_of_smooth F G hsmooth) (fam.p I) (fam.iU I) (fam.l I) φ →
    ∀ [IsClosedImmersion (fam.p I).hom.hom.left]
      (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
      [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
      [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
      (hA : IsSplitTorus (fam.A I).toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    ∃ R : ℝ, StandardParabolicFamily.HasNonunitaryAffineExponentExpansion (fam := fam) J
      {lam | r.IsRegularParameter hA hT R lam}
      (fun lam => ∑ w ∈ Finset.univ.filter (fun w : b.Index => b.sourceIndex w ≠ I),
        b.summand hKmin w φ lam)

/-- **The constant term of an Eisenstein series on the imaginary axis** (Bernstein–Lapid 2024,
Theorem 2.3; Lapid 2011, Proposition 6; Mœglin–Waldspurger I.2.6 and IV.1.11). The data and
hypotheses are those of `EisensteinWeakBruhatConstantTermStatement`, without the Bruhat data.
For the given continuation `E` of the Eisenstein series and every standard index `J`, the
constant term `λ ↦ E(λ)_{P_J}(g)` is meromorphic, pointwise in `g`, with one domain of
holomorphy containing the imaginary axis, and at every imaginary parameter `E(λ)_{P_J}` is
automorphic on `U_J(𝔸) M_J(F) \ G(𝔸)` for `K_∞ = K ∩ G(𝔸_∞)` and `rho`. -/
def EisensteinImaginaryConstantTermStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (I J : StandardIndex F G fam.i fam.ν)
    (K : Subgroup (AdelicGroupPoints F G)) (hKI : IsIwasawaCompact (fam.p I) K),
    IsMaximalCompactSubgroup F G K →
    (∀ L, IsMaximalCompactSubgroup F (fam.M L)
      (K.comap (map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom)) →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom),
      IsClosedSubgroup rho →
    ∀ (φ : AdelicGroupPoints F G → ℂ),
      IsSquareIntegrableInducedForm K hKI.isCompact rho hsmooth
        (adelicDifferentialCommutator_of_smooth F G hsmooth) (fam.p I) (fam.iU I) (fam.l I) φ →
    ∀ [IsClosedImmersion (fam.p I).hom.hom.left]
      (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
      [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
      [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
      (hA : IsSplitTorus (fam.A I).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
      (E : ComplexCharacterParameter F (fam.P I) → AdelicGroupPoints F G → ℂ)
      (DE : Set (ComplexCharacterParameter F (fam.P I))),
      Set.range (imaginaryParameter F (fam.P I)) ⊆ DE →
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
      (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKI.eisensteinSeries φ lam) →
    ∃ D : Set (ComplexCharacterParameter F (fam.P I)),
      Set.range (imaginaryParameter F (fam.P I)) ⊆ D ∧
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => fam.constantTerm J (E lam) g) D) ∧
      ∀ x : RealCharacterParameter F (fam.P I),
        fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho J
          (fam.constantTerm J (E (imaginaryParameter F (fam.P I) x)))

/-- The weak Bruhat constant-term formula follows from the continuation of the full-source
summands, the nonunitary exponents of the proper-source summands, the imaginary-axis behaviour
of the constant term of the Eisenstein continuation and the finite exponent decomposition of
automorphic functions. -/
def EisensteinWeakBruhatReductionStatement : Prop :=
  EisensteinFullSourceBruhatContinuationStatement →
    EisensteinProperSourceBruhatExponentStatement →
    EisensteinImaginaryConstantTermStatement →
    AutomorphicExponentDecompositionStatement.{0} →
    EisensteinWeakBruhatConstantTermStatement

namespace StandardParabolicFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G}

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Param[" J "]" => ComplexCharacterParameter F (fam.P J)
local notation "Fun" => (AdelicGroupPoints F G → ℂ)

/-- A difference of two functions meromorphic in coordinates with one domain is meromorphic in
coordinates with that domain. -/
private theorem isMeromorphicInCoordinatesOn_sub {X : Type*} [AddCommGroup X] [Module ℂ X]
    {f g : X → ℂ} {U : Set X} (hf : IsMeromorphicInCoordinatesOn f U)
    (hg : IsMeromorphicInCoordinatesOn g U) :
    IsMeromorphicInCoordinatesOn (fun x => f x - g x) U := by
  refine ⟨hf.1, fun n e => ?_⟩
  have h := (hf.2 n e).add_sameDomain (hg.2 n e).neg
  convert h using 1
  funext s
  simp [sub_eq_add_neg]

/-- A finite sum of functions meromorphic in coordinates with one domain is meromorphic in
coordinates with that domain. -/
private theorem isMeromorphicInCoordinatesOn_sum {X : Type*} [AddCommGroup X] [Module ℂ X]
    {κ : Type*} (t : Finset κ) {f : κ → X → ℂ} {U : Set X} (hfin : FiniteDimensional ℂ X)
    (hU : IsOpenDenseInCoordinates U) (hf : ∀ i ∈ t, IsMeromorphicInCoordinatesOn (f i) U) :
    IsMeromorphicInCoordinatesOn (fun x => ∑ i ∈ t, f i x) U := by
  refine ⟨hfin, fun n e => ?_⟩
  have h := isMeromorphicOn_sum (E := Fin n → ℂ) t (hU n e).1 (hU n e).2
    (fun i hi => (hf i hi).2 n e)
  convert h using 1
  funext s
  simp [Function.comp]

omit [NumberField F] in
/-- Regularity for a radius implies regularity for every smaller radius. -/
private theorem isRegularParameter_mono {I : Idx}
    (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus (fam.A I).toGrp) (hT : IsSplitTorus r.data.T.toGrp) {R R' : ℝ}
    (h : R' ≤ R) {lam : Param[I]} (hlam : r.IsRegularParameter hA hT R lam) :
    r.IsRegularParameter hA hT R' lam :=
  fun α hα => lt_of_le_of_lt h (hlam α hα)

/-- An affine exponent expansion on a set restricts to every subset on which a second function
agrees with the first. -/
private theorem hasNonunitaryAffineExponentExpansion_congr {I J : Idx} {V V' : Set (Param[I])}
    {f f' : Param[I] → Fun} (h : HasNonunitaryAffineExponentExpansion (fam := fam) J V f)
    (hV : V' ⊆ V) (heq : ∀ lam ∈ V', f' lam = f lam) :
    HasNonunitaryAffineExponentExpansion (fam := fam) J V' f' := by
  obtain ⟨n, L, c, k, hL, hc, hdec⟩ := h
  refine ⟨n, L, c, k, hL, hc, fun lam hlam => ?_⟩
  rw [heq lam hlam]
  exact hdec lam (hV hlam)

variable {N d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) (rho : MatrixRepresentation G (Fin N))

/-- A finite decomposition into automorphic functions with unnormalized exponents gives an
automorphic exponent decomposition, with the labels shifted by `-ρ_J`. -/
private theorem exists_automorphicExponentDecomposition_of_unnormalized {J : Idx} {ψ : Fun}
    (s : Finset (Param[J])) (c : Param[J] → Fun) (hsum : ψ = ∑ lam ∈ s, c lam)
    (h : ∀ lam ∈ s, fam.IsAutomorphicOn hsmooth Kinf rho J (c lam) ∧
      fam.HasUnnormalizedExponent J lam (c lam)) :
    ∃ (t : Finset (Param[J])) (e : Param[J] → Fun),
      fam.IsAutomorphicExponentDecomposition hsmooth Kinf rho J ψ t e := by
  classical
  refine ⟨s.image (fun lam => lam - halfModulusParameter F (fam.P J)),
    fun z => c (z + halfModulusParameter F (fam.P J)), ⟨?_, ?_, ?_⟩⟩
  · rw [hsum, Finset.sum_image (fun x _ y _ hxy => sub_left_injective hxy)]
    simp only [sub_add_cancel]
  · intro z hz
    obtain ⟨lam, hlam, rfl⟩ := Finset.mem_image.mp hz
    simpa only [sub_add_cancel] using (h lam hlam).1
  · intro z hz
    obtain ⟨lam, hlam, rfl⟩ := Finset.mem_image.mp hz
    rw [fam.hasExponent_iff]
    simpa only [sub_add_cancel] using (h lam hlam).2

/-- The difference of two automorphic exponent decompositions is one, on the union of the
labels. -/
private theorem exists_automorphicExponentDecomposition_sub {J : Idx} {ψ₁ ψ₂ : Fun}
    {s t : Finset (Param[J])} {c e : Param[J] → Fun}
    (h₁ : fam.IsAutomorphicExponentDecomposition hsmooth Kinf rho J ψ₁ s c)
    (h₂ : fam.IsAutomorphicExponentDecomposition hsmooth Kinf rho J ψ₂ t e) :
    ∃ (u : Finset (Param[J])) (f : Param[J] → Fun),
      fam.IsAutomorphicExponentDecomposition hsmooth Kinf rho J (ψ₁ - ψ₂) u f := by
  classical
  let f (z : Param[J]) : Fun := (if z ∈ s then c z else 0) - (if z ∈ t then e z else 0)
  refine ⟨s ∪ t, f, ⟨?_, ?_, ?_⟩⟩
  · simp only [f]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr Finset.subset_union_left,
      Finset.inter_eq_right.mpr Finset.subset_union_right, h₁.sum_eq, h₂.sum_eq]
  · intro z _
    have hc : fam.IsAutomorphicOn hsmooth Kinf rho J (if z ∈ s then c z else 0) := by
      by_cases hz : z ∈ s
      · simpa only [hz, ↓reduceIte] using h₁.automorphic z hz
      · simpa only [hz, ↓reduceIte] using fam.isAutomorphicOn_zero hsmooth Kinf rho J
    have he : fam.IsAutomorphicOn hsmooth Kinf rho J (if z ∈ t then e z else 0) := by
      by_cases hz : z ∈ t
      · simpa only [hz, ↓reduceIte] using h₂.automorphic z hz
      · simpa only [hz, ↓reduceIte] using fam.isAutomorphicOn_zero hsmooth Kinf rho J
    rw [← fam.mem_automorphicSubmodule] at hc he ⊢
    exact Submodule.sub_mem _ hc he
  · intro z _
    rw [fam.hasExponent_iff]
    apply fam.hasUnnormalizedExponent_sub J
    · by_cases hz : z ∈ s
      · simp only [hz, ↓reduceIte]
        rw [← fam.hasExponent_iff]
        exact h₁.exponent z hz
      · simp only [hz, ↓reduceIte]
        exact fam.hasUnnormalizedExponent_zero J _
    · by_cases hz : z ∈ t
      · simp only [hz, ↓reduceIte]
        rw [← fam.hasExponent_iff]
        exact h₂.exponent z hz
      · simp only [hz, ↓reduceIte]
        exact fam.hasUnnormalizedExponent_zero J _

end StandardParabolicFamily

open StandardParabolicFamily StandardParabolicFamily.StandardBruhatConstantTermData in
set_option maxHeartbeats 2000000 in
theorem eisensteinWeakBruhatReduction : EisensteinWeakBruhatReductionStatement := by
  intro hcont hexp hct hdec F _ _ G _ _ _ fam I J b K hKI hKmin hKmax hKM N d rho hsmooth hrho
    φ hφ _ r _ _ _ hA hT E DE hDE hEmero hEreg
  classical
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  have hφaut : fam.IsAutomorphicOn hsmooth Kinf rho I φ := hφ.1
  have hc : Continuous φ := hφ.1.2.1.1
  have hinv : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I)) φ := hφ.1.1
  have hequiv : IsSplitComponentEquivariant (fam.p I) (fam.l I) φ := hφ.2.1
  obtain ⟨term, D₁, hD₁, hterm, ⟨R₁, hR₁⟩, hauto⟩ :=
    hcont F G fam I J b K hKI hKmin hKmax hKM rho hsmooth hrho φ hφ r hA hT
  obtain ⟨R₂, hexp₂⟩ := hexp F G fam I J b K hKI hKmin hKmax hKM rho hsmooth hrho φ hφ r hA hT
  obtain ⟨D₂, hD₂, hct₂, hctaut⟩ :=
    hct F G fam I J K hKI hKmax hKM rho hsmooth hrho φ hφ r hA hT E DE hDE hEmero hEreg
  obtain ⟨R₃, hR₃⟩ := hEreg
  obtain ⟨R₄, hR₄⟩ := standardBruhatConstantTerm b hKI hKmin r hA hT rho hsmooth hKmax hrho φ hφaut
  obtain ⟨D₁', hD₁', hD₁od, hterm₁⟩ : ∃ D₁' : Set (ComplexCharacterParameter F (fam.P I)),
      Set.range (imaginaryParameter F (fam.P I)) ⊆ D₁' ∧ IsOpenDenseInCoordinates D₁' ∧
      ∀ w g, IsMeromorphicInCoordinatesOn (fun lam => term w lam g) D₁' := by
    by_cases hne : Nonempty b.FullSourceIndex
    · exact ⟨D₁, hD₁, (hterm hne.some 1).isOpenDenseInCoordinates, hterm⟩
    · exact ⟨Set.univ, Set.subset_univ _, isOpenDenseInCoordinates_univ,
        fun w => (hne ⟨w⟩).elim⟩
  let R := max (max R₁ R₂) (max R₃ R₄)
  let D := D₁' ∩ D₂
  have hfin : FiniteDimensional ℂ (ComplexCharacterParameter F (fam.P I)) := (hct₂ 1).1
  have hD : Set.range (imaginaryParameter F (fam.P I)) ⊆ D := Set.subset_inter hD₁' hD₂
  have hDod : IsOpenDenseInCoordinates D := hD₁od.inter (hct₂ 1).isOpenDenseInCoordinates
  have hterm' : ∀ w g, IsMeromorphicInCoordinatesOn (fun lam => term w lam g) D := fun w g =>
    (hterm₁ w g).congr_mono hDod Set.inter_subset_left (fun _ _ => rfl)
  have hreg : ∀ lam, r.IsRegularParameter hA hT R lam →
      ∀ w : b.FullSourceIndex, term w lam = b.summand hKmin w.val φ lam := fun lam hlam =>
    hR₁ lam (isRegularParameter_mono r hA hT (le_trans (le_max_left _ _) (le_max_left _ _)) hlam)
  let rem := fun lam => fam.constantTerm J (E lam) - ∑ w, term w lam
  have hrem : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => rem lam g) D := by
    intro g
    have h₁ : IsMeromorphicInCoordinatesOn (fun lam => fam.constantTerm J (E lam) g) D :=
      (hct₂ g).congr_mono hDod Set.inter_subset_right (fun _ _ => rfl)
    have h₂ : IsMeromorphicInCoordinatesOn (fun lam => ∑ w, term w lam g) D :=
      isMeromorphicInCoordinatesOn_sum Finset.univ hfin hDod (fun w _ => hterm' w g)
    convert isMeromorphicInCoordinatesOn_sub h₁ h₂ using 1
    funext lam
    simp only [rem, Pi.sub_apply, Finset.sum_apply]
  have hsplit (lam : ComplexCharacterParameter F (fam.P I)) :
      ∑ w : b.Index, b.summand hKmin w φ lam =
        ∑ w : b.FullSourceIndex, b.summand hKmin w.val φ lam +
          ∑ w ∈ Finset.univ.filter (fun w : b.Index => b.sourceIndex w ≠ I),
            b.summand hKmin w φ lam := by
    rw [← Finset.sum_subtype (p := fun w : b.Index => b.sourceIndex w = I)
      (Finset.univ.filter (fun w : b.Index => b.sourceIndex w = I)) (by simp)
      (fun w => b.summand hKmin w φ lam)]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp_all
  have hexp' : HasNonunitaryAffineExponentExpansion (fam := fam) J
      {lam | r.IsRegularParameter hA hT R lam} rem := by
    refine hasNonunitaryAffineExponentExpansion_congr hexp₂ (fun lam hlam =>
      isRegularParameter_mono r hA hT (le_trans (le_max_right _ _) (le_max_left _ _)) hlam) ?_
    intro lam hlam
    have h₃ := hR₃ lam
      (isRegularParameter_mono r hA hT (le_trans (le_max_left _ _) (le_max_right _ _)) hlam)
    have h₄ := (hR₄ lam
      (isRegularParameter_mono r hA hT (le_trans (le_max_right _ _) (le_max_right _ _)) hlam)).2.2
    show fam.constantTerm J (E lam) - ∑ w, term w lam = _
    rw [h₃, h₄, Finset.sum_congr rfl (fun w _ => hreg lam hlam w), hsplit, add_sub_cancel_left]
  have hKbot : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) K := by
    have h : fam.indexOfSimpleRoots ∅ = ⟨∅, Set.empty_subset _⟩ :=
      Subtype.ext (by simp [StandardParabolicFamily.indexOfSimpleRoots])
    rw [← h]
    exact hKmin
  have hdecomp : ∀ x, ∃ (u : Finset (ComplexCharacterParameter F (fam.P J)))
      (e : ComplexCharacterParameter F (fam.P J) → AdelicGroupPoints F G → ℂ),
      fam.IsAutomorphicExponentDecomposition hsmooth Kinf rho J
        (rem (imaginaryParameter F (fam.P I) x)) u e := by
    intro x
    obtain ⟨s, c, hsum, hs⟩ := hdec F G fam K hKmax hKbot hKM rho hsmooth hrho J _ (hctaut x)
    obtain ⟨t₁, e₁, h₁⟩ := exists_automorphicExponentDecomposition_of_unnormalized hsmooth Kinf
      rho s c hsum (fun lam hlam => ⟨(hs lam hlam).1, (hs lam hlam).2.1⟩)
    obtain ⟨t₂, e₂, -, h₂, -⟩ := b.exists_unitaryExponentDecomposition_fullSource_of_continuation
      hKmin hc hinv hequiv r hA hT term D hterm' R hreg hsmooth rho x (hD ⟨x, rfl⟩)
      (fun w => hauto x w)
    exact exists_automorphicExponentDecomposition_sub hsmooth Kinf rho h₁ h₂
  refine ⟨term, D, hD, hterm', ⟨R, hreg⟩, fun x => ?_⟩
  intro lam Kinf'
  refine ⟨fun w => ⟨hauto x w, fun a => ?_⟩, ?_⟩
  · exact b.fullSourceBruhatCovariance_of_continuation w hKmin hc hinv hequiv r hA hT (term w) D
      (hterm' w) R (fun t ht => hreg t ht w) lam (hD ⟨x, rfl⟩) a
  · exact weakBruhatUnitaryAssembly b hKmin r hA hT φ hc hinv hequiv E term D R hD hterm' hreg
      hrem hexp' hsmooth rho (fun x w => hauto x w) hdecomp x

end Langlands.Global
