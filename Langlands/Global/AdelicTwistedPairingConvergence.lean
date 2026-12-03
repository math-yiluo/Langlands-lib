import Langlands.Global.AdelicRegularizedTruncatedInnerProductConvergenceStatement
import Langlands.Global.AdelicTwistedPairingIntegrand
import Langlands.Global.AdelicTwistedPairingSplitIntegral
import Langlands.Global.AdelicParabolicChartTorus
import Langlands.Global.AdelicParabolicQuotientSiegelBound
import Langlands.Global.AdelicRelativeTruncationTorusTranslateDecay
import Langlands.Global.AdelicRelativeTruncationSplitOrbit
import Langlands.Global.AdelicShiftedMaximalDecay

/-! # Common convergence of the twisted integrals of truncated automorphic forms

This module proves `TwistedTruncatedInnerProductCommonConvergenceStatement` from the rapid decay
of relative truncations (`RelativeTruncationRapidDecayStatement`): for automorphic forms
`φ`, `ψ ∈ 𝒜_P` and `T` beyond the rapid-decay threshold, every integral
`∫_{Q(F) \ G(𝔸)¹} Λ^{T,Q}φ(x) conj(Λ^{T,Q}ψ(x)) e^{⟨ω, H_Q(x)⟩} τ_Q^P(H(x) − T) τ̂_P(H(x) − T) dx`
defining Lapid's `I_P(φ, ψ, τ̂_P, T, ω)` converges absolutely as soon as
`Re ⟨ω, α^∨⟩ < −C` for every simple root `α`, with `C` depending on `φ`, `ψ`.

Lapid 2011, §5.2 (p.320), states the convergence, with a reference to Jacquet–Lapid–Rogawski
1999, and gives no proof. The proof here is the estimate in the coordinates `x = n b m k` of a
Siegel set of `Q(F) \ G(𝔸)¹` (`n ∈ U_Q(𝔸)`, `b ∈ A_Q^G`, `m` in a Siegel set of `M_Q`, `k ∈ K`):

* `Λ^{T,Q}φ = Λ^{T,Q}φ_Q` with `φ_Q ∈ 𝒜_Q`, and `Λ^{T,Q}φ_Q` is left invariant under `U_Q(𝔸)`;
  the rapid decay of `Λ^{T,Q}φ_Q` on the Siegel sets of `G` bounds it at `b m k` by
  `B e^{r(|y| + σ(m))} e^{−n ∑_{β ∈ Δ_0^Q} β(H_0(m))}`, where `y` are the coroot coordinates of
  `b` (`exists_norm_relativeTruncation_chart_le`);
* on the support of `τ_Q^P τ̂_P(H(x) − T)` the coordinates `y_α` are bounded below
  (`exists_chart_cutoff`);
* `Re ⟨ω, H_Q(x)⟩ = ∑_α y_α Re ⟨ω, (α^∨)_Q⟩ + O(1)` (`exists_chart_exponent`), and
  `Re ⟨ω, (α^∨)_Q⟩ ≤ Re ⟨ω, α^∨⟩ < −C` (`re_projectedSimpleCoroot_lt`);
* the decay along `M_Q` absorbs the growth `e^{rσ(m)}` and the Siegel majorant of `M_Q`, and
  the remaining exponential integral over `y` is finite
  (`StandardParabolicFamily.lintegral_relativePositive_lt_top`).

Finitely many pairs of forms then have the common set of parameters
`{ω : Re ⟨ω, α^∨⟩ < −C for all α ∈ Δ_0}` for the largest of their constants. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal Pointwise

set_option autoImplicit false

/-! ### Independence of the reflection data -/

namespace Langlands.GroupScheme.ArthurRelative

open RealTorusSpace

variable {k : Type} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T}

include hG hi in
/-- The real coroots do not depend on the reflection data. -/
theorem realCoroot_eq_of_reflectionData (D D' : RelativeRootReflectionData i) :
    D.realCoroot = D'.realCoroot := by
  obtain ⟨B, hB⟩ := exists_isWeylInvariantInnerProduct hG hi
  funext α
  exact (D'.realCoroot_unique hi.isSplitSubtorus.1 B hB α _).mp (D.coroot_mul_form i B hB α)

include hG hi in
/-- The sets of real coroots of a set `J` of characters do not depend on the reflection data. -/
theorem realCorootsOf_eq_of_reflectionData (D D' : RelativeRootReflectionData i)
    (J : Set (characterLattice T)) : D.realCorootsOf J = D'.realCorootsOf J := by
  unfold RelativeRootReflectionData.realCorootsOf
  rw [realCoroot_eq_of_reflectionData hG hi D D']

include hG hi in
/-- The projection `H ↦ H_P` does not depend on the reflection data. -/
theorem levelProjection_eq_of_reflectionData (hν : IsGenericCocharacter i ν)
    (D D' : RelativeRootReflectionData i) {J : Set (characterLattice T)}
    (hJ : J ⊆ simpleRelativeRoots i ν) :
    levelProjection hG hi ν D J = levelProjection hG hi ν D' J := by
  refine LinearMap.ext fun H => ?_
  have h1 := levelProjection_mem_rootAnnihilator hG hi D hν hJ H
  have h2 : H - levelProjection hG hi ν D J H ∈ corootSubspace D' J := by
    change H - levelProjection hG hi ν D J H ∈ Submodule.span ℝ (D'.realCorootsOf J)
    rw [← realCorootsOf_eq_of_reflectionData hG hi D D' J]
    exact sub_levelProjection_mem_span hG hi D J H
  have hH : H = levelProjection hG hi ν D J H + (H - levelProjection hG hi ν D J H) := by abel
  rw [← levelProjection_eq_projectionOnto hG hi hν D' hJ H]
  calc levelProjection hG hi ν D J H
      = (Submodule.projectionOnto (aSpace T J) (corootSubspace D' J)
          (isCompl_corootSubspace_aSpace hG hi hν D' hJ).symm
          (levelProjection hG hi ν D J H + (H - levelProjection hG hi ν D J H)) : V T) := by
        rw [map_add, Submodule.coe_add, Submodule.projectionOnto_apply_of_mem_left _ h1,
          Submodule.projectionOnto_apply_of_mem_right _ h2, ZeroMemClass.coe_zero, add_zero]
    _ = _ := by rw [← hH]

include hG hi in
/-- The weights `ϖ_β` do not depend on the reflection data. -/
theorem weight_eq_of_reflectionData (hν : IsGenericCocharacter i ν)
    (D D' : RelativeRootReflectionData i) {J : Set (characterLattice T)}
    (hJ : J ⊆ simpleRelativeRoots i ν) {β : characterLattice T} (hβ : β ∈ J) :
    weight hG hi ν D J β = weight hG hi ν D' J β := by
  refine LinearMap.ext fun H => ?_
  have h1 := levelProjection_mem_rootAnnihilator hG hi D hν hJ H
  have h2 := sub_levelProjection_mem_span hG hi (ν := ν) D J H
  have hH : H = levelProjection hG hi ν D J H + (H - levelProjection hG hi ν D J H) := by abel
  rw [hH, map_add, map_add, weight_eq_zero_of_mem_rootAnnihilator hG hi ν D J β h1,
    weight_eq_zero_of_mem_rootAnnihilator hG hi ν D' J β h1, zero_add, zero_add]
  generalize H - levelProjection hG hi ν D J H = y at h2 ⊢
  induction h2 using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g0, hg0, rfl⟩ := hy
    rw [weight_coroot hG hi D hν hJ hβ g0 hg0, realCoroot_eq_of_reflectionData hG hi D D',
      weight_coroot hG hi D' hν hJ hβ g0 hg0]
  | zero => simp only [map_zero]
  | add y z _ _ hy hz => simp only [map_add, hy, hz]
  | smul c y _ hy => simp only [map_smul, hy]

variable (ν) in
/-- `|τ_{P_1}^{P_2}(H)| ≤ 1`. -/
theorem norm_tau_le (D : RelativeRootReflectionData i) (J₁ J₂ : Set (characterLattice T))
    (H : V T) : ‖((tau hG hi ν D J₁ J₂ H : ℤ) : ℂ)‖ ≤ 1 := by
  unfold tau ArthurCombinatorics.tau
  split_ifs <;> simp

variable (ν) in
/-- `|τ̂_{P_1}^{P_2}(H)| ≤ 1`. -/
theorem norm_tauHat_le (D : RelativeRootReflectionData i) (J₁ J₂ : Set (characterLattice T))
    (H : V T) : ‖((tauHat hG hi ν D J₁ J₂ H : ℤ) : ℂ)‖ ≤ 1 := by
  unfold tauHat ArthurCombinatorics.tauHat
  split_ifs <;> simp

end Langlands.GroupScheme.ArthurRelative

/-! ### Two facts on standard parabolic families -/

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints PositiveRealTorus ArthurRelative
  ArthurTruncation AdelicSiegelFactors

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

omit [NumberField F] in
/-- The relative weight coordinates of the family are the weights `ϖ_α` of `G`. -/
theorem weightCoordinate_eq_weight (v : V fam.T) (α : fam.relativeSimpleRoots J) :
    fam.weightCoordinate J v α =
      weight fam.connectedReductive fam.maximalSplit fam.ν fam.coroots
        (simpleRelativeRoots fam.i fam.ν) α v := by
  have he : (simpleFinset fam.ν fam.connectedReductive fam.maximalSplit :
      Set (characterLattice fam.T)) = simpleRelativeRoots fam.i fam.ν :=
    Set.ext fun _ => mem_simpleFinset _ _
  unfold weightCoordinate
  rw [he]

variable [IsAffineHom (fam.M J).X.hom]
  {T₁ : CommGroupScheme (Spec (CommRingCat.of F))} (k : T₁ ⟶ fam.T)

/-- On a positive point `x` of the Siegel torus of `M_J`, `|log |β(x)|| ≤ σ(x)` for every
`β ∈ Δ_0^J`. -/
theorem abs_characterLog_le_siegelRootLogSize (x : intrinsicSubgroup F T₁)
    {β : characterLattice fam.T} (hβ : β ∈ J.val) :
    |characterLog F T₁.toGrp x.val (k ≫ β)| ≤ siegelRootLogSize (fam.torus J) fam.ν k x := by
  have hRoots := fam.simpleRelativeRoots_torus_eq J
  have hfin : (simpleRelativeRoots (fam.torus J) fam.ν).Finite := by
    rw [hRoots]
    exact (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).subset
      J.property
  have : Finite (simpleRelativeRoots (fam.torus J) fam.ν) := hfin.to_subtype
  have hβ' : β ∈ simpleRelativeRoots (fam.torus J) fam.ν := (Set.ext_iff.mp hRoots β).mpr hβ
  have h1 := single_le_finsum
    (f := fun α : simpleRelativeRoots (fam.torus J) fam.ν =>
      |characterLog F T₁.toGrp x.val (k ≫ α.val)|) ⟨β, hβ'⟩ (Set.toFinite _)
    (fun _ => abs_nonneg _)
  change _ ≤ 1 + ∑ᶠ α : simpleRelativeRoots (fam.torus J) fam.ν,
    |characterLog F T₁.toGrp x.val (k ≫ α.val)|
  linarith

end Langlands.Global.StandardParabolicFamily

/-! ### The estimates on Siegel charts -/

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions ArthurParabolicSpaces PositiveRealTorus
  AdelicSiegelFactors Langlands.LinearAlgebra.RationalSpan

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "Pᵣ[" J "]" => parabolicRationalSubgroup F (Standard.parabolicHom i ν J)
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S

omit [Mono i.hom.hom.left] in
include hν hK in
/-- `K` is an Iwasawa compact subgroup for the minimal parabolic of the canonical family. -/
theorem isIwasawaCompact_familyBot : IsIwasawaCompact ((𝓕).p (𝓕).bot) K :=
  hK

omit [NumberField F] in
include hν in
/-- Membership in the index `Q[SQ]` of the canonical family, for `SQ ⊆ Δ_0`. -/
theorem mem_finsetIndex_iff {SQ : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi)
    (β : Roots) : β ∈ SQ ↔ β ∈ (Q[SQ]).val := by
  constructor
  · intro h
    show β ∈ (SQ : Set Roots) ∩ Δ
    exact ⟨h, (mem_simpleFinset hG hi).mp (hSQ h)⟩
  · intro h
    exact (show β ∈ (SQ : Set Roots) ∩ Δ from h).1

omit [NumberField F] in
include hν in
/-- The index `Q[SQ]` of the canonical family has underlying set `SQ`, for `SQ ⊆ Δ_0`. -/
theorem finsetIndex_val_eq {SQ : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi) :
    (Q[SQ]).val = (SQ : Set Roots) :=
  Set.inter_eq_left.mpr fun _ h => (mem_simpleFinset hG hi).mp (hSQ h)

omit [NumberField F] in
include hν in
/-- The projection `H ↦ H_Q` of the truncation operators is the one of the canonical family. -/
theorem levelProjection_eq_family {SQ : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi) :
    ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) =
      ArthurRelative.levelProjection hG hi ν (𝓕).coroots (Q[SQ]).val := by
  rw [finsetIndex_val_eq hG hi hν hSQ]
  exact ArthurRelative.levelProjection_eq_of_reflectionData hG hi hν D _
    fun β h => (mem_simpleFinset hG hi).mp (hSQ h)

omit [IsAffine G.X.left] in
/-- `|Λ^{T,Q}φ(g) conj(Λ^{T,Q}ψ(g)) e^{⟨ω, H_Q(g)⟩} τ_Q^P τ̂_P| ≤
|Λ^{T,Q}φ(g)| |Λ^{T,Q}ψ(g)| e^{Re ⟨ω, H_Q(g)⟩}`, since `|τ_Q^P|, |τ̂_P| ≤ 1`. -/
theorem norm_twistedPairingIntegrand_le (SQ SP : Finset Roots) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ)
    (φ ψ : Points → ℂ) (g : Points) :
    ‖twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ g‖ ≤
      ‖relativeTruncation hG hi D hK hρ SQ Tp φ g‖ *
        ‖relativeTruncation hG hi D hK hρ SQ Tp ψ g‖ *
        Real.exp (ω (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
          (height hi hK hρ g))).re := by
  unfold twistedPairingIntegrand
  rw [norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_exp]
  have h0 : 0 ≤ ‖relativeTruncation hG hi D hK hρ SQ Tp φ g‖ *
      ‖relativeTruncation hG hi D hK hρ SQ Tp ψ g‖ *
      Real.exp (ω (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
        (height hi hK hρ g))).re := by positivity
  exact (mul_le_of_le_one_right (mul_nonneg h0 (norm_nonneg _))
    (ArthurRelative.norm_tauHat_le hG hi ν D _ _ _)).trans
    (mul_le_of_le_one_right h0 (ArthurRelative.norm_tau_le hG hi ν D _ _ _))

/-- The arithmetic of the bound on a Siegel chart: from
`A ≤ B_φ e^{r_φ (Y + σ)} e^{−n Λ}`, `B ≤ B_ψ e^{r_ψ (Y + σ)}`, `X ≤ S + E` and
`e^{(r_φ + r_ψ) σ − n Λ} ≤ C' δ s`, it follows that
`A B e^X ≤ B_φ B_ψ C' e^E e^{S + (r_φ + r_ψ) Y} δ s`. -/
theorem chart_product_le {A B X Bφ Bψ rφ rψ Y σ Λ S E C' δ s : ℝ} {n : ℕ}
    (hA : A ≤ Bφ * Real.exp (rφ * (Y + σ)) * Real.exp (-(n : ℝ) * Λ))
    (hB : B ≤ Bψ * Real.exp (rψ * (Y + σ)) * Real.exp (-((0 : ℕ) : ℝ) * Λ))
    (hX : X ≤ S + E) (hL : Real.exp ((rφ + rψ) * σ - n * Λ) ≤ C' * δ * s)
    (hB0 : 0 ≤ B) (hBφ : 0 ≤ Bφ) (hBψ : 0 ≤ Bψ) :
    A * B * Real.exp X ≤
      Bφ * Bψ * C' * Real.exp E * Real.exp (S + (rφ + rψ) * Y) * δ * s := by
  have hR1 : 0 ≤ Bφ * Real.exp (rφ * (Y + σ)) * Real.exp (-(n : ℝ) * Λ) :=
    mul_nonneg (mul_nonneg hBφ (Real.exp_pos _).le) (Real.exp_pos _).le
  have hR2 : 0 ≤ Bψ * Real.exp (rψ * (Y + σ)) * Real.exp (-((0 : ℕ) : ℝ) * Λ) :=
    mul_nonneg (mul_nonneg hBψ (Real.exp_pos _).le) (Real.exp_pos _).le
  have hexp : Real.exp (rφ * (Y + σ)) * Real.exp (-(n : ℝ) * Λ) *
      (Real.exp (rψ * (Y + σ)) * Real.exp (-((0 : ℕ) : ℝ) * Λ)) * Real.exp (S + E) =
      Real.exp E * Real.exp (S + (rφ + rψ) * Y) * Real.exp ((rφ + rψ) * σ - n * Λ) := by
    simp only [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hP : 0 ≤ Bφ * Bψ * Real.exp E * Real.exp (S + (rφ + rψ) * Y) :=
    mul_nonneg (mul_nonneg (mul_nonneg hBφ hBψ) (Real.exp_pos _).le) (Real.exp_pos _).le
  calc A * B * Real.exp X
      ≤ (Bφ * Real.exp (rφ * (Y + σ)) * Real.exp (-(n : ℝ) * Λ)) *
          (Bψ * Real.exp (rψ * (Y + σ)) * Real.exp (-((0 : ℕ) : ℝ) * Λ)) * Real.exp (S + E) :=
        mul_le_mul (mul_le_mul hA hB hB0 hR1) (Real.exp_le_exp.mpr hX) (Real.exp_pos _).le
          (mul_nonneg hR1 hR2)
    _ = Bφ * Bψ * (Real.exp (rφ * (Y + σ)) * Real.exp (-(n : ℝ) * Λ) *
          (Real.exp (rψ * (Y + σ)) * Real.exp (-((0 : ℕ) : ℝ) * Λ)) * Real.exp (S + E)) := by
        ring
    _ = Bφ * Bψ * Real.exp E * Real.exp (S + (rφ + rψ) * Y) *
          Real.exp ((rφ + rψ) * σ - n * Λ) := by
        rw [hexp]
        ring
    _ ≤ Bφ * Bψ * Real.exp E * Real.exp (S + (rφ + rψ) * Y) * (C' * δ * s) :=
        mul_le_mul_of_nonneg_left hL hP
    _ = Bφ * Bψ * C' * Real.exp E * Real.exp (S + (rφ + rψ) * Y) * δ * s := by ring

section Chart

variable {SQ : Finset (characterLattice T)} (hSQ : SQ ⊆ simpleFinset ν hG hi)
  {T₁ : CommGroupScheme (Spec (CommRingCat.of F))}
  (k : T₁ ⟶ (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).T)
  [IsAffineHom ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).M
    ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).finsetIndex SQ)).X.hom]

set_option quotPrecheck false in
local notation "mG" => map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
set_option quotPrecheck false in
local notation "pp" => positivePointMap F ((𝓕).M Q[SQ]) ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ])
set_option quotPrecheck false in
local notation "Bsplit" => relativePositiveSubgroup ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ]) ((𝓕).a Q[SQ])
set_option quotPrecheck false in
local notation "Nrad" => AdelicSubgroupPoints.adelicPoints F G
  (SubgroupFunctor.range ((𝓕).iU Q[SQ] ≫ (𝓕).p Q[SQ]))
set_option quotPrecheck false in
local notation "eB" => (𝓕).relativeSplitCoordinatesEquiv Q[SQ]
set_option quotPrecheck false in
local notation "bM" => positiveMap F ((𝓕).M Q[SQ]) (𝓕).T ((𝓕).torus Q[SQ]) T₁ k
set_option quotPrecheck false in
local notation "σM" => siegelRootLogSize ((𝓕).torus Q[SQ]) (𝓕).ν k
set_option quotPrecheck false in
local notation "chamberM" => weakSimpleRootChamber F T₁ (𝓕).T k ((𝓕).M Q[SQ])
  ((𝓕).torus Q[SQ]) (𝓕).ν
set_option quotPrecheck false in
local notation "Msetup" => IsSiegelAlgebraicSetup F ((𝓕).M Q[SQ]) (𝓕).T ((𝓕).torus Q[SQ])
  (𝓕).ν T₁ k

omit [Mono i.hom.hom.left] in
omit [IsAffineHom ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).M
    ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).finsetIndex SQ)).X.hom] in
/-- **The height on a Siegel chart.** `H_0(n · b · b_M(x) y · κ) = H_Q(b) + H_0(b_M(x)) + H_0(y)`
for `n ∈ U_Q(𝔸)`, `b ∈ A_Q^G`, `x` in the positive Siegel torus of `M_Q`, `y ∈ M_Q(𝔸)` and
`κ ∈ K`. -/
theorem height_chart (u : Nrad) (b : Bsplit) (x : intrinsicSubgroup F T₁)
    (y : AdelicGroupPoints F ((𝓕).M Q[SQ])) {κ : Points} (hκ : κ ∈ K) :
    height hi hK hρ ((u : Points) * (mG (pp b.val) * mG (bM x * y)) * κ) =
      @HAdd.hAdd (V T) (V T) (V T) _ ((𝓕).relativeSplitVector Q[SQ] (eB b))
        (height hi hK hρ (mG (bM x)) + height hi hK hρ (mG y)) := by
  have hK𝓕 := isIwasawaCompact_familyBot hG hi hν hK
  have h1 : height hi hK hρ ((u : Points) * (mG (pp b.val) * mG (bM x * y)) * κ) =
      @HAdd.hAdd (V T) (V T) (V T) _ ((𝓕).relativeSplitVector Q[SQ] (eB b))
        (height hi hK hρ (mG (bM x * y))) :=
    (𝓕).minimalHeight_chart Q[SQ] hK𝓕 u b (bM x * y) hκ
  have h2 : height hi hK hρ (mG (bM x * y)) =
      height hi hK hρ (mG (bM x)) + height hi hK hρ (mG y) :=
    (𝓕).minimalHeight_positiveMap_mul Q[SQ] hK𝓕 k x y
  rw [h1, h2]

omit [Mono i.hom.hom.left] in
omit [IsAffineHom ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).M
    ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).finsetIndex SQ)).X.hom] in
/-- `height_chart` composed with a linear map `f` on `𝔞_0`. -/
theorem map_height_chart {E : Type*} [AddCommGroup E] [Module ℝ E] (f : V T →ₗ[ℝ] E)
    (u : Nrad) (b : Bsplit) (x : intrinsicSubgroup F T₁)
    (y : AdelicGroupPoints F ((𝓕).M Q[SQ])) {κ : Points} (hκ : κ ∈ K) :
    f (height hi hK hρ ((u : Points) * (mG (pp b.val) * mG (bM x * y)) * κ)) =
      f ((𝓕).relativeSplitVector Q[SQ] (eB b)) +
        (f (height hi hK hρ (mG (bM x))) + f (height hi hK hρ (mG y))) :=
  (congrArg f (height_chart hG hi hν hK hρ k u b x y hκ)).trans ((map_add f _ _).trans
    (congrArg (fun z => f ((𝓕).relativeSplitVector Q[SQ] (eB b)) + z) (map_add f _ _)))

include hSQ in
/-- **Bound for a truncated form on a Siegel chart.** Let `φ` be a continuous function on
`U_Q(𝔸) M_Q(F) \ G(𝔸)` whose relative truncation `Λ^{T,Q}φ` has the rapid decay of
`relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay` at the points `a c`, `a` a positive
torus point and `c` in a compact set. Then there is `r ≥ 0` such that for every `n` there is
`B ≥ 0` with
`|Λ^{T,Q}φ(u b b_M(x) y κ)| ≤ B e^{r (∑_α |y_α(b)| + σ(x))} e^{−n ∑_{β ∈ Δ_0^Q} log |β(x)|}`
for `u ∈ U_Q(𝔸)`, `b ∈ A_Q^G` with coroot coordinates `y_α(b)`, `x` in the chamber of the
Siegel torus of `M_Q`, `y` in a compact set `Ω_M` and `κ ∈ K`. -/
theorem exists_norm_relativeTruncation_chart_le (hsetupM : Msetup) (t : ℝ≥0ˣ)
    {ΩM : Set (AdelicGroupPoints F ((𝓕).M Q[SQ]))} (hΩM : IsCompact ΩM) (Tp : V T)
    {φ : Points → ℂ} (hc : Continuous φ)
    (hinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) φ)
    (hLG : ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
      ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
        (∀ β ∈ SQ, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖relativeTruncation hG hi D hK hρ SQ Tp φ (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * R) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SQ, eval T β (height hi hK hρ (positiveTorusMap F i a)))) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (u : Nrad) (b : Bsplit), ∀ x ∈ chamberM t, ∀ y ∈ ΩM, ∀ κ ∈ K,
        ‖relativeTruncation hG hi D hK hρ SQ Tp φ
            ((u : Points) * (mG (pp b.val) * mG (bM x * y)) * κ)‖ ≤
          B * Real.exp (r * (∑ α, |eB b α| + σM x)) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SQ, characterLog F T₁.toGrp x.val (k ≫ β)) := by
  classical
  have hK𝓕 := isIwasawaCompact_familyBot hG hi hν hK
  have hJS := mem_finsetIndex_iff hG hi hν hSQ
  -- A finite generating set of the character lattice.
  have hT : IsSplitTorus T.toGrp := hi.isSplitSubtorus.1
  have : Module.Finite ℤ (characterLattice T) := hT.finite_characterLattice
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := characterLattice T)
  have hratS : ratSpan (S : Set Roots) = ⊤ :=
    StandardParabolicFamily.ratSpan_eq_top_of_span_eq_top hS
  -- The compact set of right factors `mG y κ`.
  have hΩ : IsCompact ((mG '' ΩM) * (K : Set Points)) :=
    (hΩM.image (map F _ G _).continuous).mul hK.isCompact
  -- Linear bounds for the characters of `S`.
  choose C1 hC1 hC1b using fun χ : Roots =>
    (𝓕).exists_abs_relativeSplitVector_le Q[SQ] (eval T χ)
  choose C2 hC2 hC2b using fun χ : Roots =>
    (𝓕).exists_abs_le_of_mem_corootSubspace Q[SQ] (eval T χ)
  have hCS : 0 ≤ ∑ χ ∈ S, (C1 χ + C2 χ) :=
    Finset.sum_nonneg fun χ _ => add_nonneg (hC1 χ) (hC2 χ)
  obtain ⟨r, hr, hB⟩ := hLG _ hΩ (Real.log ((t : ℝ≥0) : ℝ)) S hratS
  refine ⟨r * ∑ χ ∈ S, (C1 χ + C2 χ), mul_nonneg hr hCS, fun n => ?_⟩
  obtain ⟨B, hBn⟩ := hB n
  refine ⟨max B 0, le_max_right _ _, fun u b x hx y hy κ hκ => ?_⟩
  obtain ⟨a, ha, haH⟩ := (𝓕).exists_chartTorusPoint Q[SQ] hK𝓕 k b x
  have ha' : mG (pp b.val) * mG (bM x) = positiveTorusMap F i a :=
    ha.trans (positiveTorusMap_apply a).symm
  have hHa : height hi hK hρ (positiveTorusMap F i a) =
      @HAdd.hAdd (V T) (V T) (V T) _ ((𝓕).relativeSplitVector Q[SQ] (eB b))
        (height hi hK hρ (mG (bM x))) :=
    (congrArg (height hi hK hρ) (positiveTorusMap_apply a)).trans haH
  have humem : height hi hK hρ (mG (bM x)) ∈
      ArthurRelative.corootSubspace (𝓕).coroots (Q[SQ]).val :=
    (𝓕).minimalHeight_positiveMap_mem Q[SQ] hK𝓕 k hsetupM x
  have hroot : ∀ β : Roots, eval T β (height hi hK hρ (mG (bM x))) =
      characterLog F T₁.toGrp x.val (k ≫ β) :=
    fun β => (𝓕).eval_minimalHeight_positiveMap Q[SQ] hK𝓕 k x β
  have hσ : ∀ β ∈ (Q[SQ]).val, |characterLog F T₁.toGrp x.val (k ≫ β)| ≤ σM x :=
    fun β hβ => (𝓕).abs_characterLog_le_siegelRootLogSize Q[SQ] k x hβ
  have hσ1 : 1 ≤ σM x := one_le_siegelRootLogSize (i := (𝓕).torus Q[SQ]) (ν := (𝓕).ν) (j := k) x
  have hv0 : ∀ β ∈ SQ, eval T β ((𝓕).relativeSplitVector Q[SQ] (eB b)) = 0 :=
    fun β hβ => (𝓕).eval_relativeSplitVector Q[SQ] ((hJS β).mp hβ) _
  have hβa : ∀ β ∈ SQ, eval T β (height hi hK hρ (positiveTorusMap F i a)) =
      characterLog F T₁.toGrp x.val (k ≫ β) := by
    intro β hβ
    rw [(congrArg (eval T β) hHa).trans (map_add (eval T β) _ _), hv0 β hβ, zero_add, hroot β]
  have hY : 0 ≤ ∑ α, |eB b α| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hR : 0 ≤ (∑ χ ∈ S, (C1 χ + C2 χ)) * (∑ α, |eB b α| + σM x) :=
    mul_nonneg hCS (by linarith)
  have hχ : ∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤
      (∑ χ ∈ S, (C1 χ + C2 χ)) * (∑ α, |eB b α| + σM x) := by
    intro χ hχS
    have h1 : |eval T χ ((𝓕).relativeSplitVector Q[SQ] (eB b))| ≤ C1 χ * ∑ α, |eB b α| :=
      hC1b χ (eB b)
    have h2 : |eval T χ (height hi hK hρ (mG (bM x)))| ≤ C2 χ * σM x :=
      hC2b χ _ humem (σM x) (by linarith) fun β hβ =>
        (congrArg abs (hroot β)).le.trans (hσ β hβ)
    have h3 : C1 χ + C2 χ ≤ ∑ χ ∈ S, (C1 χ + C2 χ) :=
      Finset.single_le_sum (f := fun χ => C1 χ + C2 χ)
        (fun χ _ => add_nonneg (hC1 χ) (hC2 χ)) hχS
    rw [(congrArg (eval T χ) hHa).trans (map_add (eval T χ) _ _)]
    calc |eval T χ ((𝓕).relativeSplitVector Q[SQ] (eB b)) +
          eval T χ (height hi hK hρ (mG (bM x)))|
        ≤ |eval T χ ((𝓕).relativeSplitVector Q[SQ] (eB b))| +
          |eval T χ (height hi hK hρ (mG (bM x)))| := abs_add_le _ _
      _ ≤ C1 χ * ∑ α, |eB b α| + C2 χ * σM x := add_le_add h1 h2
      _ ≤ (C1 χ + C2 χ) * (∑ α, |eB b α| + σM x) := by
          nlinarith [hC1 χ, hC2 χ]
      _ ≤ (∑ χ ∈ S, (C1 χ + C2 χ)) * (∑ α, |eB b α| + σM x) :=
          mul_le_mul_of_nonneg_right h3 (by linarith)
  have hτ : ∀ β ∈ SQ, Real.log ((t : ℝ≥0) : ℝ) ≤
      eval T β (height hi hK hρ (positiveTorusMap F i a)) := by
    intro β hβ
    rw [hβa β hβ]
    exact (mem_weakSimpleRootChamber_iff_log F T₁ (𝓕).T k ((𝓕).M Q[SQ]) ((𝓕).torus Q[SQ])
      (𝓕).ν t x).mp hx β
      ((Set.ext_iff.mp ((𝓕).simpleRelativeRoots_torus_eq Q[SQ]) β).mpr ((hJS β).mp hβ))
  have hc' : mG y * κ ∈ (mG '' ΩM) * (K : Set Points) := Set.mul_mem_mul ⟨y, hy, rfl⟩ hκ
  have hpt : (u : Points) * (mG (pp b.val) * mG (bM x * y)) * κ =
      (u : Points) * (positiveTorusMap F i a * (mG y * κ)) := by
    rw [← ha', map_mul]
    simp only [mul_assoc]
  rw [hpt, relativeTruncation_familyRadical_mul hG hi hν D hK hρ (Finset.Subset.refl SQ) hSQ Tp
    hc hinv u]
  have hsum : ∑ β ∈ SQ, eval T β (height hi hK hρ (positiveTorusMap F i a)) =
      ∑ β ∈ SQ, characterLog F T₁.toGrp x.val (k ≫ β) := Finset.sum_congr rfl hβa
  calc ‖relativeTruncation hG hi D hK hρ SQ Tp φ (positiveTorusMap F i a * (mG y * κ))‖
      ≤ B * Real.exp (r * ((∑ χ ∈ S, (C1 χ + C2 χ)) * (∑ α, |eB b α| + σM x))) *
          Real.exp (-(n : ℝ) * ∑ β ∈ SQ, eval T β (height hi hK hρ (positiveTorusMap F i a))) :=
        hBn a _ hR hχ hτ _ hc'
    _ = B * Real.exp (r * (∑ χ ∈ S, (C1 χ + C2 χ)) * (∑ α, |eB b α| + σM x)) *
          Real.exp (-(n : ℝ) * ∑ β ∈ SQ, characterLog F T₁.toGrp x.val (k ≫ β)) := by
        rw [hsum, mul_assoc r]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.exp_pos _).le) (Real.exp_pos _).le

include hSQ in
/-- **The cutoff on a Siegel chart.** There are constants `c_α` (`α ∈ Δ_0 \ Δ_0^Q`) such that
at every chart point `x = u b b_M(x') y κ` with `y` in a compact set `Ω_M`, if
`τ_Q^P(H_0(x) − T) ≠ 0` and `τ̂_P(H_0(x) − T) ≠ 0`, then the coroot coordinates of `b` satisfy
`y_α(b) > c_α`: the weights `ϖ_α` are positive on `H_0(x) − T`
(`weight_pos_of_tau_tauHat`), `ϖ_α(H_Q(b)) = y_α(b)`, `ϖ_α` vanishes on `H_0(b_M(x')) ∈ 𝔞_0^Q`,
and `ϖ_α(H_0(y))` is bounded on `Ω_M`. -/
theorem exists_chart_cutoff (hsetupM : Msetup) {ΩM : Set (AdelicGroupPoints F ((𝓕).M Q[SQ]))}
    (hΩM : IsCompact ΩM) {SP : Finset Roots} (hQP : SQ ⊆ SP) (hSP : SP ⊆ simpleFinset ν hG hi)
    (Tp : V T) :
    ∃ c : (𝓕).relativeSimpleRoots Q[SQ] → ℝ, ∀ (u : Nrad) (b : Bsplit)
      (x : intrinsicSubgroup F T₁), ∀ y ∈ ΩM, ∀ κ ∈ K,
      ArthurRelative.tau hG hi ν D (SQ : Set Roots) (SP : Set Roots)
          (height hi hK hρ ((u : Points) * (mG (pp b.val) * mG (bM x * y)) * κ) - Tp) ≠ 0 →
      ArthurRelative.tauHat hG hi ν D (SP : Set Roots) Δ
          (height hi hK hρ ((u : Points) * (mG (pp b.val) * mG (bM x * y)) * κ) - Tp) ≠ 0 →
      ∀ α, c α < eB b α := by
  classical
  have hK𝓕 := isIwasawaCompact_familyBot hG hi hν hK
  have hJS := mem_finsetIndex_iff hG hi hν hSQ
  have hSPΔ : (SP : Set Roots) ⊆ Δ := fun β h => (mem_simpleFinset hG hi).mp (hSP h)
  have hbd : ∀ α : (𝓕).relativeSimpleRoots Q[SQ], ∃ W : ℝ, ∀ y ∈ ΩM,
      |ArthurRelative.weight hG hi ν D Δ α.val (height hi hK hρ (mG y))| ≤ W := by
    intro α
    have hcont : Continuous fun y : AdelicGroupPoints F ((𝓕).M Q[SQ]) =>
        ArthurRelative.weight hG hi ν D Δ α.val (height hi hK hρ (mG y)) :=
      (continuous_linear_height hi hK hρ _).comp (map F _ G _).continuous
    obtain ⟨W, hW⟩ := hΩM.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨W, fun y hy => by simpa only [Real.norm_eq_abs] using hW y hy⟩
  choose W hW using hbd
  refine ⟨fun α => ArthurRelative.weight hG hi ν D Δ α.val Tp - W α,
    fun u b x y hy κ hκ hτ hτh α => ?_⟩
  have hα := Finset.mem_filter.mp α.property
  have hαΔ : α.val ∈ Δ := (mem_simpleFinset hG hi).mp hα.1
  have hαQ : α.val ∉ (SQ : Set Roots) := fun h => hα.2 ((hJS α.val).mp h)
  have hpos := ArthurRelative.weight_pos_of_tau_tauHat hG hi D hν (Finset.coe_subset.mpr hQP)
    hSPΔ hτ hτh hαΔ hαQ
  have e1 : ArthurRelative.weight hG hi ν D Δ α.val =
      ArthurRelative.weight hG hi ν (𝓕).coroots Δ α.val :=
    ArthurRelative.weight_eq_of_reflectionData hG hi hν D _ subset_rfl hαΔ
  have hwv : ArthurRelative.weight hG hi ν D Δ α.val ((𝓕).relativeSplitVector Q[SQ] (eB b)) =
      eB b α := by
    rw [e1]
    have h := (𝓕).relativeSplitVector_weight Q[SQ] (eB b) α
    rw [(𝓕).weightCoordinate_eq_weight] at h
    exact h
  have hwu : ArthurRelative.weight hG hi ν D Δ α.val (height hi hK hρ (mG (bM x))) = 0 := by
    rw [e1]
    have h := (𝓕).weightCoordinate_eq_zero_of_mem_corootSubspace Q[SQ]
      ((𝓕).minimalHeight_positiveMap_mem Q[SQ] hK𝓕 k hsetupM x) α
    rw [(𝓕).weightCoordinate_eq_weight] at h
    exact h
  rw [map_sub, map_height_chart hG hi hν hK hρ k (ArthurRelative.weight hG hi ν D Δ α.val) u b x y
    hκ, hwv, hwu] at hpos
  have := hW α y hy
  linarith [le_abs_self (ArthurRelative.weight hG hi ν D Δ α.val (height hi hK hρ (mG y)))]

include hSQ in
/-- **The exponent on a Siegel chart.** For `ω ∈ 𝔞_{0,ℂ}^*` there is `E` with
`Re ⟨ω, H_Q(u b b_M(x) y κ)⟩ ≤ ∑_α y_α(b) Re ⟨ω, (α^∨)_Q⟩ + E` for `y` in a compact set `Ω_M`:
`H_Q(b) = ∑_α y_α(b) (α^∨)_Q`, `H_0(b_M(x))` has no `𝔞_Q`-component, and `⟨ω, H_Q(y)⟩` is
bounded on `Ω_M`. -/
theorem exists_chart_exponent (hsetupM : Msetup)
    {ΩM : Set (AdelicGroupPoints F ((𝓕).M Q[SQ]))} (hΩM : IsCompact ΩM) (ω : V T →ₗ[ℝ] ℂ) :
    ∃ E : ℝ, ∀ (u : Nrad) (b : Bsplit) (x : intrinsicSubgroup F T₁), ∀ y ∈ ΩM, ∀ κ ∈ K,
      (ω (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
        (height hi hK hρ ((u : Points) * (mG (pp b.val) * mG (bM x * y)) * κ)))).re ≤
        ∑ α, eB b α * (ω ((𝓕).projectedSimpleCoroot Q[SQ] α).val).re + E := by
  have hK𝓕 := isIwasawaCompact_familyBot hG hi hν hK
  have hπ := levelProjection_eq_family hG hi hν D hSQ
  have hcont : Continuous fun y : AdelicGroupPoints F ((𝓕).M Q[SQ]) =>
      (ω (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
        (height hi hK hρ (mG y)))).re :=
    Complex.continuous_re.comp ((continuous_complexLinear_height hi hK hρ
      (ω.comp (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)))).comp
        (map F _ G _).continuous)
  obtain ⟨E, hE⟩ := hΩM.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨E, fun u b x y hy κ hκ => ?_⟩
  have hv : ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
      ((𝓕).relativeSplitVector Q[SQ] (eB b)) = (𝓕).relativeSplitVector Q[SQ] (eB b) := by
    rw [hπ]
    exact (𝓕).levelProjection_relativeSplitVector Q[SQ] _
  have hu : ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
      (height hi hK hρ (mG (bM x))) = 0 := by
    rw [hπ]
    exact (𝓕).levelProjection_eq_zero_of_mem_corootSubspace Q[SQ]
      ((𝓕).minimalHeight_positiveMap_mem Q[SQ] hK𝓕 k hsetupM x)
  have hkey : ω (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
      (height hi hK hρ ((u : Points) * (mG (pp b.val) * mG (bM x * y)) * κ))) =
      ω (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
        ((𝓕).relativeSplitVector Q[SQ] (eB b))) +
      (ω (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
          (height hi hK hρ (mG (bM x)))) +
        ω (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
          (height hi hK hρ (mG y)))) :=
    map_height_chart hG hi hν hK hρ k
      (ω.comp (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots))) u b x y hκ
  have hsplit : ω ((𝓕).relativeSplitVector Q[SQ] (eB b)) =
      ∑ α, ω (eB b α • ((𝓕).projectedSimpleCoroot Q[SQ] α).val) :=
    (congrArg ω ((𝓕).relativeSplitVector_apply Q[SQ] (eB b))).trans (map_sum ω _ _)
  have hsm : ∀ α, (ω (eB b α • ((𝓕).projectedSimpleCoroot Q[SQ] α).val)).re =
      eB b α * (ω ((𝓕).projectedSimpleCoroot Q[SQ] α).val).re := by
    intro α
    have h : ω (eB b α • ((𝓕).projectedSimpleCoroot Q[SQ] α).val) =
        eB b α • ω ((𝓕).projectedSimpleCoroot Q[SQ] α).val := map_smul ω _ _
    rw [h, Complex.real_smul, Complex.re_ofReal_mul]
  rw [hkey, hv, hu, map_zero, zero_add, hsplit, Complex.add_re, Complex.re_sum]
  simp only [hsm]
  have h := hE y hy
  rw [Real.norm_eq_abs] at h
  linarith [le_abs_self (ω (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
    (height hi hK hρ (mG y)))).re]

include hSQ in
/-- **The integrand of the `Q`-term on a Siegel chart.** Suppose that on the chart points
`u b b_M(x) y κ` (`x` in the chamber of the Siegel torus of `M_Q` with threshold `t`, `y ∈ Ω_M`,
`κ ∈ K`) the relative truncations `Λ^{T,Q}φ`, `Λ^{T,Q}ψ` satisfy the bounds of
`exists_norm_relativeTruncation_chart_le`. Then there are constants `c_α`, `r ≥ 0`, `B ≥ 0` such
that for every `ω` there is `E` with
`|Λ^{T,Q}φ conj(Λ^{T,Q}ψ) e^{⟨ω, H_Q⟩} τ_Q^P τ̂_P|(u b b_M(x) y κ) ≤
1_{y(b) > c} B e^E e^{∑_α (Re ⟨ω, (α^∨)_Q⟩ y_α(b) + r |y_α(b)|)} δ(x) σ(x)^{−d}`,
where `y_α(b)` are the coroot coordinates of `b`, `δ` is the modulus of the Siegel torus of `M_Q`
and `σ(x) = 1 + ∑_β |log |β(x)||`: the decay of `Λ^{T,Q}φ` along `M_Q` absorbs the growth in `σ`
(`StandardParabolicFamily.exists_leviChamber_exp_le`). -/
theorem exists_enorm_twistedPairingIntegrand_chart_le (hsetupM : Msetup) {t : ℝ≥0ˣ}
    {ΩM : Set (AdelicGroupPoints F ((𝓕).M Q[SQ]))} (hΩM : IsCompact ΩM) {SP : Finset Roots}
    (hQP : SQ ⊆ SP) (hSP : SP ⊆ simpleFinset ν hG hi) (Tp : V T) (d : ℕ)
    {φ ψ : Points → ℂ}
    (hφ : ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (u : Nrad) (b : Bsplit), ∀ x ∈ chamberM t, ∀ y ∈ ΩM, ∀ κ ∈ K,
        ‖relativeTruncation hG hi D hK hρ SQ Tp φ
            ((u : Points) * (mG (pp b.val) * mG (bM x * y)) * κ)‖ ≤
          B * Real.exp (r * (∑ α, |eB b α| + σM x)) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SQ, characterLog F T₁.toGrp x.val (k ≫ β)))
    (hψ : ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (u : Nrad) (b : Bsplit), ∀ x ∈ chamberM t, ∀ y ∈ ΩM, ∀ κ ∈ K,
        ‖relativeTruncation hG hi D hK hρ SQ Tp ψ
            ((u : Points) * (mG (pp b.val) * mG (bM x * y)) * κ)‖ ≤
          B * Real.exp (r * (∑ α, |eB b α| + σM x)) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SQ, characterLog F T₁.toGrp x.val (k ≫ β))) :
    ∃ (c : (𝓕).relativeSimpleRoots Q[SQ] → ℝ) (r B : ℝ), 0 ≤ r ∧ 0 ≤ B ∧
      ∀ ω : V T →ₗ[ℝ] ℂ, ∃ E : ℝ, ∀ (u : Nrad) (b : Bsplit), ∀ x ∈ chamberM t, ∀ y ∈ ΩM,
        ∀ κ ∈ K,
        ‖twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ
            ((u : Points) * (mG (pp b.val) * mG (bM x * y)) * κ)‖ₑ ≤
          {z : (𝓕).relativeSimpleRoots Q[SQ] → ℝ | ∀ α, c α < z α}.indicator
              (fun z => ENNReal.ofReal (B * Real.exp E *
                Real.exp (∑ α, ((ω ((𝓕).projectedSimpleCoroot Q[SQ] α).val).re * z α +
                  r * |z α|))))
              (eB b) *
            (siegelModulusNN (i := (𝓕).torus Q[SQ]) (ν := (𝓕).ν) (j := k) x : ℝ≥0∞) *
            ENNReal.ofReal ((σM x)⁻¹ ^ d) := by
  classical
  have hJS := mem_finsetIndex_iff hG hi hν hSQ
  obtain ⟨rφ, hrφ, hBφ⟩ := hφ
  obtain ⟨rψ, hrψ, hBψ⟩ := hψ
  obtain ⟨n, C', hC', hLevi⟩ := (𝓕).exists_leviChamber_exp_le Q[SQ] k hJS t (rφ + rψ) d
  obtain ⟨Bφ, hBφ0, hφn⟩ := hBφ n
  obtain ⟨Bψ, hBψ0, hψ0⟩ := hBψ 0
  obtain ⟨c, hc⟩ := exists_chart_cutoff hG hi hν D hK hρ hSQ k hsetupM hΩM hQP hSP Tp
  refine ⟨c, rφ + rψ, Bφ * Bψ * C', add_nonneg hrφ hrψ,
    mul_nonneg (mul_nonneg hBφ0 hBψ0) hC', fun ω => ?_⟩
  obtain ⟨E, hE⟩ := exists_chart_exponent hG hi hν D hK hρ hSQ k hsetupM hΩM ω
  refine ⟨E, fun u b x hx y hy κ hκ => ?_⟩
  by_cases hcut : ArthurRelative.tau hG hi ν D (SQ : Set Roots) (SP : Set Roots)
      (height hi hK hρ ((u : Points) * (mG (pp b.val) * mG (bM x * y)) * κ) - Tp) ≠ 0 ∧
    ArthurRelative.tauHat hG hi ν D (SP : Set Roots) Δ
      (height hi hK hρ ((u : Points) * (mG (pp b.val) * mG (bM x * y)) * κ) - Tp) ≠ 0
  swap
  · have h0 : twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ
        ((u : Points) * (mG (pp b.val) * mG (bM x * y)) * κ) = 0 := by
      unfold twistedPairingIntegrand
      rcases not_and_or.mp hcut with h | h
      · simp only [not_not.mp h, Int.cast_zero, mul_zero, zero_mul]
      · simp only [not_not.mp h, Int.cast_zero, mul_zero]
    rw [h0, enorm_zero]
    exact zero_le
  have hcb : eB b ∈ {z : (𝓕).relativeSimpleRoots Q[SQ] → ℝ | ∀ α, c α < z α} :=
    hc u b x y hy κ hκ hcut.1 hcut.2
  have hA := hφn u b x hx y hy κ hκ
  have hB := hψ0 u b x hx y hy κ hκ
  have hX := hE u b x y hy κ hκ
  have hL := hLevi x hx
  have hS2 : ∑ α, ((ω ((𝓕).projectedSimpleCoroot Q[SQ] α).val).re * eB b α +
      (rφ + rψ) * |eB b α|) =
      ∑ α, eB b α * (ω ((𝓕).projectedSimpleCoroot Q[SQ] α).val).re +
        (rφ + rψ) * ∑ α, |eB b α| := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun α _ => mul_comm _ _
  simp only [Set.indicator_of_mem hcb]
  generalize (u : Points) * (mG (pp b.val) * mG (bM x * y)) * κ = g at hA hB hX ⊢
  have hreal := (norm_twistedPairingIntegrand_le hG hi D hK hρ SQ SP Tp ω φ ψ g).trans
    (chart_product_le hA hB hX hL (norm_nonneg _) hBφ0 hBψ0)
  rw [← hS2] at hreal
  have h1 : 0 ≤ Bφ * Bψ * C' * Real.exp E *
      Real.exp (∑ α, ((ω ((𝓕).projectedSimpleCoroot Q[SQ] α).val).re * eB b α +
        (rφ + rψ) * |eB b α|)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hBφ0 hBψ0) hC') (Real.exp_pos _).le)
      (Real.exp_pos _).le
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul h1,
    ← ENNReal.ofReal_mul (mul_nonneg h1 NNReal.zero_le_coe)]
  exact ENNReal.ofReal_le_ofReal hreal

end Chart

omit [NumberField F] in
include hν in
/-- **The projected coroots are in the cone.** If `C ≥ 0` and `Re ⟨ω, β^∨⟩ < −C` for all simple
roots `β`, then `Re ⟨ω, (α^∨)_Q⟩ < −C` for every simple root `α ∉ Δ_0^Q`. -/
theorem re_projectedSimpleCoroot_lt {SQ : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi)
    {C : ℝ} (hC : 0 ≤ C) {ω : V T →ₗ[ℝ] ℂ} (hω : ω ∈ negativeCorootParameters ν D C)
    (α : (𝓕).relativeSimpleRoots Q[SQ]) :
    (ω ((𝓕).projectedSimpleCoroot Q[SQ] α).val).re < -C := by
  classical
  have hω' : ∀ β : Δ,
      (ω (D.realCoroot ⟨β.1, simpleRelativeRoots_subset_relativeRoots i ν β.2⟩)).re < -C := hω
  have hJS := mem_finsetIndex_iff hG hi hν hSQ
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β h => (mem_simpleFinset hG hi).mp (hSQ h)
  have hα := Finset.mem_filter.mp α.property
  have hαΔ : α.val ∈ Δ := (mem_simpleFinset hG hi).mp hα.1
  have hαQ : α.val ∉ (SQ : Set Roots) := fun h => hα.2 ((hJS α.val).mp h)
  have hpc : ((𝓕).projectedSimpleCoroot Q[SQ] α).val =
      ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
        (D.realCoroot ⟨α.val, simpleRelativeRoots_subset_relativeRoots i ν hαΔ⟩) := by
    rw [levelProjection_eq_family hG hi hν D hSQ,
      ArthurRelative.realCoroot_eq_of_reflectionData hG hi D (𝓕).coroots]
    rfl
  rw [hpc]
  refine lt_of_le_of_lt (ArthurRelative.re_apply_levelProjection_realCoroot_le hG hi D hν hSQΔ
    hαΔ hαQ ω fun β hβ => ?_) (hω' ⟨α.val, hαΔ⟩)
  exact (hω' ⟨β, hSQΔ hβ⟩).le.trans (by linarith)

/-! ### Convergence -/

/-- **Absolute convergence of the `Q`-term of `I_P` for forms on the level of `Q`.** Let `Q ⊆ P`
be standard parabolic subgroups (`Δ_0^Q = SQ ⊆ SP = Δ_0^P`), `φ`, `ψ` automorphic forms on
`Q(F) U_Q(𝔸) \ G(𝔸)` and `T` a truncation parameter for which every automorphic form `φ'` on
`Q(F) U_Q(𝔸) \ G(𝔸)` has the rapid decay
`|Λ^{T,Q}φ'(a c)| ≤ B e^{r R} e^{−n ∑_{β ∈ Δ_0^Q} β(H_0(a))}` of
`relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay` (hypothesis `hLG`). Then there is
`C ≥ 0` such that for every `ω` with `Re ⟨ω, α^∨⟩ < −C` for all simple roots `α`, the integrand
`Λ^{T,Q}φ conj(Λ^{T,Q}ψ) e^{⟨ω, H_Q⟩} τ_Q^P(H_0 − T) τ̂_P(H_0 − T)` is integrable on
`Q(F) \ G(𝔸)¹` for the quotient measure of any Haar measure `μ₁` on `G(𝔸)¹`.

Proof: the integral over `Q(F) \ G(𝔸)¹` is bounded by an integral over the coordinates of a Siegel
set (`StandardParabolicFamily.exists_parabolicQuotient_lintegral_le`), the integrand is bounded on
the chart by `exists_enorm_twistedPairingIntegrand_chart_le`, and the remaining integral over the
split component `A_Q^G` is finite once `Re ⟨ω, (α^∨)_Q⟩ + r + |d_α| < 0`
(`StandardParabolicFamily.lintegral_relativePositive_lt_top`, `re_projectedSimpleCoroot_lt`). -/
theorem exists_integrable_twistedPairingIntegrand_of_automorphicOn {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) (μ₁ : Measure (normOneSubgroup F G))
    [μ₁.IsHaarMeasure] {SQ SP : Finset Roots} (hQP : SQ ⊆ SP) (hSP : SP ⊆ simpleFinset ν hG hi)
    (Tp : V T)
    (hLG : ∀ φ' : Points → ℂ, (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] φ' →
      ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
        ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
        (∀ β ∈ SQ, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖relativeTruncation hG hi D hK hρ SQ Tp φ' (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * R) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SQ, eval T β (height hi hK hρ (positiveTorusMap F i a))))
    {φ ψ : Points → ℂ} (hφ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] φ)
    (hψ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω ∈ negativeCorootParameters ν D C,
      Integrable (fun q => twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ
          ((q.out : normOneSubgroup F G) : Points))
        (parabolicNormOneQuotientMeasure i ν (SQ : Set Roots) μ₁) := by
  classical
  have hSQ : SQ ⊆ simpleFinset ν hG hi := hQP.trans hSP
  have hK𝓕 := isIwasawaCompact_familyBot hG hi hν hK
  -- Siegel coordinates of `Q(F) \ G(𝔸)¹`.
  have : IsAffineHom ((𝓕).M Q[SQ]).X.hom :=
    ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive.isAffineHom
  obtain ⟨T₁, k, hsetupM⟩ := (𝓕).exists_leviSiegelAlgebraicSetup Q[SQ]
  obtain ⟨ΩN, t, ΩM, dM, L, da, -, hΩM, hL, hda, -, hGEN⟩ :=
    (𝓕).exists_parabolicQuotient_lintegral_le Q[SQ] hK𝓕 k hsetupM
  -- The bound on the chart.
  have hchφ := exists_norm_relativeTruncation_chart_le hG hi hν D hK hρ hSQ k hsetupM t hΩM Tp
    hφ.2.1.1 hφ.1 (hLG _ hφ)
  have hchψ := exists_norm_relativeTruncation_chart_le hG hi hν D hK hρ hSQ k hsetupM t hΩM Tp
    hψ.2.1.1 hψ.1 (hLG _ hψ)
  obtain ⟨c, r, B, hr, hB, hbound⟩ := exists_enorm_twistedPairingIntegrand_chart_le hG hi hν D hK hρ
    hSQ k hsetupM hΩM hQP hSP Tp dM hchφ hchψ
  have hdsum : 0 ≤ ∑ α, |(𝓕).relativeSplitDensityCoefficient Q[SQ] α| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨r + ∑ α, |(𝓕).relativeSplitDensityCoefficient Q[SQ] α|, add_nonneg hr hdsum,
    fun ω hω => ?_⟩
  obtain ⟨E, hE⟩ := hbound ω
  -- Measurability and invariance of the integrand.
  have hφU : ∀ S ⊆ SQ, ∀ g₀ ∈ rationalImage F (Standard.unipotentHom i ν (S : Set Roots)),
      ∀ g, φ (g₀ * g) = φ g :=
    fun S hS => (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hS hφ.1).2
  have hψU : ∀ S ⊆ SQ, ∀ g₀ ∈ rationalImage F (Standard.unipotentHom i ν (S : Set Roots)),
      ∀ g, ψ (g₀ * g) = ψ g :=
    fun S hS => (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hS hψ.1).2
  have hmeas := measurable_twistedPairingIntegrand hG hi hν D hK hρ hQP hSP Tp ω
    hφ.2.1.1.measurable hψ.2.1.1.measurable hφU hψU
  have hφP : ∀ a ∈ Pᵣ[(SQ : Set Roots)], ∀ x, φ ((a : Points) * x) = φ x :=
    fun a ha x => (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ subset_rfl
      hφ.1).1 a ((mem_parabolicRationalSubgroup_iff a).mp ha) x
  have hψP : ∀ a ∈ Pᵣ[(SQ : Set Roots)], ∀ x, ψ ((a : Points) * x) = ψ x :=
    fun a ha x => (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ subset_rfl
      hψ.1).1 a ((mem_parabolicRationalSubgroup_iff a).mp ha) x
  have hinvP : ∀ g₀ ∈ rationalImage F ((𝓕).p Q[SQ]), ∀ x : Points,
      twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ (g₀ * x) =
        twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ x := by
    intro g₀ hg₀ x
    rw [rationalImage_familyParabolic hG hi hν hSQ] at hg₀
    exact twistedPairingIntegrand_rationalParabolic_mul hG hi hν D hK hρ hQP hSP Tp ω hφP hψP
      ⟨g₀, rationalImage_le_rationalSubgroup _ hg₀⟩ ((mem_parabolicRationalSubgroup_iff _).mpr hg₀)
      x
  -- The exponents in the coroot coordinates.
  have hs : ∀ α : (𝓕).relativeSimpleRoots Q[SQ],
      (ω ((𝓕).projectedSimpleCoroot Q[SQ] α).val).re + r +
        |(𝓕).relativeSplitDensityCoefficient Q[SQ] α| < 0 := by
    intro α
    have h1 := re_projectedSimpleCoroot_lt hG hi hν D hSQ (add_nonneg hr hdsum) hω α
    have h2 : |(𝓕).relativeSplitDensityCoefficient Q[SQ] α| ≤
        ∑ α, |(𝓕).relativeSplitDensityCoefficient Q[SQ] α| :=
      Finset.single_le_sum (f := fun α => |(𝓕).relativeSplitDensityCoefficient Q[SQ] α|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ α)
    linarith
  have hfin := (𝓕).lintegral_relativePositive_lt_top Q[SQ] da hda
    (fun b => {z : (𝓕).relativeSimpleRoots Q[SQ] → ℝ | ∀ α, c α < z α}.indicator
      (fun z => ENNReal.ofReal (B * Real.exp E *
        Real.exp (∑ α, ((ω ((𝓕).projectedSimpleCoroot Q[SQ] α).val).re * z α + r * |z α|))))
      ((𝓕).relativeSplitCoordinatesEquiv Q[SQ] b))
    (fun α => (ω ((𝓕).projectedSimpleCoroot Q[SQ] α).val).re) c (fun _ => r) (B * Real.exp E)
    (fun _ => hr) hs (fun _ => le_rfl)
  -- Finiteness on the quotient by the rational points of the parabolic subgroup of the family.
  have hfinQ : ∀ (Γ' : Subgroup (normOneSubgroup F G))
      (hd : IsDiscrete (Γ' : Set (normOneSubgroup F G))),
      Γ' = parabolicRationalNormOneSubgroup ((𝓕).p Q[SQ]) →
      ∫⁻ q, ‖twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ
          ((q.out : normOneSubgroup F G) : Points)‖ₑ
        ∂LeftCosetSpace.haarQuotientMeasure Γ' hd < ∞ := by
    rintro Γ' hd rfl
    refine (hGEN (fun g => ‖twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ g‖ₑ)
      hmeas.enorm (fun g₀ hg₀ x => by simp only [hinvP g₀ hg₀ x])
      (fun b => {z : (𝓕).relativeSimpleRoots Q[SQ] → ℝ | ∀ α, c α < z α}.indicator
        (fun z => ENNReal.ofReal (B * Real.exp E *
          Real.exp (∑ α, ((ω ((𝓕).projectedSimpleCoroot Q[SQ] α).val).re * z α + r * |z α|))))
        ((𝓕).relativeSplitCoordinatesEquiv Q[SQ] b))
      (fun u _ b x hx y hy κ hκ => hE u b x hx y hy κ hκ)).trans_lt ?_
    refine ENNReal.mul_lt_top hL ?_
    rw [lintegral_congr fun b => mul_comm _ _]
    exact hfin
  refine integrable_parabolicNormOneQuotientMeasure (SQ : Set Roots) μ₁
    (f := fun g : normOneSubgroup F G => twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ
      (g : Points)) (hmeas.comp measurable_subtype_coe) ?_
    (hfinQ _ _ (parabolicNormOneSubgroup_eq_familyParabolic hG hi hν hSQ))
  intro g₀ hg₀ g
  have hg₀' : (g₀ : Points) ∈ rationalImage F ((𝓕).p Q[SQ]) := by
    rw [parabolicNormOneSubgroup_eq_familyParabolic hG hi hν hSQ] at hg₀
    obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := hg₀
    exact ⟨q, rfl⟩
  exact hinvP _ hg₀' g

/-- The integrand of the `Q`-term of `I_P` only depends on the constant terms along `Q`:
for continuous `φ`, `ψ` on `U_P(𝔸) M_P(F) \ G(𝔸)` it is the integrand for `φ_Q`, `ψ_Q`
(`relativeTruncation_familyConstantTerm`). -/
theorem twistedPairingIntegrand_familyConstantTerm {SQ SP : Finset Roots} (hQP : SQ ⊆ SP)
    (hSP : SP ⊆ simpleFinset ν hG hi) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) {φ ψ : Points → ℂ}
    (hφc : Continuous φ) (hψc : Continuous ψ)
    (hφ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SP]) ((𝓕).iU Q[SP])
      ((𝓕).l Q[SP])) φ)
    (hψ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SP]) ((𝓕).iU Q[SP])
      ((𝓕).l Q[SP])) ψ) :
    twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω ((𝓕).constantTerm Q[SQ] φ)
        ((𝓕).constantTerm Q[SQ] ψ) =
      twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ := by
  funext x
  unfold twistedPairingIntegrand
  rw [relativeTruncation_familyConstantTerm hG hi hν D hK hρ hQP hSP Tp hφc hφ,
    relativeTruncation_familyConstantTerm hG hi hν D hK hρ hQP hSP Tp hψc hψ]

/-- **Absolute convergence of the `Q`-term of `I_P`.** Let `Q ⊆ P` be standard parabolic subgroups
(`Δ_0^Q = SQ ⊆ SP = Δ_0^P`), `φ`, `ψ` automorphic forms on `P(F) U_P(𝔸) \ G(𝔸)` and `T` a truncation
parameter for which every automorphic form `φ'` on `Q(F) U_Q(𝔸) \ G(𝔸)` has the rapid decay of
`relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay` (hypothesis `hLG`). Then there is
`C ≥ 0` such that for every `ω` with `Re ⟨ω, α^∨⟩ < −C` for all simple roots `α`, the integrand of
the `Q`-term is integrable on `Q(F) \ G(𝔸)¹` for the quotient measure of any Haar measure `μ₁` on
`G(𝔸)¹`.

Proof: the constant terms `φ_Q`, `ψ_Q` are automorphic on `Q(F) U_Q(𝔸) \ G(𝔸)`
(`constantTermAutomorphy`), the integrand of `φ`, `ψ` is that of `φ_Q`, `ψ_Q`
(`twistedPairingIntegrand_familyConstantTerm`), and
`exists_integrable_twistedPairingIntegrand_of_automorphicOn` applies. -/
theorem exists_integrable_twistedPairingIntegrand {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hrho : IsClosedSubgroup rho)
    (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) (μ₁ : Measure (normOneSubgroup F G))
    [μ₁.IsHaarMeasure] {SQ SP : Finset Roots} (hQP : SQ ⊆ SP) (hSP : SP ⊆ simpleFinset ν hG hi)
    (Tp : V T)
    (hLG : ∀ φ' : Points → ℂ, (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] φ' →
      ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
        ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
        (∀ β ∈ SQ, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖relativeTruncation hG hi D hK hρ SQ Tp φ' (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * R) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SQ, eval T β (height hi hK hρ (positiveTorusMap F i a))))
    {φ ψ : Points → ℂ} (hφ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SP] φ)
    (hψ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SP] ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω ∈ negativeCorootParameters ν D C,
      Integrable (fun q => twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ
          ((q.out : normOneSubgroup F G) : Points))
        (parabolicNormOneQuotientMeasure i ν (SQ : Set Roots) μ₁) := by
  have hle : Q[SQ] ≤ Q[SP] := by
    change (SQ : Set Roots) ∩ Δ ⊆ (SP : Set Roots) ∩ Δ
    exact Set.inter_subset_inter_left _ (Finset.coe_subset.mpr hQP)
  have hφQ := constantTermAutomorphy F G (𝓕) Kinf rho hsmooth hrho _ _ hle φ hφ
  have hψQ := constantTermAutomorphy F G (𝓕) Kinf rho hsmooth hrho _ _ hle ψ hψ
  obtain ⟨C, hC, h⟩ := exists_integrable_twistedPairingIntegrand_of_automorphicOn hG hi hν D hK hρ
    rho hsmooth Kinf μ₁ hQP hSP Tp hLG hφQ hψQ
  refine ⟨C, hC, fun ω hω => ?_⟩
  have h' := h ω hω
  rw [twistedPairingIntegrand_familyConstantTerm hG hi hν D hK hρ hQP hSP Tp ω hφ.2.1.1 hψ.2.1.1
    hφ.1 hψ.1] at h'
  exact h'

/-- **Lapid 2011, §5.2 (p.320); Jacquet–Lapid–Rogawski 1999: common convergence of the
`ω`-twisted integrals `I_P(φ_a, ψ_b, τ̂_P, T, ω)`**, from the rapid decay of relative truncations
(`RelativeTruncationRapidDecayStatement`). The threshold `c₀` is the one of
`relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay`; for finitely many pairs of forms the
common set of parameters is `{ω : Re ⟨ω, α^∨⟩ < −C for all α ∈ Δ_0}` for the largest of the
constants `C` of `exists_integrable_twistedPairingIntegrand`. -/
theorem twistedTruncatedInnerProductCommonConvergence_of_rapidDecay
    (h : RelativeTruncationRapidDecayStatement) :
    TwistedTruncatedInnerProductCommonConvergenceStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν fam D hρ K hKmax hK₀ hKstd hKpos N d rho hsmooth hrho μ₁
    hμ₁ Kinf
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨c₀, hc₀⟩ := relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay h hG hi hν D hρ
    hKmax hK₀ hKstd hKpos rho hsmooth hrho
  refine ⟨c₀, fun SP hSP Tp hTp m m' φs ψs hφs hψs => ?_⟩
  choose C hC0 hC using fun x : SP.powerset × Fin m × Fin m' =>
    exists_integrable_twistedPairingIntegrand hG hi hν D hK₀ hρ rho hsmooth hrho Kinf μ₁
      (Finset.mem_powerset.mp x.1.2) hSP Tp
      (fun φ hφ => hc₀ x.1.1 ((Finset.mem_powerset.mp x.1.2).trans hSP) φ hφ Tp hTp)
      (hφs x.2.1) (hψs x.2.2)
  obtain ⟨Cmax, hCmax⟩ := (Set.finite_range C).bddAbove
  refine ⟨negativeCorootParameters ν D (max Cmax 0),
    fun n e => isOpen_preimage_negativeCorootParameters hG hi D _ e,
    negativeCorootParameters_nonempty hG hi hν D _, fun ω hω a b SQ hSQ => ?_⟩
  have hle : C (⟨SQ, hSQ⟩, a, b) ≤ max Cmax 0 :=
    (hCmax ⟨(⟨SQ, hSQ⟩, a, b), rfl⟩).trans (le_max_left _ _)
  exact hC (⟨SQ, hSQ⟩, a, b) ω fun α => (hω α).trans_le (neg_le_neg hle)

end Langlands.Global.ArthurTruncation
