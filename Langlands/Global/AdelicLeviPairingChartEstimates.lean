import Langlands.Global.AdelicLeviTwistedPairingConvergence
import Langlands.Global.AdelicRelativeSplitChamberIntegral

/-! # Estimates on Siegel charts of a Levi subgroup for functions with interpolated split orbits

Let `R ⊆ Q` be standard parabolic subgroups. The quotient `(R ∩ M_Q)(F) \ M_Q(𝔸)¹` is covered by
the chart points `m = n b x y κ` with `n ∈ U_{R,Q}(𝔸)`, `b` in the relative positive split
component `A_R^Q`, `x` in a chamber of the Siegel torus of `M_R`, `y` in a compact subset of
`M_R(𝔸)` and `κ` in a compact subgroup of `M_Q(𝔸)`. This module proves two estimates at these
points.

* `ArthurTruncation.exists_norm_chart_le_of_interpolation`: a function `f` on `G(𝔸)` which is
  left invariant under `N_R(𝔸)`, decays along translates by positive torus points as in
  `exists_norm_relativeTruncation_positiveTorusMap_mul_le`, and whose orbits under the positive
  split component `A_R` are interpolated by finitely many functions `ℓ_j` on `A_R`
  (`f(a z) = ∑_j f(a_j z) ℓ_j(a)`), is bounded at the chart points by
  `B (∑_j |ℓ_j(x_b)|) e^{r σ(x)} e^{−n ∑_{β ∈ Δ_0^R} log |β(x)|}`, where `x_b ∈ A_R` has the image
  of `b` in `G(𝔸)`. The dependence on `b` is through the `ℓ_j` only.
* `ArthurTruncation.exists_chart_cutoff_exponent_le`: the factor
  `e^{Re ⟨ω, H_R(m) − H_Q(m)⟩} |τ_R^Q(H_0(m) − T)|` vanishes unless the simple roots of `M_Q`
  outside `M_R` are at least `−M` on `H_R(b)`, and is at most `e^E e^{∑_α s_α y_α(b)}` with
  `s_α = Re ⟨ω, α̌_R − (α̌_R)_Q⟩`.

The estimates refine `ArthurTruncation.exists_leviPairing_chart_bound`, in which the dependence
on `b` is bounded with a loss `e^{r ∑_α |y_α(b)|}`. They are used for the convergence near
`ω = 0` of the twisted Levi integrals of truncated square-integrable forms (Lapid 2011, §7,
p.324). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  PositiveRealTorus ArthurParabolicSpaces AdelicSiegelFactors
  Langlands.LinearAlgebra.RationalSpan Langlands.Automorphic.GroupSchemeFunctions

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
local notation "Points" => AdelicGroupPoints F G
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S
set_option quotPrecheck false in
local notation "M[" S "]" => (𝓕).M ((𝓕).finsetIndex S)
set_option quotPrecheck false in
local notation "ι[" S "]" => ((𝓕).l ((𝓕).finsetIndex S) ≫ (𝓕).p ((𝓕).finsetIndex S))
set_option quotPrecheck false in
local notation "low[" SQ "]" => (𝓕).intrinsicStandardFamily ((𝓕).finsetIndex SQ)
set_option quotPrecheck false in
local notation "L[" SQ "," SR "," h "]" =>
  (𝓕).intrinsicStandardIndex ((𝓕).finsetIndex SQ) ((𝓕).finsetIndex SR) h
set_option quotPrecheck false in
local notation "ML[" SQ "," SR "," h "]" =>
  (low[SQ]).M ((𝓕).intrinsicStandardIndex ((𝓕).finsetIndex SQ) ((𝓕).finsetIndex SR) h)
set_option quotPrecheck false in
local notation "mL[" SQ "," SR "," h "]" =>
  map F ((low[SQ]).M (L[SQ, SR, h])) M[SQ]
    ((low[SQ]).l (L[SQ, SR, h]) ≫ (low[SQ]).p (L[SQ, SR, h]))
set_option quotPrecheck false in
local notation "pp[" SQ "," SR "," h "]" =>
  positivePointMap F ((low[SQ]).M (L[SQ, SR, h])) ((low[SQ]).A (L[SQ, SR, h]))
    ((low[SQ]).a (L[SQ, SR, h]))
set_option quotPrecheck false in
local notation "B[" SQ "," SR "," h "]" =>
  relativePositiveSubgroup ((low[SQ]).l (L[SQ, SR, h]) ≫ (low[SQ]).p (L[SQ, SR, h]))
    ((low[SQ]).a (L[SQ, SR, h]))
set_option quotPrecheck false in
local notation "N[" SQ "," SR "," h "]" =>
  AdelicSubgroupPoints.adelicPoints F M[SQ]
    (SubgroupFunctor.range ((low[SQ]).iU (L[SQ, SR, h]) ≫ (low[SQ]).p (L[SQ, SR, h])))
set_option quotPrecheck false in
local notation "bM[" SQ "," SR "," h "," k "]" =>
  positiveMap F ((low[SQ]).M (L[SQ, SR, h])) (low[SQ]).T ((low[SQ]).torus (L[SQ, SR, h])) _ k

set_option quotPrecheck false in
local notation "pc[" SQ "," SR "," h "," α "]" =>
  ((low[SQ]).projectedSimpleCoroot (L[SQ, SR, h]) α).val
set_option quotPrecheck false in
local notation "sQ[" ω "," SQ "," SR "," h "," α "]" =>
  ((LinearMap.comp ω (LinearMap.id - ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)))
    ((low[SQ]).projectedSimpleCoroot (L[SQ, SR, h]) α).val).re


set_option maxHeartbeats 1600000 in
/-- **Functions with interpolated split orbits on the chart of `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`.** Let
`f` be left invariant under `N_R(𝔸)`, with the bounds at translates of positive torus points of
`exists_norm_relativeTruncation_positiveTorusMap_mul_le`, and let `a_j ∈ A_R`, `ℓ_j : A_R → ℂ`
(`j = 1, …, m`) be such that `f(a z) = ∑_j f(a_j z) ℓ_j(a)` for all `a ∈ A_R`, `z ∈ G(𝔸)`. For a
compact set `Ω_g ⊆ G(𝔸)`, a compact set `Ω_M ⊆ M_R(𝔸)` and a chamber threshold `t` there is
`r ≥ 0` such that for every `n` there is `B ≥ 0` with
`|f(ι(m) g)| ≤ B (∑_j |ℓ_j(x_b)|) e^{r σ(x)} e^{−n ∑_{β ∈ Δ_0^R} log |β(x)|}`
at the chart points `m = n b x y κ` and `g ∈ Ω_g`, for every `x_b ∈ A_R` with the image of `b` in
`G(𝔸)`. Here `σ(x) = 1 + ∑_β |log |β(x)||`.

Proof: `ι(m) g = u x_b a_x c` with `u ∈ N_R(𝔸)`, `a_x` the torus point of `x` and `c = y κ g` in a
compact set; `f(x_b a_x c) = ∑_j f(a_j a_x c) ℓ_j(x_b)`, and `a_j a_x c = a_x (a_j c)` with
`a_j c` in a compact set, to which the bound at translates of the torus point `a_x` applies. -/
theorem exists_norm_chart_le_of_interpolation [IsAffine G.X.left] {SQ SR : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (hle : Q[SR] ≤ Q[SQ])
    {K' : Subgroup (AdelicGroupPoints F M[SQ])}
    (hK' : IsIwasawaCompact ((low[SQ]).p (low[SQ]).bot) K')
    {Tm : CommGroupScheme (Spec (CommRingCat.of F))} (k : Tm ⟶ (low[SQ]).T)
    (hsetupM : IsSiegelAlgebraicSetup F (ML[SQ, SR, hle]) (low[SQ]).T
      ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν Tm k)
    {f : Points → ℂ}
    (hfu : ∀ (u : AdelicSubgroupPoints.adelicPoints F G
        (SubgroupFunctor.range ((𝓕).iU Q[SR] ≫ (𝓕).p Q[SR]))) (z : Points),
      f ((u : Points) * z) = f z)
    (hdec : ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
      ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
        (∀ β ∈ SR, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖f (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * R) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (height hi hK hρ (positiveTorusMap F i a))))
    {m : ℕ} (pts : Fin m → (𝓕).positiveSplitComponent Q[SR])
    (ℓ : Fin m → (𝓕).positiveSplitComponent Q[SR] → ℂ)
    (hint : ∀ (a : (𝓕).positiveSplitComponent Q[SR]) (z : Points),
      f (map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) a.val * z) =
        ∑ j, f (map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) (pts j).val * z) * ℓ j a)
    (Ωg : Set Points) (hΩg : IsCompact Ωg) (t : ℝ≥0ˣ)
    (ΩM : Set (AdelicGroupPoints F (ML[SQ, SR, hle]))) (hΩM : IsCompact ΩM) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ nn : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ g ∈ Ωg, ∀ (n : N[SQ, SR, hle]) (b : B[SQ, SR, hle]),
      ∀ x ∈ weakSimpleRootChamber F Tm (low[SQ]).T k (ML[SQ, SR, hle])
        ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν t,
      ∀ y ∈ ΩM, ∀ κ ∈ K', ∀ xb : (𝓕).positiveSplitComponent Q[SR],
        map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) xb.val =
          map F M[SQ] G ι[SQ] (mL[SQ, SR, hle] (pp[SQ, SR, hle] b.val)) →
        ‖f (map F M[SQ] G ι[SQ] ((n : AdelicGroupPoints F M[SQ]) *
          (mL[SQ, SR, hle] (pp[SQ, SR, hle] b.val) *
            mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x * y)) * κ) * g)‖ ≤
          B * (∑ j, ‖ℓ j xb‖) *
            Real.exp (r * siegelRootLogSize ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν k x) *
            Real.exp (-(nn : ℝ) * ∑ β ∈ SR, characterLog F Tm.toGrp x.val (k ≫ β)) := by
  classical
  have hKs : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have : IsAffineHom M[SQ].X.hom :=
    ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive.isAffineHom
  have : IsAffineHom (ML[SQ, SR, hle]).X.hom :=
    ((low[SQ]).isCompatible (L[SQ, SR, hle])).levi.isConnectedReductive.isAffineHom
  have : Mono (low[SQ]).i.hom.hom.left := (low[SQ]).maximalSplit.isSplitSubtorus.mono
  have hI : ((L[SQ, SR, hle]).val : Set Roots) = (SR : Set Roots) := by
    change (SR : Set Roots) ∩ Δ = (SR : Set Roots)
    exact Set.inter_eq_left.mpr fun β hβ => hKs (hRQ hβ)
  have hSRL : ∀ β, β ∈ SR ↔ β ∈ (L[SQ, SR, hle]).val := fun β => by
    rw [← Finset.mem_coe, ← hI]
    exact Iff.rfl
  -- a finite set of characters spanning `X(T) ⊗ ℚ`
  obtain ⟨Zχ, hZ, -, hspan⟩ := exists_finite_ambient_characters_span F i ν hG hi hν
  let SΔ : Finset Roots := simpleFinset ν hG hi
  let S : Finset Roots := SΔ ∪ hZ.toFinset
  have hS : ratSpan (S : Set Roots) = ⊤ := by
    have hSe : (S : Set Roots) = Δ ∪ Zχ := by
      ext χ
      simp only [S, SΔ, Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union, Finset.mem_coe,
        mem_simpleFinset hG hi]
    rw [hSe]
    exact hspan
  -- the compact sets
  let cMap : AdelicGroupPoints F (ML[SQ, SR, hle]) × AdelicGroupPoints F M[SQ] → Points :=
    fun q => map F M[SQ] G ι[SQ] (mL[SQ, SR, hle] q.1 * q.2)
  have hcMap : Continuous cMap :=
    (map F M[SQ] G ι[SQ]).continuous.comp
      (((mL[SQ, SR, hle]).continuous.comp continuous_fst).mul continuous_snd)
  let Ω₀ : Set Points := cMap '' (ΩM ×ˢ (K' : Set (AdelicGroupPoints F M[SQ])))
  have hΩ₀ : IsCompact Ω₀ := (hΩM.prod hK'.isCompact).image hcMap
  have hΩ : IsCompact (Ω₀ * Ωg) := hΩ₀.mul hΩg
  let Ω' : Set Points := ⋃ j : Fin m,
    (fun c : Points => map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) (pts j).val * c) '' (Ω₀ * Ωg)
  have hΩ' : IsCompact Ω' :=
    isCompact_iUnion fun j => hΩ.image (continuous_const.mul continuous_id)
  -- the decay of `f`
  obtain ⟨r, hr, hdecr⟩ := hdec Ω' hΩ' (Real.log ((t : ℝ≥0) : ℝ)) S hS
  -- the characters of `S` on the coroot subspace of the Levi
  have hχ : ∀ χ : Roots, ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      (∀ v ∈ ArthurRelative.corootSubspace (low[SQ]).coroots (L[SQ, SR, hle]).val, ∀ R : ℝ, 0 ≤ R →
        (∀ β ∈ (L[SQ, SR, hle]).val, |eval T β v| ≤ R) → |eval T χ v| ≤ C₂ * R) := fun χ =>
    (low[SQ]).exists_abs_le_of_mem_corootSubspace (L[SQ, SR, hle]) (eval T χ)
  choose C₂ hC₂ hC₂b using hχ
  set D₂ := ∑ χ ∈ S, C₂ χ with hD₂
  have hD₂0 : 0 ≤ D₂ := Finset.sum_nonneg fun χ _ => hC₂ χ
  refine ⟨r * D₂, mul_nonneg hr hD₂0, fun nn => ?_⟩
  obtain ⟨B, hB⟩ := hdecr nn
  refine ⟨|B|, abs_nonneg _, ?_⟩
  intro g hg n b x hx y hy κ hκ xb hxb
  have hσ := one_le_siegelRootLogSize ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν k x
  set σx := siegelRootLogSize ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν k x with hσx
  -- the height of the torus point of `x`
  set vx : V T := (low[SQ]).minimalHeight hK' (mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x)) with hvx
  have hvxmem : vx ∈ ArthurRelative.corootSubspace (low[SQ]).coroots (L[SQ, SR, hle]).val :=
    (low[SQ]).minimalHeight_positiveMap_mem (L[SQ, SR, hle]) hK' k hsetupM x
  have hvxβ : ∀ β, eval T β vx = characterLog F Tm.toGrp x.val (k ≫ β) := fun β =>
    (low[SQ]).eval_minimalHeight_positiveMap (L[SQ, SR, hle]) hK' k x β
  have hβtorus : ∀ β ∈ (L[SQ, SR, hle]).val,
      β ∈ simpleRelativeRoots ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν := fun β hβ => by
    rw [(low[SQ]).simpleRelativeRoots_torus_eq (L[SQ, SR, hle])]
    exact hβ
  have hvxσ : ∀ β ∈ (L[SQ, SR, hle]).val, |eval T β vx| ≤ σx := fun β hβ => by
    rw [hvxβ β]
    exact (low[SQ]).abs_characterLog_le_siegelRootLogSize (L[SQ, SR, hle]) k x hβ
  let bT : intrinsicSubgroup F T :=
    ⟨map F Tm.toGrp (low[SQ]).T.toGrp (CommGroupScheme.groupHom k) x.val,
      map_intrinsicSubgroup_le F Tm (low[SQ]).T k ⟨x.val, x.property, rfl⟩⟩
  have hbM : mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x) =
      map F (low[SQ]).T.toGrp M[SQ] (low[SQ]).i bT.val :=
    (low[SQ]).map_positiveMap_eq (L[SQ, SR, hle]) k x
  have hbG : map F M[SQ] G ι[SQ] (mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x)) =
      positiveTorusMap F i bT := by
    rw [hbM, positiveTorusMap_apply, ← map_comp_apply_of_hom]
    exact congrArg (fun f => map F T.toGrp G f bT.val) ((𝓕).torus_comp Q[SQ])
  have hHA : height hi hK hρ (positiveTorusMap F i bT) = vx := by
    rw [height_positiveTorusMap_eq_intrinsic hG hi hν hK hρ SQ hK' bT, ← hbM]
  have hRx0 : 0 ≤ D₂ * σx := mul_nonneg hD₂0 (by linarith)
  have hSbound : ∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i bT))| ≤ D₂ * σx := by
    intro χ hχS
    rw [hHA]
    have h2 := hC₂b χ vx hvxmem σx (by linarith) hvxσ
    have h2' : C₂ χ ≤ D₂ := Finset.single_le_sum (fun χ _ => hC₂ χ) hχS
    exact h2.trans (mul_le_mul_of_nonneg_right h2' (by linarith))
  have hlogβ : ∀ β ∈ SR, eval T β (height hi hK hρ (positiveTorusMap F i bT)) =
      characterLog F Tm.toGrp x.val (k ≫ β) := by
    intro β _
    rw [hHA, hvxβ β]
  have hτ : ∀ β ∈ SR, Real.log ((t : ℝ≥0) : ℝ) ≤
      eval T β (height hi hK hρ (positiveTorusMap F i bT)) := by
    intro β hβ
    rw [hlogβ β hβ]
    exact (mem_weakSimpleRootChamber_iff_log F Tm (low[SQ]).T k (ML[SQ, SR, hle])
      ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν t x).mp hx β (hβtorus β ((hSRL β).mp hβ))
  have hsumβ : ∑ β ∈ SR, eval T β (height hi hK hρ (positiveTorusMap F i bT)) =
      ∑ β ∈ SR, characterLog F Tm.toGrp x.val (k ≫ β) :=
    Finset.sum_congr rfl hlogβ
  -- the chart point
  set c₀ := map F M[SQ] G ι[SQ] (mL[SQ, SR, hle] y * κ) with hc₀
  have hc₀Ω : c₀ ∈ Ω₀ := ⟨(y, κ), ⟨hy, hκ⟩, rfl⟩
  have hcΩ : c₀ * g ∈ Ω₀ * Ωg := Set.mul_mem_mul hc₀Ω hg
  let u : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range ((𝓕).iU Q[SR] ≫ (𝓕).p Q[SR])) :=
    ⟨_, (𝓕).map_intrinsicRadical_mem hle n⟩
  have hzg : map F M[SQ] G ι[SQ] ((n : AdelicGroupPoints F M[SQ]) *
        (mL[SQ, SR, hle] (pp[SQ, SR, hle] b.val) *
          mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x * y)) * κ) * g =
      (u : Points) * (map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) xb.val *
        (positiveTorusMap F i bT * (c₀ * g))) := by
    rw [hxb, ← hbG, hc₀]
    simp only [map_mul, mul_assoc]
    rfl
  rw [hzg, hfu u, hint xb]
  have hterm : ∀ j, ‖f (map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) (pts j).val *
        (positiveTorusMap F i bT * (c₀ * g)))‖ ≤
      |B| * Real.exp (r * (D₂ * σx)) *
        Real.exp (-(nn : ℝ) * ∑ β ∈ SR, characterLog F Tm.toGrp x.val (k ≫ β)) := by
    intro j
    obtain ⟨tj, vj, -, htj, -⟩ := (𝓕).exists_torus_of_positiveSplitComponent Q[SR] (pts j)
    have hcomm : map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) (pts j).val *
          (positiveTorusMap F i bT * (c₀ * g)) =
        positiveTorusMap F i bT *
          (map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) (pts j).val * (c₀ * g)) := by
      rw [htj, positiveTorusMap_apply]
      exact ((Commute.all (tj : AdelicGroupPoints F T.toGrp) bT.val).map
        (map F T.toGrp G i)).left_comm _
    rw [hcomm, ← hsumβ]
    exact (hB bT (D₂ * σx) hRx0 hSbound hτ _ (Set.mem_iUnion.mpr ⟨j, _, hcΩ, rfl⟩)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.exp_pos _).le) (Real.exp_pos _).le)
  calc ‖∑ j, f (map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) (pts j).val *
          (positiveTorusMap F i bT * (c₀ * g))) * ℓ j xb‖
      ≤ ∑ j, ‖f (map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) (pts j).val *
          (positiveTorusMap F i bT * (c₀ * g)))‖ * ‖ℓ j xb‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul _ _).le)
    _ ≤ ∑ j, |B| * Real.exp (r * (D₂ * σx)) *
          Real.exp (-(nn : ℝ) * ∑ β ∈ SR, characterLog F Tm.toGrp x.val (k ≫ β)) * ‖ℓ j xb‖ :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hterm j) (norm_nonneg _)
    _ = |B| * (∑ j, ‖ℓ j xb‖) * Real.exp (r * D₂ * σx) *
          Real.exp (-(nn : ℝ) * ∑ β ∈ SR, characterLog F Tm.toGrp x.val (k ≫ β)) := by
        rw [← Finset.mul_sum, mul_assoc r]
        ring

set_option maxHeartbeats 1600000 in
/-- **The cut-off and the exponential factor on the chart of `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`.** For a
compact set `Ω_M ⊆ M_R(𝔸)` there is `M ≥ 0` such that for every `ω ∈ 𝔞_{0,ℂ}^*` there is `E` with
`e^{Re ⟨ω, H_R(m) − H_Q(m)⟩} |τ_R^Q(H_0(m) − T)| ≤ [β(v(y(b))) ≥ −M for all β] e^E e^{∑_α s_α y_α(b)}`
at the chart points `m = n b x y κ` (`n ∈ U_{R,Q}(𝔸)`, `b` in the relative positive split
component of `R ∩ M_Q` with coroot coordinates `y(b)` and relative split vector `v(y(b))`, `x` a
positive point of the Siegel torus of `M_R`, `y ∈ Ω_M`, `κ ∈ K'`); `β` runs over the simple roots
of `M_Q` outside `M_R` and `s_α = Re ⟨ω, α̌_R − (α̌_R)_Q⟩` for the projected coroot `α̌_R`.

Proof: `H_R(m) = v(y(b)) + H_R(y κ)`, and `y κ` stays in a compact set; `τ_R^Q(H_0(m) − T) ≠ 0`
forces `β(H_R(m) − T_R) > 0` for the simple roots `β` of `M_Q` outside `M_R`. -/
theorem exists_chart_cutoff_exponent_le [IsAffine G.X.left] {SQ SR : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (hle : Q[SR] ≤ Q[SQ])
    {K' : Subgroup (AdelicGroupPoints F M[SQ])}
    (hK' : IsIwasawaCompact ((low[SQ]).p (low[SQ]).bot) K')
    {Tm : CommGroupScheme (Spec (CommRingCat.of F))} (k : Tm ⟶ (low[SQ]).T)
    (hsetupM : IsSiegelAlgebraicSetup F (ML[SQ, SR, hle]) (low[SQ]).T
      ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν Tm k)
    (Tp : V T)
    (ΩM : Set (AdelicGroupPoints F (ML[SQ, SR, hle]))) (hΩM : IsCompact ΩM) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ ω : V T →ₗ[ℝ] ℂ, ∃ E : ℝ,
      ∀ (n : N[SQ, SR, hle]) (b : B[SQ, SR, hle]) (x : intrinsicSubgroup F Tm),
      ∀ y ∈ ΩM, ∀ κ ∈ K', ∀ zM : Points,
        zM = map F M[SQ] G ι[SQ] ((n : AdelicGroupPoints F M[SQ]) *
          (mL[SQ, SR, hle] (pp[SQ, SR, hle] b.val) *
            mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x * y)) * κ) →
        Real.exp (ω (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
              (height hi hK hρ zM) -
            ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
              (height hi hK hρ zM))).re *
          ‖((ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots)
            (height hi hK hρ zM - Tp) : ℤ) : ℂ)‖ ≤
        (if ∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
              ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β then
            Real.exp E * Real.exp (∑ α, sQ[ω, SQ, SR, hle, α] *
              (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α)
          else 0) := by
  classical
  have hKs : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have : IsAffineHom M[SQ].X.hom :=
    ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive.isAffineHom
  have : IsAffineHom (ML[SQ, SR, hle]).X.hom :=
    ((low[SQ]).isCompatible (L[SQ, SR, hle])).levi.isConnectedReductive.isAffineHom
  have : Mono (low[SQ]).i.hom.hom.left := (low[SQ]).maximalSplit.isSplitSubtorus.mono
  have hI : ((L[SQ, SR, hle]).val : Set Roots) = (SR : Set Roots) := by
    change (SR : Set Roots) ∩ Δ = (SR : Set Roots)
    exact Set.inter_eq_left.mpr fun β hβ => hKs (hRQ hβ)
  have hSRL : ∀ β, β ∈ SR ↔ β ∈ (L[SQ, SR, hle]).val := fun β => by
    rw [← Finset.mem_coe, ← hI]
    exact Iff.rfl
  -- the compact set
  let cMap : AdelicGroupPoints F (ML[SQ, SR, hle]) × AdelicGroupPoints F M[SQ] → Points :=
    fun q => map F M[SQ] G ι[SQ] (mL[SQ, SR, hle] q.1 * q.2)
  have hcMap : Continuous cMap :=
    (map F M[SQ] G ι[SQ]).continuous.comp
      (((mL[SQ, SR, hle]).continuous.comp continuous_fst).mul continuous_snd)
  let Ω₀ : Set Points := cMap '' (ΩM ×ˢ (K' : Set (AdelicGroupPoints F M[SQ])))
  have hΩ₀ : IsCompact Ω₀ := (hΩM.prod hK'.isCompact).image hcMap
  -- the cutoff
  have hcont : Continuous fun c : Points => ∑ α ∈ SQ \ SR,
      |eval T α (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
        (height hi hK hρ c - Tp))| := by
    refine continuous_finsetSum _ fun α _ => ?_
    have h := continuous_linear_height hi hK hρ
      ((eval T α).comp (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)))
    have h2 : Continuous fun c : Points =>
        |((eval T α).comp (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)))
            (height hi hK hρ c) -
          ((eval T α).comp (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots))) Tp| :=
      (h.sub continuous_const).abs
    refine h2.congr fun c => ?_
    simp only [LinearMap.comp_apply, map_sub]
  obtain ⟨Mc, hMc⟩ := hΩ₀.exists_bound_of_continuousOn hcont.continuousOn
  set M₀ := max Mc 0 with hM₀
  have hM₀0 : 0 ≤ M₀ := le_max_right _ _
  refine ⟨M₀, hM₀0, fun ω => ?_⟩
  -- the exponent
  let ω' : V T →ₗ[ℝ] ℂ :=
    ω.comp (LinearMap.id - ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots))
  have hω' : ∀ v : V T, ω' v =
      ω (v - ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) v) := fun v => rfl
  have hcontE : Continuous fun c : Points =>
      (ω' (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (height hi hK hρ c))).re :=
    Complex.continuous_re.comp (continuous_complexLinear_height hi hK hρ
      (ω'.comp (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots))))
  obtain ⟨E, hE⟩ := hΩ₀.exists_bound_of_continuousOn hcontE.continuousOn
  refine ⟨E, ?_⟩
  intro n b x y hy κ hκ zM hzM
  -- the chart point
  obtain ⟨a, hz, hH⟩ := (𝓕).exists_chart_eq_torus Q[SQ] Q[SR] hle hK' k n b x y κ 1
  set c₀ := map F M[SQ] G ι[SQ] (mL[SQ, SR, hle] y * κ) with hc₀
  have hc₀Ω : c₀ ∈ Ω₀ := ⟨(y, κ), ⟨hy, hκ⟩, rfl⟩
  let u : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range ((𝓕).iU Q[SR] ≫ (𝓕).p Q[SR])) :=
    ⟨_, (𝓕).map_intrinsicRadical_mem hle n⟩
  have hzA : zM = (u : Points) * (positiveTorusMap F i a * c₀) := by
    rw [mul_one, mul_one] at hz
    exact hzM.trans (hz.trans (congrArg (fun w => (u : Points) * (w * c₀))
      (positiveTorusMap_apply (F := F) (i := i) a).symm))
  -- heights
  set vb : V T := (low[SQ]).relativeSplitVector (L[SQ, SR, hle])
    ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) with hvb
  set vx : V T := (low[SQ]).minimalHeight hK' (mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x)) with hvx
  have hHA : height hi hK hρ (positiveTorusMap F i a) = vb + vx :=
    (height_positiveTorusMap_eq_intrinsic hG hi hν hK hρ SQ hK' a).trans hH
  have hHz : height hi hK hρ zM = vb + vx + height hi hK hρ c₀ := by
    rw [hzA, height_familyRadical_mul hG hi hν hK hρ u, height_positiveTorusMap_mul hi hK hρ a c₀,
      hHA]
  have hvxmem : vx ∈ ArthurRelative.corootSubspace (low[SQ]).coroots (L[SQ, SR, hle]).val :=
    (low[SQ]).minimalHeight_positiveMap_mem (L[SQ, SR, hle]) hK' k hsetupM x
  -- the level projections of the height
  have hc' : (low[SQ]).i ≫ ι[SQ] = i := (𝓕).torus_comp Q[SQ]
  have hnest := @nestedProjectedCoroots F _ G M[SQ] _ _ T i
    (low[SQ]).i _ (low[SQ]).maximalSplit.isSplitSubtorus.mono hG hi (low[SQ]).connectedReductive
    (low[SQ]).maximalSplit ι[SQ] ν D (low[SQ]).coroots hc' hν
    (low[SQ]).generic (L[SQ, SR, hle]).val (Q[SR]).property (L[SQ, SR, hle]).property
  have hπb : ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) vb = vb := by
    rw [← hI, ← hnest.1]
    exact (low[SQ]).levelProjection_relativeSplitVector (L[SQ, SR, hle]) _
  have hπx : ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) vx = 0 := by
    rw [← hI, ← hnest.1]
    exact (low[SQ]).levelProjection_eq_zero_of_mem_corootSubspace (L[SQ, SR, hle]) hvxmem
  have hπz : ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
      (height hi hK hρ zM - Tp) = vb + ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
        (height hi hK hρ c₀ - Tp) := by
    rw [hHz, show vb + vx + height hi hK hρ c₀ - Tp = vb + vx + (height hi hK hρ c₀ - Tp) by abel,
      map_add, map_add, hπb, hπx, add_zero]
  have hπz' : ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (height hi hK hρ zM) =
      vb + ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (height hi hK hρ c₀) := by
    rw [hHz, map_add, map_add, hπb, hπx, add_zero]
  -- the right side is nonnegative
  have hRHS : 0 ≤ (if ∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
        ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β then
      Real.exp E * Real.exp (∑ α, sQ[ω, SQ, SR, hle, α] *
        (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α)
      else 0) := by
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    · exact le_rfl
  -- the case `τ = 0`
  by_cases hτ0 : ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots)
      (height hi hK hρ zM - Tp) = 0
  · rw [hτ0, Int.cast_zero, norm_zero, mul_zero]
    exact hRHS
  -- the support of `τ` bounds the roots of the relative split vector from below
  have hpos : ∀ β ∈ (SQ : Set Roots) \ (SR : Set Roots), 0 < eval T β
      (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (height hi hK hρ zM - Tp)) := by
    by_contra hcon
    apply hτ0
    rw [ArthurRelative.tau_eq hG hi D _ hKs, ite_eq_right hcon]
  have hroots := ((𝓕).intrinsicStandardRootData Q[SQ]).2.2.1
  have hyb : ∀ β ∈ simpleRelativeRoots (low[SQ]).i (low[SQ]).ν, β ∉ (L[SQ, SR, hle]).val →
      -M₀ ≤ eval T β vb := by
    intro β hβ hβL
    have h1 : β ∈ ((Q[SQ]).val : Set Roots) := (Set.ext_iff.mp hroots β).mp hβ
    have hβSQ : β ∈ SQ := h1.1
    have hβSR : β ∉ SR := fun h => hβL ((hSRL β).mp h)
    have hmem : β ∈ SQ \ SR := Finset.mem_sdiff.mpr ⟨hβSQ, hβSR⟩
    have h2 := hpos β ⟨hβSQ, hβSR⟩
    rw [hπz, map_add] at h2
    have h3 : |eval T β (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
        (height hi hK hρ c₀ - Tp))| ≤ M₀ := by
      have h4 := hMc c₀ hc₀Ω
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h4
      exact (Finset.single_le_sum (f := fun α => |eval T α (ArthurRelative.levelProjection hG hi
        ν D (SR : Set Roots) (height hi hK hρ c₀ - Tp))|) (fun _ _ => abs_nonneg _) hmem).trans
        (h4.trans (le_max_left _ _))
    obtain ⟨h3a, h3b⟩ := abs_le.mp h3
    linarith
  have hcut : ∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
      ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β := fun β => by
    have hβ := Finset.mem_filter.mp β.property
    exact hyb β.val ((mem_simpleFinset _ _).mp hβ.1) hβ.2
  rw [ite_eq_left hcut]
  -- the exponent
  have hnestQ : ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
      (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (height hi hK hρ zM)) =
      ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) (height hi hK hρ zM) :=
    levelProjection_nested hG hi D hν (Finset.coe_subset.mpr hRQ) hKs _
  have hsplit : ω' vb = ∑ α, ω' ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α •
      pc[SQ, SR, hle, α]) :=
    (congrArg ω' ((low[SQ]).relativeSplitVector_apply (L[SQ, SR, hle]) _)).trans (map_sum ω' _ _)
  have hsm : ∀ α, (ω' ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α •
      pc[SQ, SR, hle, α])).re =
      sQ[ω, SQ, SR, hle, α] *
        (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α := by
    intro α
    have h : ω' ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α •
        pc[SQ, SR, hle, α]) =
        (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α •
          ω' pc[SQ, SR, hle, α] := map_smul ω' _ _
    rw [h, Complex.real_smul, Complex.re_ofReal_mul, mul_comm]
    rfl
  have hX : (ω (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (height hi hK hρ zM) -
      ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) (height hi hK hρ zM))).re ≤
      E + ∑ α, sQ[ω, SQ, SR, hle, α] *
        (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α := by
    rw [← hnestQ, ← hω', hπz', map_add, Complex.add_re, hsplit, Complex.re_sum]
    simp only [hsm]
    have h := hE c₀ hc₀Ω
    rw [Real.norm_eq_abs] at h
    linarith [le_abs_self (ω' (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
      (height hi hK hρ c₀))).re]
  have hτ1 := ArthurRelative.norm_tau_le hG hi ν D (SR : Set Roots) (SQ : Set Roots)
    (height hi hK hρ zM - Tp)
  rw [← Real.exp_add]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le hτ1).trans (Real.exp_le_exp.mpr hX)

end Langlands.Global.ArthurTruncation
