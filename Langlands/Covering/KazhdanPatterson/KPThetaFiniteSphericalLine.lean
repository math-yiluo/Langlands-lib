import Langlands.Covering.KazhdanPatterson.KPUnramifiedSphericalLine
import Langlands.Covering.KazhdanPatterson.KPTameCanonicalExtension
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationFinitePlace
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageJacquet
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceCenterRoots
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceIntegralComparison
import Langlands.Covering.KazhdanPatterson.KPPlaceSplitIntertwiners
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteFactorizationStatement

/-! # The fixed line for a normalized tame integral splitting -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open GroupTheory (IsMaximalCommutative)

attribute [local instance] trivialCoefficientAction

universe u

section Local

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ v : Fˣ, v ^ n = a)
  (hmax : IsMaximalCommutative (kpTameInducingSubgroup σ c))
  (hr : 0 < r) (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (Q : KPPrincipalSeriesCharacter σ D ε)

include H c hA hσ hskew hrad hmax hr hD in
/-- In the tame normalized splitting, any nonzero fixed vector spans the integral fixed space. -/
theorem eq_smul_of_fixed_normalizedIntegral :
    letI := D.topology
    ∀ w x : fixedVectors (Q.principalSeries hn).obj.representation D.lift.range,
      w ≠ 0 → ∃ a : ℂ, x = a • w := by
  let := D.topology
  intro w x hw
  let e := kpPrincipalSeriesFixedVectorsEquiv σ D hn ε hD hr Q
  let u := e w
  have hu : u.val ≠ 0 := by
    intro h
    apply hw
    apply e.injective
    exact (Subtype.ext h).trans (map_zero e).symm
  have hcenter (z : Subgroup.center (leviPreimage (singletons r) σ))
      (hz : z.val.val ∈ D.lift.range) : Q.centralCharacter z = 1 := by
    have hfix : Q.torusRepresentation.obj.representation z u.val = u.val :=
      u.property ⟨z.val, hz⟩
    refine Units.ext (smul_left_injective ℂ hu ?_)
    exact ((Q.torusRepresentation_apply_center z u.val).symm.trans hfix).trans
      (one_smul ℂ u.val).symm
  have hunr : IsKPUnramifiedCentralCharacter σ H c hA hσ Q.centralCharacter := by
    intro t ht
    apply hcenter
    rw [kpTorusPowerSection_apply_coe]
    exact sectionMap_diagonalUnits_mem_range σ D hn hD (fun i => (FML.unitGroup F).pow_mem (ht i) n)
  have hnorm : IsKPNormalizedCentralCharacter σ D Q.centralCharacter :=
    fun z _ hz => hcenter z hz
  have hcoeff : ∀ a, Q.centralCharacter
      ⟨leviCoefficientInclusion σ (singletons r) a,
        leviPreimageCoefficientInclusion_mem_center (singletons r) σ a⟩ = ε.val a :=
    fun a => Q.coefficient a
  obtain ⟨Q₀, ⟨hcent, hcan⟩, _⟩ :=
    existsUnique_isCanonicalTame σ D hn H c hA hσ hmax hskew hrad hD ε
      Q.centralCharacter hcoeff hunr hnorm
  have hd := KPPrincipalSeriesCharacter.rank_fixedVectors_principalSeries_eq_one
    σ D hn H c hA hσ hskew hr hD Q₀ Q hcan hcent.symm
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' w hw).mp
    (Module.rank_eq_one_iff_finrank_eq_one.mp hd) x
  exact ⟨a, ha.symm⟩

private theorem closedHalfCharacter_eq_of_topology_eq {G : Type u} [Group G]
    {t₁ t₂ : TopologicalSpace G} (ht : t₁ = t₂)
    {lc₁ : @LocallyCompactSpace G t₁} {lc₂ : @LocallyCompactSpace G t₂}
    {tg₁ : @IsTopologicalGroup G t₁ _} {tg₂ : @IsTopologicalGroup G t₂ _}
    {U M : Subgroup G} (h₁ : @IsClosed G t₁ U) (h₂ : @IsClosed G t₂ U)
    (hMU : M ≤ Subgroup.normalizer (U : Set G)) :
    @HaarModulus.closedHalfCharacter G _ t₁ lc₁ U tg₁ h₁ M hMU =
      @HaarModulus.closedHalfCharacter G _ t₂ lc₂ U tg₂ h₂ M hMU := by
  subst t₂
  rfl

private theorem kpBorelHalfModulus_eq_of_topology_eq
    (D' : LocalSplitData (projection σ)) (ht : D.topology = D'.topology) :
    kpBorelHalfModulus D hn = kpBorelHalfModulus D' hn := by
  unfold kpBorelHalfModulus ClosedSemidirect.Triple.halfModulus
  exact closedHalfCharacter_eq_of_topology_eq ht _ _ _

include H c hA hσ hskew hrad hmax hr in
/-- The tame fixed-space bound depends on the cover topology and the integral lift. -/
theorem eq_smul_of_fixed_normalizedIntegral_of_topology_eq
    (D' : LocalSplitData (projection σ)) (ht : D.topology = D'.topology)
    (hD' : IsKPNormalizedIntegralSplitData σ D' hn) :
    letI := D.topology
    ∀ w x : (Q.principalSeries hn).obj,
      w ≠ 0 →
      (∀ k ∈ D'.lift.range, (Q.principalSeries hn).obj.representation k w = w) →
      (∀ k ∈ D'.lift.range, (Q.principalSeries hn).obj.representation k x = x) →
      ∃ a : ℂ, x = a • w := by
  let := D.topology
  intro w x hw hwfix hxfix
  let Q' : KPPrincipalSeriesCharacter σ D' ε :=
    { subgroup := Q.subgroup
      maximal := Q.maximal
      character := Q.character
      continuous_character := by
        rw [← ht]
        exact Q.continuous_character
      coefficient := Q.coefficient }
  have hδ := kpBorelHalfModulus_eq_of_topology_eq σ D hn D' ht
  have transfer (f : (Q.principalSeries hn).obj)
      (hf : ∀ k ∈ D'.lift.range, (Q.principalSeries hn).obj.representation k f = f) :
      ∃ f' : fixedVectors (letI := D'.topology; (Q'.principalSeries hn).obj.representation)
          D'.lift.range, Q'.scalarValue hn f'.val = Q.scalarValue hn f := by
    have hright (k : σ.Extension) (hk : k ∈ D'.lift.range) (y : σ.Extension) :
        Q.scalarValue hn f (y * k) = Q.scalarValue hn f y := by
      rw [← Q.scalarValue_action hn k y, hf k hk]
    obtain ⟨f', hf'⟩ := Q'.exists_scalarValue_eq_of_rank hn (Q.scalarValue hn f)
      (fun _ hu y => Q.scalarValue_radical_mul hn f hu y)
      (fun a y => by
        rw [← hδ]
        exact Q.scalarValue_mul_of_rank hn f a y)
      (kpLiftOpenSubgroup σ D') (fun k y => hright k k.property y)
    refine ⟨⟨f', ?_⟩, hf'⟩
    intro k
    apply Q'.scalarValue_injective hn
    funext y
    refine (Q'.scalarValue_action hn k y f').trans ?_
    rw [hf']
    exact hright k k.property y
  obtain ⟨w', hw'⟩ := transfer w hwfix
  obtain ⟨x', hx'⟩ := transfer x hxfix
  have hw'ne : w' ≠ 0 := by
    intro h
    apply hw
    apply Q.scalarValue_injective hn
    funext y
    rw [← hw', h]
    exact (Q'.scalarValue_zero hn y).trans (Q.scalarValue_zero hn y).symm
  obtain ⟨a, ha⟩ := eq_smul_of_fixed_normalizedIntegral σ D' hn H c hA hσ hskew hrad hmax hr hD'
    ε Q' w' x' hw'ne
  refine ⟨a, Q.scalarValue_injective hn ?_⟩
  rw [← hx', ha]
  funext y
  change Q'.scalarValueLinear hn y (a • w'.val) = Q.scalarValueLinear hn y (a • w)
  rw [map_smul, map_smul]
  exact congrArg (a • ·) (congrFun hw' y)

end Local

private def FixedSpaceAtMostLine {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W]
    (L : Subgroup G) (τ : Representation ℂ G W) : Prop :=
  ∀ w : W, w ≠ 0 → (∀ k ∈ L, τ k w = w) →
    ∀ x : W, (∀ k ∈ L, τ k x = x) → ∃ a : ℂ, x = a • w

private theorem fixedSpaceAtMostLine_comp_of_injective {G G' V W : Type*}
    [Group G] [Group G'] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : G' →* G) {L : Subgroup G'} {M : Subgroup G} (hM : M ≤ L.map e)
    (τ : Representation ℂ G W) (π : Representation ℂ G V)
    (j : τ.IntertwiningMap π) (hj : Function.Injective j)
    (hline : ∀ w x : V, w ≠ 0 → (∀ k ∈ M, π k w = w) →
      (∀ k ∈ M, π k x = x) → ∃ a : ℂ, x = a • w) :
    FixedSpaceAtMostLine L (τ.comp e) := by
  intro w hw hwfix x hxfix
  have fixed (y : W) (hy : ∀ k ∈ L, (τ.comp e) k y = y) :
      ∀ k ∈ L.map e, π k (j y) = j y := by
    rintro _ ⟨k, hk, rfl⟩
    exact (j.isIntertwining τ π (e k) y).symm.trans (congrArg j (hy k hk))
  have hw' : j w ≠ 0 := fun h => hw (hj (h.trans (map_zero j).symm))
  obtain ⟨a, ha⟩ := hline (j w) (j x) hw'
    (fun k hk => fixed w hwfix k (hM hk)) (fun k hk => fixed x hxfix k (hM hk))
  exact ⟨a, hj (ha.trans (map_smul j a w).symm)⟩

section FinitePlaces

open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity Filter

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable {v : HeightOneSpectrum (𝓞 K)}

set_option hygiene false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
set_option hygiene false in
local notation "σᵥ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ
set_option hygiene false in
local notation "Hᵥ" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
set_option hygiene false in
local notation "hₙ" => kpFinitePlace_natCast_ne_zero v

variable {Dv : LocalSplitData (projection σᵥ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fᵥ)}
  {P Q : KPPrincipalSeriesCharacter σᵥ Dv ε}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- The fixed space of an intertwiner image under the lifted adelic level is at most a line. -/
def KPFinitePlaceImageFixedLine
    (I : KPPrincipalSeriesIntertwiner (F := Fᵥ) (r := r) (n := n) (σ := σᵥ)
      (D := Dv) (ε := ε) hₙ P Q) : Prop :=
  FixedSpaceAtMostLine ((D₀).liftedLevel (.inl v))
    (kpFinitePlaceImageRepresentation hζ c hc ρ hJ s hs v (Dv := Dv) (P := P) (Q := Q) I)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
include hcoeff in
/-- The normalized tame bound applies to intertwiner images under the transported adelic level. -/
theorem kpFinitePlaceImageFixedLine_of_tame (hr : 0 < r)
    (hv : (Sum.inl v : NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (I : KPPrincipalSeriesIntertwiner (F := Fᵥ) (r := r) (n := n) (σ := σᵥ)
      (D := Dv) (ε := ε) hₙ P Q) :
    KPFinitePlaceImageFixedLine hζ c hc ρ hJ s hs (v := v) (Dv := Dv) (P := P) (Q := Q) I := by
  let := Dv.topology
  let D' := WeilHilbertSymbol.kpFinitePlaceIntegralSplitData hζ v c hc ρ hJ s hs hv
  let e := WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
  have hD' : IsKPNormalizedIntegralSplitData σᵥ D' hₙ :=
    WeilHilbertSymbol.isKPNormalizedIntegralSplitData_kpFinitePlaceIntegralSplitData
      hζ v c hc ρ hJ s hs hv
  have hA := kpFinitePlace_rootsOfUnity_pow (n := n) v
  have ht : Dv.topology = D'.topology :=
    LocalSplitData.topology_eq_of_powerMapOpenAtOne
      (localFieldPowerMapOpenAtOne_generalLinear n hₙ r)
      (σᵥ).ker_projection_le_center ((σᵥ).ker_projection_pow n hA) Dv D'
  have hσ : ∀ t u : Fin r → Fᵥˣ,
      σᵥ (diagonalUnits t, diagonalUnits u) = torusPairing Hᵥ c t u :=
    WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v
  have hmax := isMaximalCommutative_kpTameInducingSubgroup σᵥ Hᵥ c hσ
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (Or.inr rfl)
    (natCast_residue_finitePlaceCompletion_ne_zero v hv)
  let V := (Q.principalSeries hₙ).obj
  let E := V.subrepresentation I.range
  let j := SmoothRep.hom (V.subtype I.range)
  have hj : Function.Injective j := V.subtype_injective I.range
  have hline := eq_smul_of_fixed_normalizedIntegral_of_topology_eq (F := Fᵥ) σᵥ Dv hₙ Hᵥ c hA hσ
    (kpFinitePlaceHilbertPairing_swap hζ v) (WeilHilbertSymbol.kpFinitePlaceHilbertPairing_radical hζ v)
    hmax hr ε Q D' ht hD'
  have hlevel : D'.lift.range = ((D₀).liftedLevel (.inl v)).map e.toMonoidHom :=
    WeilHilbertSymbol.kpFinitePlaceIntegralSplitData_lift_range hζ v c hc ρ hJ s hs hv
  change FixedSpaceAtMostLine ((D₀).liftedLevel (.inl v)) (E.representation.comp e.toMonoidHom)
  with_reducible_and_instances
    exact fixedSpaceAtMostLine_comp_of_injective e.toMonoidHom hlevel.le E.representation
      V.representation j hj hline

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
include hcoeff in
/-- At almost every finite place the fixed space in the image is at most a line. -/
theorem eventually_kpFinitePlaceImageFixedLine (hr : 0 < r) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∀ (Dv : LocalSplitData (projection σᵥ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n Fᵥ))
        (P Q : KPPrincipalSeriesCharacter σᵥ Dv ε)
        (I : KPPrincipalSeriesIntertwiner (F := Fᵥ) (r := r) (n := n) (σ := σᵥ)
          (D := Dv) (ε := ε) hₙ P Q),
        KPFinitePlaceImageFixedLine hζ c hc ρ hJ s hs (v := v) (Dv := Dv) (P := P) (Q := Q) I := by
  have ht : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in cofinite,
      (Sum.inl p : NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n :=
    Sum.inl_injective.tendsto_cofinite.eventually (eventually_kpNumberFieldTamePlaces (K := K) n)
  filter_upwards [ht] with v hv
  intro Dv ε P Q I
  with_reducible_and_instances
    exact kpFinitePlaceImageFixedLine_of_tame hζ c hc ρ hJ s hs hcoeff
      (v := v) (Dv := Dv) (P := P) (Q := Q) hr hv I

end FinitePlaces

end Langlands.KazhdanPatterson
