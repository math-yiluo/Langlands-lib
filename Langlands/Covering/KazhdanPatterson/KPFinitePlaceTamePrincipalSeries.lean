import Langlands.Covering.KazhdanPatterson.KPFinitePlaceSphericalScalar
import Langlands.Covering.KazhdanPatterson.KPMaximalAbelianSphericalFactors

/-! # Restriction of adelic inducing data to a tame principal series -/
noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField IsDedekindDomain Langlands.GeneralLinear KTheory
open Langlands.Covering.GenuineAutomorphic
open GlobalClassFieldTheory.Reciprocity
open GeneralLinear.Iwasawa (diagonalUnits)
open Matrix (SpecialLinearGroup)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open scoped Classical NNReal

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {m : ℕ} (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K, Subgroup (SpecialLinearGroup (Fin (m + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (m + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (m + 1 + 1))
    (a b : (placeCompletion K v)ˣ), ρ v (typeASteinbergDefect α a b) =
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (v : HeightOneSpectrum (𝓞 K))

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "hnv" => kpFinitePlace_natCast_ne_zero (n := n) v

set_option hygiene false in
local notation "e" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "V" => (NumberFieldPlace K)

open Langlands.GroupTheory (IsMaximalCommutative)
open GeneralLinear.BlockShape (singletons)
open NormalizedTwoCocycle.Extension (inl)

set_option hygiene false in
local notation "T" => leviPreimage (singletons (m + 1)) σv

set_option hygiene false in
local notation "Tv" => kpLocalTorusPreimage D₀ (.inl v)

set_option hygiene false in
local notation "κ" => kpFinitePlaceCoefficientEquiv hζ v

set_option hygiene false in
local notation "Ω" => kpTameInducingSubgroup σv c

private theorem transport_mem_localTorus_iff {x : (σv).Extension} :
    (e).symm x ∈ Tv ↔ x ∈ T := by
  have hright := kpFinitePlaceCoverEquiv_symm_right hζ c hc ρ hJ s hs v x
  constructor
  · rintro ⟨t, ht⟩
    have heq : GroupScheme.GeneralLinear.diagonalMatrixUnits Fv t = diagonalUnits t :=
      Units.ext rfl
    have hx : projection σv x = diagonalUnits t := hright.symm.trans (ht.symm.trans heq)
    exact mem_leviPreimage_of_projection_eq_diagonalUnits hx
  · intro hx
    refine ⟨kpTorusCoordinates σv ⟨x, hx⟩, ?_⟩
    exact (Units.ext rfl : GroupScheme.GeneralLinear.diagonalMatrixUnits Fv _ =
      diagonalUnits _).trans ((diagonalUnits_kpTorusCoordinates σv ⟨x, hx⟩).trans hright.symm)

private theorem mem_of_commutes_with_localMaximalAbelian
    {H : ∀ w : V, Subgroup ((D₀).localCocycle w).Extension}
    (hH : IsKPLocalMaximalAbelianFamily D₀ H)
    {x : ((D₀).localCocycle (.inl v)).Extension} (hx : x ∈ Tv)
    (hcomm : ∀ y ∈ H (.inl v), Commute x y) : x ∈ H (.inl v) := by
  let X := insert x (H (.inl v) : Set ((D₀).localCocycle (.inl v)).Extension)
  have hpair : X.Pairwise Commute := by
    intro a ha b hb _
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact Commute.refl _
    · exact hcomm b hb
    · exact (hcomm a ha).symm
    · exact hH.2.1 (.inl v) a ha b hb
  have hle : H (.inl v) ≤ Subgroup.closure X := fun y hy =>
    Subgroup.subset_closure (Set.mem_insert_of_mem x hy)
  have htorus : Subgroup.closure X ≤ Tv := by
    apply (Subgroup.closure_le _).mpr
    rintro y (rfl | hy)
    · exact hx
    · exact hH.1 (.inl v) hy
  have hc' : IsMulCommutative (Subgroup.closure X) := Subgroup.isMulCommutative_closure hpair
  have hcentral := Subgroup.le_centralizer_iff_isMulCommutative.mpr hc'
  exact hH.2.2.1 (.inl v) _ hle htorus
    (fun a ha b hb => (Subgroup.mem_centralizer_iff.mp (hcentral ha) b hb).symm)
    (Subgroup.subset_closure (Set.mem_insert x _))

variable (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
  (Dv : LocalSplitData (projection σv)) (hDv : IsKPNormalizedIntegralSplitData σv Dv hnv)
  (hLift : ∀ k : Dv.base, Dv.lift k = e (sectionMap ((D₀).localCocycle (.inl v)) k.val))
  (H : ∀ w : V, Subgroup ((D₀).localCocycle w).Extension)
  (hH : IsKPLocalMaximalAbelianFamily D₀ H)
  (hLH : (D₀).liftedLevel (.inl v) ⊓ Tv ≤ H (.inl v))
  (ω' : kpAdelicLocalProduct D₀ H →* ℂˣ)
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
  (hgen : ∀ (a : rootsOfUnity n K) (z : kpAdelicLocalProduct D₀ H),
    z.val = inl (D₀).cocycle a → ω' z = ε a)
  (htriv : ∀ x : H (.inl v), x.val ∈ (D₀).liftedLevel (.inl v) →
    ω' (kpLocalSubgroupEmbedding D₀ H (.inl v) x) = 1)

set_option hygiene false in
local notation "εv" =>
  (⟨ε.comp (κ).symm.toMonoidHom, hε.comp (κ).symm.injective⟩ :
    FaithfulCoefficientCharacter (rootsOfUnity n Fv))

include hv hDv hLift in
private theorem transport_mem_liftedLevel {x : (σv).Extension} (hx : x ∈ Dv.lift.range) :
    (e).symm x ∈ (D₀).liftedLevel (.inl v) := by
  rw [← kpFinitePlaceCoverEquiv_map_liftedLevel hζ c hc ρ hJ s hs v hv Dv hDv hLift] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  change (e).symm (e y) ∈ _
  rwa [MulEquiv.symm_apply_apply]

set_option maxHeartbeats 650000 in
include hcoeff hH hLH hDv hLift hv in
private theorem kpFinitePlace_tameInducing_transport_mem (a : Ω) :
    (e).symm a.val.val ∈ H (.inl v) := by
  obtain ⟨z, hz, u, hu, heq⟩ := exists_mem_center_mul_torusSection σv
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c (kpFinitePlace_rootsOfUnity_pow v)
    (kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v)
    (kpFinitePlaceHilbertPairing_swap hζ v) a.property
  have hz' : (e).symm z.val ∈ H (.inl v) := by
    apply mem_of_commutes_with_localMaximalAbelian hζ c hc ρ hJ s hs v hH
      ((transport_mem_localTorus_iff hζ c hc ρ hJ s hs v).mpr z.property)
    intro b hb
    let b' : T := ⟨e b, (transport_mem_localTorus_iff hζ c hc ρ hJ s hs v).mp
      (by rw [MulEquiv.symm_apply_apply]; exact hH.1 _ hb)⟩
    have h := congrArg (fun t : T => (e).symm t.val)
      (Subgroup.mem_center_iff.mp hz b').symm
    change (e).symm z.val * b = b * (e).symm z.val
    simpa only [Subgroup.coe_mul, b', map_mul, MulEquiv.symm_apply_apply] using h
  have hu' : (e).symm (torusSection σv u).val ∈ H (.inl v) := by
    refine hLH ⟨transport_mem_liftedLevel hζ c hc ρ hJ s hs v hv Dv hDv hLift ?_,
      (transport_mem_localTorus_iff hζ c hc ρ hJ s hs v).mpr (torusSection σv u).property⟩
    exact sectionMap_diagonalUnits_mem_range σv Dv hnv hDv hu
  rw [heq, Subgroup.coe_mul, map_mul]
  exact mul_mem hz' hu'

set_option hygiene false in
local notation "hmap" =>
  kpFinitePlace_tameInducing_transport_mem hζ c hc ρ hJ s hs hcoeff v hv Dv hDv hLift H hH hLH

set_option hygiene false in
local notation "φ" =>
  ((((e).symm.toMonoidHom.comp (T).subtype).comp (Ω).subtype).codRestrict (H (.inl v)) hmap)

set_option maxHeartbeats 1100000 in
/-- The canonical tame local inducing character obtained by restricting the adelic character
along the finite-place cover equivalence and one-place insertion. -/
noncomputable def kpFinitePlaceTamePrincipalSeries : KPPrincipalSeriesCharacter σv Dv εv := by
  let ζ := primitiveRoots_finitePlaceCompletion_nonempty hζ v
  have hmax : IsMaximalCommutative Ω :=
    isMaximalCommutative_kpTameInducingSubgroup σv
      (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c
      (kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v) ζ (Or.inr rfl)
      (natCast_residue_finitePlaceCompletion_ne_zero v hv)
  let χ := (ω'.comp (kpLocalSubgroupEmbedding D₀ H (.inl v))).comp φ
  have hcont : letI := Dv.topology; Continuous χ := by
    let := Dv.topology
    have := Dv.isTopologicalGroup
    apply Weil.continuous_of_open_kernel
    let L : Subgroup Ω := (Dv.lift.range.comap (T).subtype).comap (Ω).subtype
    refine Subgroup.isOpen_mono (H₁ := L) (fun k hk => htriv (φ k) ?_) ?_
    · exact transport_mem_liftedLevel hζ c hc ρ hJ s hs v hv Dv hDv hLift hk
    · exact (hDv.compact_open.2).preimage (continuous_subtype_val.comp continuous_subtype_val)
  refine ⟨Ω, hmax, χ, hcont, ?_⟩
  intro a
  apply hgen ((κ).symm a)
  change (D₀).localEmbedding (.inl v) ((e).symm (inl σv a)) = _
  have he : (e).symm (inl σv a) = inl ((D₀).localCocycle (.inl v)) ((κ).symm a) := by
    rw [MulEquiv.symm_apply_eq, WeilHilbertSymbol.kpFinitePlaceCoverEquiv_inl,
      MulEquiv.apply_symm_apply]
  rw [he, RestrictedProductCocycleData.localEmbedding_inl]

set_option hygiene false in
local notation "P" => kpFinitePlaceTamePrincipalSeries hζ c hc ρ hJ s hs hcoeff v hv Dv hDv hLift
  H hH hLH ω' ε hε hgen htriv

/-- The restricted inducing character is trivial on the transported integral lift. -/
theorem kpFinitePlaceTamePrincipalSeries_isCanonicalTame : (P).IsCanonicalTame σv Dv c := by
  refine ⟨rfl, fun a ha => htriv (φ a) ?_⟩
  exact transport_mem_liftedLevel hζ c hc ρ hJ s hs v hv Dv hDv hLift ha

/-- The inducing subgroup maps into the chosen adelic coordinate subgroup. -/
theorem kpFinitePlaceTamePrincipalSeries_transport_mem (a : (P).subgroup) :
    (e).symm a.val.val ∈ H (.inl v) :=
  hmap a

/-- The local tame inducing character evaluates the adelic character on the inserted element. -/
theorem kpFinitePlaceTamePrincipalSeries_character (a : (P).subgroup) :
    (P).character a = ω' (kpLocalSubgroupEmbedding D₀ H (.inl v) ⟨_, hmap a⟩) := rfl

end Langlands.KazhdanPatterson
