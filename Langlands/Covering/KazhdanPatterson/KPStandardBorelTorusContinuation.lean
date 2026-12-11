import Langlands.Covering.CentralCoverTorusReduction
import Langlands.Covering.KazhdanPatterson.KPCoverBorelContinuationFromKP
import Langlands.Covering.KazhdanPatterson.KPCoverBorelInducedModel
import Langlands.Covering.KazhdanPatterson.KPCoverBorelTorusWeyl
import Langlands.Covering.KazhdanPatterson.KPIntertwiningContinuationSmoothValues
import Langlands.Covering.KazhdanPatterson.KPStarUniformIntertwining

/-! # Level-uniform continuation in the standard Borel model -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3200000

universe u

open AlgebraicGeometry CategoryTheory Filter MeasureTheory NumberField Topology
open Langlands.Analysis.Meromorphic Langlands.Covering.CentralCover
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear GlobalClassFieldTheory.Reciprocity
open Langlands.NormalizedTwoCocycle.Extension (projection)
open scoped CategoryTheory.MonObj Manifold Topology

namespace Langlands.KazhdanPatterson

open KTheory

attribute [local instance] trivialCoefficientAction
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

namespace WeilHilbertSymbol

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K q)))
  (ρ : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker →* rootsOfUnity n K)
  {J : ∀ q : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : KTheory.NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)
  (hcoeff : ∀ (q : KTheory.NumberFieldPlace K) (α : TypeARoot ((m + 1) + 1))
    (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection (m + 1) K))

set_option hygiene false in
local notation "D₀" =>
  kpNumberFieldAdelicCocycleData (K := K) (n := n) (r := m + 1) hζ c hc ρ (J := J) hJ s hs
local notation "σ" => kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
local notation "hσ" => kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
local notation "p" => kpNumberFieldAdelicProjection D₀
local notation "E" => (D₀).cocycle.Extension
local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "hA" => (fun b : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (b : Kˣ)).mp b.property))

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))

local notation "rank" => (m + 1)
local notation "G" => kpLinearScheme K rank
local notation "B" => kpBorelIndex K rank
local notation "F" => family K rank
local notation "pB" => StandardParabolicFamily.p (family K rank) (kpBorelIndex K rank)
local notation "lB" => StandardParabolicFamily.l (family K rank) (kpBorelIndex K rank)
local notation "iUB" => StandardParabolicFamily.iU (family K rank) (kpBorelIndex K rank)
local notation "π" => kpCoverProjection D₀
local notation "σg" => kpCoverRationalLift D₀ σ
local notation "hK" => isIwasawaCompact_p_blockIndex K rank (BlockShape.singletons rank)
local notation "Γ" => kpStandardBorelCoverSubgroup D₀ σ hA
local notation "S" => kpRationalPowerCenterSubgroup D₀ c σ
local notation "e" => kpBorelParameterEquiv K rank
local notation "reg" => ((F).rootPresentation B).IsRegularParameter
  (kpBorelSplitComponent_isSplitTorus (K := K) (r := rank))
  (kpBorelDiagonal_isSplitTorus (K := K) (r := rank))

private local instance : LocallyOfFiniteType (G).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin rank)).smooth
  inferInstance

private local instance : IsAffine ((F).U B).X.left :=
  isAffine_left_of_isClosedSubgroup K (iUB ≫ pB) (by
    unfold IsClosedSubgroup
    infer_instance)

private local instance
    (I : StandardIndex K G (F).i (F).ν) : Mono (CommGroupScheme.groupHom ((F).f I)).hom.hom.left :=
  ((F).rootPresentation I).mono_groupHom_f

private local instance : Fintype (relativeWeylGroup (family K rank).i) :=
  let := (F).connectedReductive.finite_relativeWeylGroup (F).i (F).maximalSplit
  Fintype.ofFinite _

private local instance : MeasurableSpace (Adeles K) := borel _

local notation "op" => fun (w : W) =>
  intertwiningOperator hK hK π σg iUB lB iUB (kpStandardBorelUnipotentLift D₀ hA)
    (kpBorelLeviWeylMap K rank w) (kpBorelLeviProjection K rank) (permPoint (CommRingCat.of K) w)

variable (μA : @Measure (Adeles K) (borel (Adeles K)))

private theorem kpClosedMatrixSize_pos {N : ℕ} (hr : 2 ≤ rank)
    (rho : MatrixRepresentation G (Fin N)) (hrho : IsClosedSubgroup rho) : 0 < N := by
  by_contra hn
  have hN : N = 0 := by omega
  subst N
  let := subsingleton_adelicGroupPoints_of_isClosedSubgroup rho hrho
  let i : Fin rank := ⟨0, by omega⟩
  let j : Fin rank := ⟨1, by omega⟩
  have hji : j ≠ i := fun h => by
    have hv := congrArg Fin.val h
    exact Nat.one_ne_zero hv
  let w := Equiv.swap i j
  let f := GeneralLinearGroupPoints.adelicEquiv K rank
  have h := congrArg f (Subsingleton.elim
    (f.symm (AdelicGL.rational K rank (permGL K w))) (f.symm (AdelicGL.rational K rank 1)))
  simp only [MulEquiv.apply_symm_apply] at h
  have hx := AdelicGL.rational_injective K rank h
  have hv := congrArg (fun g : RationalGL K rank => (g : Matrix (Fin rank) (Fin rank) K) j i) hx
  simp [w, coe_permGL, permMatrix, hji] at hv

/-- In the standard Borel, the selected-place continuation gives exceptional
sets independent of the level, section, and Weyl permutation. -/
def KPStandardBorelTorusContinuationStatement : Prop :=
  letI := (D₀).adelicTopology
  letI := (D₀).adelic_isTopologicalGroup hOpen
  (∀ ε : rootsOfUnity n K →* ℂˣ, Function.Injective ε →
    KPStarSelectedEntireContinuationStatement hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε μA) →
  IsCovolumeOneAdeleHaar μA → 2 ≤ rank →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d (G).X.hom)
    (hcalc : AdelicDifferentialCommutator K G hsmooth), IsClosedSubgroup rho →
    ∀ (H : Subgroup E) (χ : H →* ℂˣ), IsCoverTorusInducingCharacter π pB lB σg H χ →
      ∃ Z : {q : Fin rank × Fin rank // q.1 < q.2} → Set ℂ,
        (∀ q, IsClosed (Z q) ∧ IsNowhereDense (Z q)) ∧
        ∀ (w : W) (H' : Subgroup E) (χ' : H' →* ℂˣ),
          IsCoverTorusInducingCharacter π pB lB σg H' χ' →
          (∀ (t : H) (t' : H'), (t' : E) = σ (permGL K w) * t * (σ (permGL K w))⁻¹ →
            χ' t' = χ t) →
          ∀ f ∈ coverCompactFiniteTorusSections hsmooth hcalc rho π Γ hK H χ,
            ∃ M : ComplexCharacterParameter K ((F).P B) → E → ℂ,
              IsCoverMeromorphicContinuationOn reg (op w f) M (e '' kpScaledPositiveRootComplement n Z) ∧
              ∀ lam ∈ e '' kpScaledPositiveRootComplement n Z,
                M lam ∈ coverSmoothTorusSections hsmooth hcalc rho π Γ hK H' χ'

theorem kpStandardBorelTorusContinuation :
    KPStandardBorelTorusContinuationStatement hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ μA := by
  classical
  let D := D₀
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  intro hSel hμ hr N d rho hsmooth hcalc hrho H χ hχ
  have hN := kpClosedMatrixSize_pos hr rho hrho
  have hSmax := kpAdelicTorusMaximalAbelian.2 K n hζ rank c hc ρ J hJ s hs hcoeff hTor
  have hPcent := kpPowerCenterPreimage_commute_of_hcoeff hζ c hc ρ hJ s hs hcoeff
  have hmodel := kpCoverBorelInducedModel D c σ hOpen hπ hA hσ rho hsmooth hcalc
    hN hrho hSmax hPcent
  obtain ⟨hH, ε, ω, l, hε, hω, hl, hχExt, _, hfinite⟩ := hmodel H χ hχ
  subst H
  obtain ⟨Z, hZ, hcont⟩ := kpStarUniformIntertwining hζ c hc ρ hJ s hs hcoeff hTor
    hOpen hπ ε μA (hSel ε hε) hμ hε hr ω l hω hl
  refine ⟨Z, hZ, fun w H' χ' hχ' hcov f hf => ?_⟩
  obtain ⟨hH', _, ω', _, _, _, _, hχ'Ext, hsmooth', _⟩ := hmodel H' χ' hχ'
  subst H'
  let ωw := kpEisensteinWeylCharacter D c σ hσ w ω
  have hωw : IsConjugateCharacter (σ (permGL K w)) ω ωw :=
    (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ w ω ωw).mpr rfl
  let χw := kpRationalPowerCenterWeylCharacter D c σ w hσ χ
  have hχw : IsConjugateCharacter (σ (permGL K w)) χ χw :=
    isConjugateCharacter_kpRationalPowerCenterWeylCharacter D c σ w hσ χ
  have hχ'Eq : χ' = χw := MonoidHom.ext fun t' => by
    let x := σ (permGL K w)
    let u : S := (S).normalizerMonoidHom (⟨x, hχw.choose⟩ : Subgroup.normalizer (S : Set E))⁻¹ t'
    have he : (u : E) = x⁻¹ * t' * x := by
      change x⁻¹ * t' * (x⁻¹)⁻¹ = _
      rw [inv_inv]
    have ht' : (t' : E) = x * u * x⁻¹ := by
      rw [he]
      group
    exact (hcov u t' ht').trans (hχw.apply_eq he).symm
  have hχExt' : IsKPRationalExtension D c σ ωw χw :=
    IsKPRationalExtension.weyl D c σ w hσ hχExt hωw
  have hω'Eq : ω' = ωw := MonoidHom.ext fun t => by
    have ht := hχ'Ext.1 t
    change χ' ⟨t, Subgroup.mem_sup_right t.property⟩ = ω' t at ht
    rw [hχ'Eq] at ht
    exact ht.symm.trans (hχExt'.1 t)
  rw [hfinite] at hf
  have hf₀ : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω ∧ IsInfiniteCompactFinite p f := by
    exact (Submodule.mem_inf.mp hf)
  obtain ⟨M, hmer, hMc⟩ := hcont w f hf₀.1 hf₀.2
  refine ⟨fun lam => M ((e).symm lam),
    kpCoverBorelContinuationFromKP D c σ hOpen hπ hA hσ w ω f hf₀.1 μA hμ M _ hmer hMc, ?_⟩
  rintro lam ⟨ν, hν, rfl⟩
  change M ((e).symm (e ν)) ∈ _
  rw [LinearEquiv.symm_apply_apply, hsmooth', hω'Eq]
  exact kpIntertwiningContinuationSmoothValues D c hOpen hπ hA σ hσ μA (by omega)
    hμ hω hl w hωw hf₀.1 hf₀.2 hMc hmer ν hν

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
