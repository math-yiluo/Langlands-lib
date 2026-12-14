import Langlands.Covering.KazhdanPatterson.KPRankTwoCartanCoefficient
import Langlands.Covering.KazhdanPatterson.KPSphericalCoverRecursion
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteSphericalLine
import Langlands.Covering.KazhdanPatterson.KPSphericalRankOne
import Langlands.Representation.Compact.CharZeroAverage

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPPrincipalSeriesCharacter

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa GeneralLinear.IwasawaCartan
open NormalizedTwoCocycle.Extension (projection inl)
open Compact.CharZero Multiplicative CoverSphericalModel
open scoped NNReal
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (P : KPPrincipalSeriesCharacter σ D ε)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hσ : ∀ t u : Fin 2 → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

local notation "ϖ" => (LocalFieldData.ofInstances F).uniformizerUnit
local notation "B" => Multiplicative (Fin 2 → ℤ)
local notation "A" => (P.principalSeries hn).obj
local notation "W" => P.torusRepresentation.obj
local notation "Tr" => kpParabolicTriple σ D hn (singletons 2)
local notation "M₀" => leviPreimage (singletons 2) σ
local notation "cp" => kpTorusPowerSection σ H 0 n hA hσ
local notation "q" => (LocalField.residueCardinality F : ℝ)

/-- The uniformizer restriction of the central power character. -/
def rankTwoPowerLattice : B →* ℂˣ :=
  (P.centralCharacter.comp (cp)).comp
    { toFun := fun b i => ϖ ^ (toAdd b) i
      map_one' := funext fun _ => zpow_zero _
      map_mul' := fun _ _ => funext fun _ => zpow_add _ _ _ }

theorem rankTwoPowerLattice_axis (i : Fin 2) :
    P.rankTwoPowerLattice H hσ hA (ofAdd (Pi.single i 1)) = P.rankTwoSphericalPair H hσ hA i := by
  change P.centralCharacter ((cp) (fun j => ϖ ^ ((Pi.single i 1 : Fin 2 → ℤ) j : ℤ))) =
    P.centralCharacter ((cp) (Pi.mulSingle i ϖ))
  congr 2
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem rankTwoPowerLattice_scalar :
    P.rankTwoPowerLattice H hσ hA (ofAdd 1) = P.rankTwoAmbientCharacter
      ⟨scalarPowerLift σ n ϖ, scalarPowerLift_mem_center σ n hA ϖ⟩ := by
  rw [P.rankTwoAmbientCharacter_power H hσ hA, MonoidHom.mul_apply]
  change _ = P.rankTwoSphericalPair H hσ hA 0 * P.rankTwoSphericalPair H hσ hA 1
  rw [← P.rankTwoPowerLattice_axis, ← P.rankTwoPowerLattice_axis, ← map_mul]
  congr 1
  apply toAdd.injective
  funext i
  fin_cases i <;> simp

private theorem compactFunctional {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (hs : IsSmooth ρ)
    (J : OpenSubgroup G) (hc : IsCompact (J : Set G)) (w : V) (hw : w ≠ 0)
    (hk : w ∈ fixedVectors ρ J.toSubgroup) :
    ∃ p : V →ₗ[ℂ] ℂ, p w ≠ 0 ∧ ∀ m : G, m ∈ J.toSubgroup → ∀ y, p (ρ m y) = p y := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℂ hw
  refine ⟨l.comp (averageMap ρ hs J hc), ?_, fun m hm y =>
    congrArg l (averageMap_apply_rho ρ hs J hc ⟨m, hm⟩ y)⟩
  exact (congrArg l (averageMap_id ρ hs J hc w hk)).trans_ne hl

private theorem eval_M {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] {S : ClosedSemidirect.Triple G} (χ : ClosedSemidirect.Character S)
    (ν : S.M →* ℂˣ) (ρ : Representation ℂ S.M V) (x : χ.SmoothFunctions ν ρ) (m : S.M) (g : G) :
    x.val.val (m.val * g) = (ν m : ℂ) • ρ m (x.val.val g) := by
  have he := χ.eval_covariance ν ρ x 1 m g
  rw [Subgroup.coe_one, one_mul, map_one, Units.val_one, one_mul] at he
  exact he

private theorem eval_U {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] {S : ClosedSemidirect.Triple G} (χ : ClosedSemidirect.Character S)
    (ν : S.M →* ℂˣ) (ρ : Representation ℂ S.M V) (x : χ.SmoothFunctions ν ρ) (u : S.U)
    (hu : χ.theta u = 1) (g : G) : x.val.val (u.val * g) = x.val.val g := by
  have he := χ.eval_covariance ν ρ x u 1 g
  rw [Subgroup.coe_one, mul_one, hu, map_one, Units.val_one, one_mul, map_one,
    Module.End.one_apply, one_smul] at he
  exact he

set_option maxHeartbeats 600000 in
private theorem torusFunctional (hD : IsKPNormalizedIntegralSplitData σ D hn) :
    letI := D.topology
    ∀ x : A, x ≠ 0 → x ∈ fixedVectors (A).representation D.lift.range →
      ∃ p : W →ₗ[ℂ] ℂ, p (x.val.val 1) ≠ 0 ∧
        ∀ m : M₀, m.val ∈ D.lift.range → ∀ w : W, p ((W).representation m w) = p w := by
  let := D.topology
  let := D.isTopologicalGroup
  intro x hx hk
  let e := kpPrincipalSeriesFixedVectorsEquiv σ D hn ε hD (by decide) P
  let w := e ⟨x, hk⟩
  have hw : w.val ≠ 0 := by
    intro h
    have he : e ⟨x, hk⟩ = e 0 := (Subtype.ext h).trans (map_zero e).symm
    exact hx (congrArg Subtype.val (e.injective he))
  let J : OpenSubgroup (M₀) :=
    { toSubgroup := kpTorusIntegralSubgroup σ D
      isOpen' := D.isOpenEmbedding_lift.isOpen_range.preimage continuous_subtype_val }
  have hc : IsCompact (J : Set (M₀)) :=
    (Tr).closed_M.isClosedEmbedding_subtypeVal.isCompact_preimage hD.compact_open.1
  exact compactFunctional (W).representation (W).isSmooth J hc w.val hw w.property

set_option maxHeartbeats 600000 in
private theorem eval_torus (x : letI := D.topology; A) (m : M₀) (g : σ.Extension) :
    letI := D.topology
    x.val.val (m.val * g) = (((kpTorusHalfModulus σ D hn m : ℝ≥0) : ℝ) : ℂ) •
      (W).representation m (x.val.val g) := by
  let := D.topology
  let := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear 2 F) := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
  let := D.locallyCompactSpace
  let χ := ClosedSemidirect.trivialRadicalCharacter (Tr)
  exact eval_M χ (Tr).halfModulus (W).representation x m g

set_option maxHeartbeats 600000 in
private theorem eval_upper (x : letI := D.topology; A) (u : upperUnipotent 2 F) (g : σ.Extension) :
    x.val.val (kpUpperUnipotentLift σ hn u * g) = x.val.val g := by
  let := D.topology
  let := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear 2 F) := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
  let := D.locallyCompactSpace
  let χ := ClosedSemidirect.trivialRadicalCharacter (Tr)
  exact eval_U χ (Tr).halfModulus (W).representation x ⟨_, kpUpperUnipotentLift_mem σ D hn u⟩ rfl g

private theorem rootProduct_two (a : Fin 2 → Fˣ) :
    upperRootProduct F 1 a = (LocalFieldData.ofInstances F).normalizedAbsUnits (a 0 / a 1) := by
  let j : {ab : Fin 2 × Fin 2 // ab.1 < ab.2 ∧ (1 : Equiv.Perm (Fin 2))⁻¹ ab.1 < ab.2} :=
    ⟨(0, 1), by decide⟩
  unfold upperRootProduct
  erw [Finset.prod_eq_single j, map_div]
  · intro i _ hi
    apply (hi _).elim
    apply Subtype.ext
    have h := i.property.1
    change i.val = ((0, 1) : Fin 2 × Fin 2)
    exact Prod.ext (show i.val.1 = 0 by omega) (show i.val.2 = 1 by omega)
  · intro hn; exact (hn (Finset.mem_univ _)).elim

include hn in
private theorem half_power (b : B) :
    (((kpTorusHalfModulus σ D hn ((cp) (uniformizerDiagonal ϖ (toAdd b))).val : ℝ≥0) : ℝ) : ℂ) =
      (Real.sqrt q : ℂ) ^ (-(n : ℤ) * CartanQuotient.degree (toAdd b)) := by
  have ho : FML.ord F (ϖ : F) = 1 := by
    rw [FML.ord_of_ne_zero F (Units.ne_zero _)]
    change ((LocalFieldData.ofInstances F).ord _ : WithTop ℤ) = 1
    rw [LocalFieldData.uniformizerUnit_val, LocalFieldData.ord_uniformizer]; rfl
  have hq : 0 < q := residueCardinality_pos
  have hd : CartanQuotient.degree (toAdd b) = toAdd b 0 - toAdd b 1 := by
    simp only [CartanQuotient.degree, Finset.sum_filter, Fin.sum_univ_two]
    simp
  let a := (uniformizerDiagonal ϖ (toAdd b)) ^ n
  have ha : a 0 / a 1 = ϖ ^ ((toAdd b 0 - toAdd b 1) * (n : ℤ)) := by
    rw [zpow_mul, zpow_natCast, zpow_sub, ← div_eq_mul_inv, div_pow]
    rfl
  rw [← Complex.ofReal_zpow, kpTorusHalfModulus_val, kpTorusModulus_eq hn _ a rfl,
    rootProduct_two, ha, Real.coe_sqrt, normalizedAbsUnits_val]
  apply congrArg Complex.ofReal
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), ← zpow_ofNat, ← zpow_mul, mul_comm _ (2 : ℤ),
    zpow_mul (Real.sqrt q), zpow_ofNat, Real.sq_sqrt hq.le, hd]
  exact (abv_uniformizer_zpow ho _).trans (by ring_nf)

private theorem eval_integral (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (x : letI := D.topology; A) (m : M₀) (hm : m.val ∈ D.lift.range) (g : σ.Extension) :
    letI := D.topology
    x.val.val (m.val * g) = (W).representation m (x.val.val g) := by
  let := D.topology
  let := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear 2 F) := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
  let := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear 2 F) := LocalFieldTopology.generalLinear_nonarchimedean F 2
  let := D.nonarchimedeanGroup
  have he := ClosedSemidirect.halfModulus_eq_one_of_mem_compactOpen (T := Tr)
    (kpLiftOpenSubgroup σ D) hD.compact_open.1 (m := m) hm
  have hf : (((kpTorusHalfModulus σ D hn m : ℝ≥0) : ℝ) : ℂ) = 1 := congrArg Units.val he
  exact (P.eval_torus x m g).trans ((congrArg (fun c : ℂ => c • (W).representation m (x.val.val g)) hf).trans
    (one_smul ℂ _))

private def evalOne : letI := D.topology; A →ₗ[ℂ] W := by
  let := D.topology
  exact { toFun := fun x => x.val.val 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private theorem evalOne_action (x : letI := D.topology; A) (g : σ.Extension) :
    letI := D.topology
    P.evalOne (hn := hn) ((A).representation g x) = x.val.val g :=
  congrArg x.val.val (one_mul g)

set_option maxHeartbeats 600000 in
private theorem eval_power (x : letI := D.topology; A) (b : B) (g : σ.Extension) :
    x.val.val (kpSphericalTorus H 0 hA hσ ϖ b * g) =
      ((P.rankTwoPowerLattice H hσ hA b : ℂ) *
        (Real.sqrt q : ℂ) ^ (-(n : ℤ) * CartanQuotient.degree (toAdd b))) • x.val.val g := by
  let := D.topology
  let a := (cp) (uniformizerDiagonal ϖ (toAdd b))
  refine (P.eval_torus x a.val g).trans ?_
  have he := P.torusRepresentation_apply_center a (x.val.val g)
  exact (congrArg (fun w : W => (((kpTorusHalfModulus σ D hn a.val : ℝ≥0) : ℝ) : ℂ) • w) he).trans
    ((smul_smul _ _ (x.val.val g)).trans (congrArg (fun c : ℂ => c • x.val.val g)
      ((mul_comm _ _).trans (congrArg (fun c : ℂ => (P.centralCharacter a : ℂ) * c)
        (half_power (D := D) (hn := hn) H hσ hA b)))))

variable [NeZero n] (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (hζ : (primitiveRoots n F).Nonempty) (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hϖ : IsUniformizingElement (ValuativeRel.valuation F) (LocalFieldData.ofInstances F).uniformizerUnit)
  (hunr : ∀ z : Subgroup.center σ.Extension, z.val ∈ D.lift.range → P.rankTwoAmbientCharacter z = 1)

local notation "M" => kpCoverSphericalModel hD hζ hn1 hA H 0 hH hσ hϖ ε P.rankTwoAmbientCharacter P.coefficient hunr

set_option maxHeartbeats 1200000 in
/-- The nonzero functional obtained by evaluation and compact integral torus averaging
has the semi-spherical transformation laws, including the normalized lattice character. -/
theorem exists_rankTwoPrincipalFunctional :
    letI := D.topology
    ∀ x : A, x ≠ 0 → x ∈ fixedVectors (A).representation D.lift.range →
      ∃ p : A →ₗ[ℂ] ℂ, p x ≠ 0 ∧
        (M).IsSemiSpherical (fun g => p ((A).representation g x)) ∧
        ∀ b g, p ((A).representation ((M).t b * g) x) =
          ((P.rankTwoPowerLattice H hσ hA * (M).latticeModulus) b : ℂ) * p ((A).representation g x) := by
  let := D.topology
  intro x hx hk
  obtain ⟨l, hl, hli⟩ := P.torusFunctional hD x hx hk
  let p := l.comp (P.evalOne (hn := hn))
  have he (g : σ.Extension) : p ((A).representation g x) = l (x.val.val g) :=
    congrArg l (P.evalOne_action x g)
  have hk' (k : Conductor.integralSubgroup (FML.ringOfIntegers F) 1) : (M).κ k ∈ D.lift.range := by
    rw [← range_kpSphericalIntegralLift hD]
    exact ⟨k, rfl⟩
  refine ⟨p, hl, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u g
    exact (he _).trans ((congrArg l (P.eval_upper x u g)).trans (he g).symm)
  · intro g k
    have h : (A).representation ((M).κ k) x = x := hk ⟨_, hk' k⟩
    rw [map_mul, Module.End.mul_apply, h]
  · intro c g
    have h := P.rankTwoAmbientCharacter_action hn c ((A).representation g x)
    rw [map_mul, Module.End.mul_apply]
    exact (congrArg p h).trans (map_smul p _ _)
  · intro d hd g
    let m : M₀ := ⟨(M).κ ⟨_, hd⟩, mem_leviPreimage_of_projection_eq_diagonalUnits
      (projection_kpSphericalIntegralLift hD ⟨_, hd⟩)⟩
    exact (he _).trans ((congrArg l (P.eval_integral hD x m (hk' _) g)).trans
      ((hli m (hk' _) _).trans (he g).symm))
  · intro b g
    let c : ℂ := ((P.rankTwoPowerLattice H hσ hA * (M).latticeModulus) b : ℂ)
    exact (he _).trans ((congrArg l (P.eval_power H hσ hA x b g)).trans
      ((map_smul l c _).trans (congrArg (fun y : ℂ => c * y) (he g).symm)))

end Langlands.KazhdanPatterson.KPPrincipalSeriesCharacter
