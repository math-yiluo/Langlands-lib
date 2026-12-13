import Langlands.Covering.KazhdanPatterson.KPRankTwoTorusDegree
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Realization of ordinary inducing parameters on the rank-two covered torus -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection sectionMap inl inl_mul_sectionMap)
open Subgroup (center)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] {n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hσ : ∀ t v : Fin 2 → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H 0 t v)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)

private def coef (σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)) :
    rootsOfUnity n F →* center (leviPreimage (singletons 2) σ) :=
  (leviCoefficientInclusion σ (singletons 2)).codRestrict _
    (leviPreimageCoefficientInclusion_mem_center _ σ)

/-- Parametrization of central lifts by a coefficient and two roots of the diagonal entries. -/
def rankTwoTorusCentralLift : rootsOfUnity n F × (Fin 2 → Fˣ) →*
    center (leviPreimage (singletons 2) σ) where
  toFun p := coef σ p.1 * kpTorusPowerSection σ H 0 n hA hσ p.2
  map_one' := by simp
  map_mul' p q := by
    let s := kpTorusPowerSection σ H 0 n hA hσ
    have he : coef σ q.1 * s p.2 = s p.2 * coef σ q.1 :=
      Subtype.ext (Subgroup.mem_center_iff.mp (s p.2).property _)
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_assoc]
    rw [← mul_assoc (coef σ q.1), he, mul_assoc]

include hskew hrad in
/-- Every central element is a coefficient times a diagonal power section. -/
theorem rankTwoTorusCentralLift_surjective :
    Function.Surjective (rankTwoTorusCentralLift H hσ hA) := by
  intro z
  have hz := (congrArg (fun S : Subgroup (leviPreimage (singletons 2) σ) => z.val ∈ S)
    (rankTwo_torus_center H hσ hskew hrad)).mp z.property
  have he (i : Fin 2) : ∃ t : Fˣ, t ^ n = torusUnits σ z.val i := hz i (Set.mem_univ _)
  choose t ht using he
  let x : σ.Extension := z.val.val
  have hx : diagonalUnits (t ^ n) = x.right :=
    ((torusUnits_eq_iff σ z.val _).mp (funext ht).symm).symm
  refine ⟨(x.left, t), Subtype.ext (Subtype.ext ?_)⟩
  change inl σ x.left * sectionMap σ (diagonalUnits (t ^ n)) = x
  rw [hx, inl_mul_sectionMap]

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (χ : Fin 2 → Fˣ →* ℂˣ)
  (hχ : ∀ i (z : rootsOfUnity n F), χ i z.val = 1)

include hχ in
private theorem descend (hs : Function.Surjective (rankTwoTorusCentralLift H hσ hA)) :
    ∃ ω : center (leviPreimage (singletons 2) σ) →* ℂˣ,
      ∀ a t, ω (rankTwoTorusCentralLift H hσ hA (a, t)) = ε.val a * (χ 0 (t 0) * χ 1 (t 1)) := by
  let f := ε.val.coprod ((χ 0).comp (Pi.evalMonoidHom (fun _ : Fin 2 => Fˣ) 0) *
    (χ 1).comp (Pi.evalMonoidHom (fun _ : Fin 2 => Fˣ) 1))
  have hk : (rankTwoTorusCentralLift H hσ hA).ker ≤ f.ker := by
    rintro ⟨a, t⟩ h
    have hx : inl σ a * sectionMap σ (diagonalUnits (t ^ n)) = 1 :=
      congrArg (fun z : center (leviPreimage (singletons 2) σ) => z.val.val) (MonoidHom.mem_ker.mp h)
    have hp := (inl_mul_sectionMap σ (⟨a, diagonalUnits (t ^ n)⟩ : σ.Extension)).symm.trans hx
    have ha : a = 1 := congrArg (fun x : σ.Extension => x.left) hp
    have ht : t ^ n = 1 := diagonalUnits_injective
      ((congrArg (projection σ) hp).trans (map_one (projection σ) |>.trans (map_one diagonalUnits).symm))
    have he (i : Fin 2) : χ i (t i) = 1 := hχ i ⟨t i, congrFun ht i⟩
    change ε.val a * (χ 0 (t 0) * χ 1 (t 1)) = 1
    rw [ha, map_one, he, he, mul_one, mul_one]
  exact ⟨(rankTwoTorusCentralLift H hσ hA).liftOfSurjective hs ⟨f, hk⟩,
    fun a t => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ (a, t)⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

include hn hskew hrad in
/-- The central parametrization is open for the locally split topology. -/
theorem rankTwoTorusCentralLift_isOpenMap :
    letI := D.topology
    IsOpenMap (rankTwoTorusCentralLift H hσ hA) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.secondCountableTopology F
  have := LocalFieldTopology.units_locallyCompactSpace F
  have : SecondCountableTopology Fˣ := Units.isEmbedding_val₀.secondCountableTopology
  have := LocalFieldTopology.generalLinear_t2Space F 2
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
  have := D.t2Space
  have := D.locallyCompactSpace
  have : LocallyCompactSpace (leviPreimage (singletons 2) σ) :=
    (kpParabolicTriple σ D hn (singletons 2)).closed_M.locallyCompactSpace
  have : LocallyCompactSpace (center (leviPreimage (singletons 2) σ)) := by
    apply IsClosed.locallyCompactSpace
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have : DiscreteTopology (rootsOfUnity n F) := inferInstance
  apply MonoidHom.isOpenMap_of_sigmaCompact _
    (rankTwoTorusCentralLift_surjective H hσ hA hskew hrad)
  have hc : Continuous (coef σ) := continuous_of_discreteTopology
  exact (hc.comp continuous_fst).mul ((continuous_kpTorusPowerSection σ H 0 hA hσ D hn).comp
    continuous_snd)

include hn hskew hrad hχ in
/-- A smooth pair trivial on `μₙ` is realized by a genuine inducing datum. -/
theorem exists_rankTwoParameter (ho : ∀ i, IsOpen ((χ i).ker : Set Fˣ)) :
    ∃ P : KPPrincipalSeriesCharacter σ D ε, P.rankTwoParameter H hσ hA = χ := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F 2
  have := D.t2Space
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have : DiscreteTopology (rootsOfUnity n F) := inferInstance
  obtain ⟨ω, hω⟩ := descend H hσ hA ε χ hχ (rankTwoTorusCentralLift_surjective H hσ hA hskew hrad)
  have hker : IsOpen (ω.ker : Set (center (leviPreimage (singletons 2) σ))) := by
    let U := ({1} : Set (rootsOfUnity n F)) ×ˢ Set.pi Set.univ (fun i : Fin 2 => ((χ i).ker : Set Fˣ))
    have hu : IsOpen U := (isOpen_discrete _).prod (isOpen_set_pi Set.finite_univ (fun i _ => ho i))
    have h1 : 1 ∈ rankTwoTorusCentralLift H hσ hA '' U :=
      ⟨1, ⟨rfl, fun i _ => (χ i).ker.one_mem⟩, map_one _⟩
    apply ω.ker.isOpen_of_mem_nhds (g := 1)
    refine Filter.mem_of_superset ((rankTwoTorusCentralLift_isOpenMap H hσ hA hskew hrad D hn U hu).mem_nhds h1) ?_
    rintro _ ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩
    have ht' (i : Fin 2) : χ i (t i) = 1 := ht i (Set.mem_univ _)
    rw [SetLike.mem_coe, MonoidHom.mem_ker, hω, show a = 1 from ha, map_one, ht', ht', mul_one, mul_one]
  let M := leviPreimage (singletons 2) σ
  have hN := isHeisenbergType_leviPreimage_singletons σ hn
  have hZ : IsOpen ((center M : Subgroup M) : Set M) := by
    have : (center M).FiniteIndex := hN.isSpecialPair.finiteIndex
    apply (center M).isOpen_of_isClosed_of_finiteIndex
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  obtain ⟨Ω, hΩ⟩ := exists_isLagrangian hN
  have hm := (GroupTheory.isMaximalCommutative_iff_centralizer_eq Ω).mpr hΩ
  obtain ⟨θ, hc, he⟩ := exists_extension_isOpen_ker hm.center_le hm.isMulCommutative hZ ω hker
  have hgen : ∀ a, θ ⟨_, hm.center_le (leviPreimageCoefficientInclusion_mem_center _ σ a)⟩ = ε.val a := by
    intro a
    refine (DFunLike.congr_fun he (coef σ a)).trans ?_
    simpa [rankTwoTorusCentralLift] using hω a 1
  let P : KPPrincipalSeriesCharacter σ D ε := ⟨Ω, hm, θ, hc, hgen⟩
  have hP : P.centralCharacter = ω := he
  refine ⟨P, funext fun i => MonoidHom.ext fun a => ?_⟩
  rw [KPPrincipalSeriesCharacter.rankTwoParameter, kpCoordinatePowerCharacter_apply, hP]
  have ht := hω 1 (Pi.mulSingle i a)
  fin_cases i <;> simpa [rankTwoTorusCentralLift] using ht

end Langlands.KazhdanPatterson
