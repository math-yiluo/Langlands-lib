import Langlands.Covering.KazhdanPatterson.KPSectionOrderedSeries
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesInterpolation
import Langlands.Covering.KazhdanPatterson.KPInductionContragredient
import Langlands.Covering.KazhdanPatterson.KPSphericalAveragingIwahori
import Langlands.Covering.KazhdanPatterson.KPTameSphericalCharacter
import Langlands.Covering.KazhdanPatterson.KPTameCanonicalExtension
import Langlands.Representation.Smooth.Contragredient.FixedExtension
import Langlands.Representation.Aubert.General.RationalInductionDualityReduction

/-! # Spherical subrepresentations at oppositely ordered section parameters -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa GeneralLinear.BlockShape _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (projection)
open ValuativeRel
attribute [local instance] trivialCoefficientAction

/-- Detection of fixed vectors in a subrepresentation from a generation
property in a model of the smooth contragredient. -/
theorem fixed_of_dual_generation {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X V W : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G X} {π : Representation ℂ G V}
    {τ : Representation ℂ G W} (hρ : IsSmooth ρ) (hπ : IsSmooth π)
    (j : ρ.IntertwiningMap π) (hj : Function.Injective j) (e : (smoothContragredient π).Equiv τ)
    (J K : OpenSubgroup G) (hJ : IsCompact (J : Set G)) (hK : IsCompact (K : Set G))
    (hgen : ∀ S : Subrepresentation τ, fixedVectors τ K.toSubgroup ≤ S.toSubmodule →
      fixedVectors τ J.toSubgroup ≤ S.toSubmodule) (hx : fixedVectors ρ J.toSubgroup ≠ ⊥) :
    fixedVectors ρ K.toSubgroup ≠ ⊥ := by
  have hdual (L : OpenSubgroup G) (hL : IsCompact (L : Set G)) :
      fixedVectors (smoothContragredient ρ) L.toSubgroup ≠ ⊥ ↔ fixedVectors ρ L.toSubgroup ≠ ⊥ := by
    rw [← Submodule.nontrivial_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot,
      (smoothDualCompactFixedEquiv ρ hρ L hL).nontrivial_congr, Module.nontrivial_dual_iff]
  apply (hdual K hK).mp
  intro he
  let q := (contragredientMap j).comp e.symm.toIntertwiningMap
  have hker : fixedVectors τ K.toSubgroup ≤ q.ker.toSubmodule := by
    intro y hy
    have hq : q y ∈ fixedVectors (smoothContragredient ρ) K.toSubgroup :=
      (fixedVectorsMap q K.toSubgroup ⟨y, hy⟩).property
    rw [he] at hq
    exact (Submodule.mem_bot ℂ).mp hq
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp ((hdual J hJ).mpr hx)
  obtain ⟨z, hz⟩ := fixedVectorsMap_contragredient_surjective_of_injective hρ hπ j hj J hJ ⟨x, hx⟩
  have hzero : q (e z.val) = 0 := hgen q.ker hker (fixedVectorsEquiv e J.toSubgroup z).property
  change contragredientMap j (e.symm (e z.val)) = 0 at hzero
  rw [e.symm_apply_apply] at hzero
  exact hx0 ((congrArg Subtype.val hz).symm.trans hzero)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (P : KPPrincipalSeriesCharacter σ D ε)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hσ : ∀ t u : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

local notation "B" => singletons (m+1)
local notation "M" => leviPreimage B σ
local notation "π" => (P.principalSeries hn).obj.representation
local notation "J" => @OpenSubgroup.toSubgroup σ.Extension _ D.topology (kpLiftedUpperIwahori σ D)

namespace KPPrincipalSeriesCharacter

set_option maxHeartbeats 1300000

/-- The torus contragredient has the inverse central character. -/
theorem exists_torusDual (hn : (n : F) ≠ 0) :
    letI := D.topology
    letI := D.isTopologicalGroup
    ∃ R : KPPrincipalSeriesCharacter σ D ε.inverse,
      R.centralCharacter = P.centralCharacter⁻¹ ∧
      IsKPTorusModel D P.torusRepresentation.contragredient R := by
  let := D.topology
  let := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m+1)
  have := LocalFieldTopology.generalLinear_nonarchimedean F (m+1)
  have := D.locallyCompactSpace
  have := D.nonarchimedeanGroup
  have := LocalFieldTopology.t2Space F
  have hG := Aubert.General.compactOpenCofinal_of_isClosed (kpParabolicTriple σ D hn B).closed_M
  let τ := P.torusRepresentation.contragredient
  have hi : τ.obj.IsIrreducible := (SmoothRep.isIrreducible_contragredient_iff hG
    P.torusRepresentation.obj (P.isAdmissible_torusRepresentation hn)).mpr
      (P.isIrreducible_torusRepresentation hn)
  obtain ⟨R, ⟨e⟩⟩ := exists_kpTorusModel σ D hn τ hi
  refine ⟨R, ?_, ⟨e⟩⟩
  have : τ.obj.representation.IsIrreducible := hi
  have : Nontrivial τ.obj := CuspidalSupport.nontrivial_of_isIrreducible τ.obj.representation
  obtain ⟨ℓ, hℓ⟩ := exists_ne (0 : τ.obj)
  ext z
  have hact : τ.obj.representation z.val ℓ = ((P.centralCharacter⁻¹ z : ℂˣ) : ℂ) • ℓ := by
    change SmoothDual P.torusRepresentation.obj.representation at ℓ
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    change ℓ.val (P.torusRepresentation.obj.representation (z⁻¹).val w) =
      (P.centralCharacter⁻¹ z : ℂ) • ℓ.val w
    rw [P.torusRepresentation_apply_center, map_smul, map_inv, MonoidHom.inv_apply]
  apply smul_left_injective ℂ (e.toLinearEquiv.map_ne_zero_iff.mpr hℓ)
  change (R.centralCharacter z : ℂ) • e.toIntertwiningMap ℓ =
    (P.centralCharacter⁻¹ z : ℂ) • e.toIntertwiningMap ℓ
  rw [← R.torusRepresentation_apply_center, ← e.toIntertwiningMap.isIntertwining, hact, map_smul]

/-- Induce the identification of the torus contragredient with any model
having inverse central character. -/
def dualEquiv (hn : (n : F) ≠ 0) (Q : KPPrincipalSeriesCharacter σ D ε.inverse)
    (hc : Q.centralCharacter = P.centralCharacter⁻¹) :
    letI := D.topology
    letI := D.isTopologicalGroup
    (smoothContragredient π).Equiv (Q.principalSeries hn).obj.representation := by
  let := D.topology
  let := D.isTopologicalGroup
  have he : Nonempty (P.torusRepresentation.contragredient ≅ Q.torusRepresentation) := by
    obtain ⟨R, hR, ⟨e⟩⟩ := P.exists_torusDual hn
    obtain ⟨e'⟩ := R.nonempty_torusRepresentation_equiv hn Q (hR.trans hc.symm)
    exact ⟨ObjectProperty.isoMk _ (SmoothRep.mkIso (e.trans e'))⟩
  let f := kpNormalizedInductionContragredientIso σ D hn ε B P.torusRepresentation
    (P.isAdmissible_torusRepresentation hn)
  let g := (kpNormalizedInduction σ D hn ε.inverse B).mapIso (Classical.choice he)
  exact SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso (f ≪≫ g))

variable [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (htame : (n : 𝓀[F]) ≠ 0)

include hD hσ hH htame in
/-- Integral fixed vectors on the torus give a canonical tame realization
of the inverse central character. -/
theorem exists_canonical_inverse
    (hk : letI := D.topology
      fixedVectors P.torusRepresentation.obj.representation (kpTorusIntegralSubgroup σ D) ≠ ⊥) :
    ∃ Q : KPPrincipalSeriesCharacter σ D ε.inverse,
      Q.centralCharacter = P.centralCharacter⁻¹ ∧ Q.IsCanonicalTame σ D c := by
  let := D.topology
  have hA : ∀ a : rootsOfUnity n F, a ^ n = 1 := fun a => Subtype.ext a.property
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp hk
  have hcenter (z : Subgroup.center M) (hz : z.val.val ∈ D.lift.range) :
      P.centralCharacter⁻¹ z = 1 := by
    rw [MonoidHom.inv_apply, inv_eq_one]
    have hfix : P.torusRepresentation.obj.representation z u = u := hu ⟨z.val, hz⟩
    refine Units.ext (smul_left_injective ℂ hu0 ?_)
    exact ((P.torusRepresentation_apply_center z u).symm.trans hfix).trans (one_smul ℂ u).symm
  have hunr : IsKPUnramifiedCentralCharacter σ H c hA hσ P.centralCharacter⁻¹ := by
    intro t ht
    apply hcenter
    rw [kpTorusPowerSection_apply_coe]
    exact sectionMap_diagonalUnits_mem_range σ D hn hD (fun i => (FML.unitGroup F).pow_mem (ht i) n)
  have hnorm : IsKPNormalizedCentralCharacter σ D P.centralCharacter⁻¹ :=
    fun z _ hz => hcenter z hz
  have hmax := isMaximalCommutative_kpTameInducingSubgroup σ H c hσ hζ hH htame
  apply ExistsUnique.exists
  apply existsUnique_isCanonicalTame σ D hn H c hA hσ hmax
    (hilbertNormResiduePairing_skew hζ hH) (hilbertNormResiduePairing_radical hζ hH) hD
    ε.inverse P.centralCharacter⁻¹ _ hunr hnorm
  intro a
  exact congrArg Inv.inv (P.coefficient a)

include hD hH htame in
/-- A subrepresentation admitting an Iwahori vector is spherical when
the inducing tuple has nonincreasing norms and the torus model is unramified. -/
theorem fixed_of_antitone (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    {ϖ : Fˣ} (hϖ : IsUniformizingElement (valuation F) ϖ)
    (hk : letI := D.topology
      fixedVectors P.torusRepresentation.obj.representation (kpTorusIntegralSubgroup σ D) ≠ ⊥)
    (hord : Antitone fun i => ‖(P.sectionTuple H c hσ ϖ i : ℂ)‖) :
    letI := D.topology
    ∀ X : SmoothRep.{0,0,0} ℂ σ.Extension, X.IsSubrepresentation (P.principalSeries hn).obj →
      fixedVectors X.representation J ≠ ⊥ → fixedVectors X.representation D.lift.range ≠ ⊥ := by
  let := D.topology
  let := D.isTopologicalGroup
  intro X hsub hx
  obtain ⟨j, hj⟩ := hsub
  obtain ⟨Q, hc, hQ⟩ := P.exists_canonical_inverse hD H c hσ hζ hH htame hk
  have hmono : Monotone fun i => ‖(Q.sectionTuple H c hσ ϖ i : ℂ)‖ := by
    intro i k hik
    have ho := hord hik
    simp only [sectionTuple, hc, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv]
    exact inv_anti₀ (norm_pos_iff.mpr (P.sectionTuple H c hσ ϖ k).ne_zero) ho
  exact fixed_of_dual_generation X.isSmooth (P.principalSeries hn).obj.isSmooth
    (SmoothRep.hom j) hj (P.dualEquiv hn Q hc) (kpLiftedUpperIwahori σ D)
    (kpLiftOpenSubgroup σ D) (isCompact_kpLiftedUpperIwahori hD) (isCompact_kpLiftOpenSubgroup hD)
    (Q.contains_iwahori_of_ordered hD H c hσ hζ hn1 hH hϖ hQ hmono) hx

end KPPrincipalSeriesCharacter
end Langlands.KazhdanPatterson
