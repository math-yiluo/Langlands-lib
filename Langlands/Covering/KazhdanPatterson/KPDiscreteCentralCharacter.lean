import Langlands.Covering.KazhdanPatterson.KPSplitCentreAutomorphicQuotient
import Langlands.Analysis.EndomorphismPowerBound
import Langlands.Representation.Unitary.SelfAdjointCommutant
import Langlands.TraceFormula.IsotypicTrace.OccurrenceHilbertSum
import Langlands.TraceFormula.IsotypicTrace.RestrictAction
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.RepresentationTheory.Irreducible

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.Topology Filter MeasureTheory Langlands.Global Langlands.QuotientIntegration
open Langlands.TraceFormula.IsotypicTrace
open NormalizedTwoCocycle.Extension (projection)
open scoped InnerProductSpace
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)

local notation "H" => Lp ℂ 2 ν
local notation "E" => D.cocycle.Extension
local notation "R" => kpL2RightAction ν hν
local notation "Z" => Subgroup.center E

/-- Central elements of the quotient subgroup act trivially by right translation. -/
theorem kpL2RightAction_central_trivial (z : Z) (hz : z.val ∈ kpAutomorphicSubgroup D σ)
    (w : H) : R z.val w = w := by
  let Δ := kpAutomorphicSubgroup D σ
  have hid : LeftCosetSpace.rightTranslate Δ z.val = id := by
    funext a
    obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Δ a
    rw [LeftCosetSpace.rightTranslate_mk, Subgroup.mem_center_iff.mp z.property x]
    exact LeftCosetSpace.mk_subgroup_mul Δ ⟨z, hz⟩ x
  change Lp.compMeasurePreserving _ (hν z.val) w = w
  unfold Δ at hid
  simp only [hid]
  exact Lp.compMeasurePreserving_id_apply w

/-- A continuous character on the full centre acting on the given subspace,
trivial on central elements of the automorphic subgroup. -/
structure KPDiscreteCentralCharacter (V : Submodule ℂ H) where
  character : Z →* ℂˣ
  continuous : letI := D.adelicTopology; Continuous character
  acts (z : Z) (w : H) (hw : w ∈ V) : R z.val w = (character z : ℂ) • w
  trivial (z : Z) (hz : z.val ∈ kpAutomorphicSubgroup D σ) : character z = 1

section Topology

variable [Finite A] [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1) [IsFiniteMeasure ν]

include hσ hOpen hπ hr hA

set_option maxHeartbeats 800000 in
/-- Continuity of the right regular orbits for any finite invariant measure. -/
theorem continuous_kpL2RightAction_orbit (w : H) :
    letI := D.adelicTopology
    Continuous fun g : E => R g w := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let G := E ⧸ kpSplitCentreLift D
  let Γ := kpSplitCentreRationalSubgroup D σ
  let : T2Space G := kpSplitCentreQuotient_t2Space D hOpen hπ hr hA
  obtain ⟨hsc, hlc⟩ := kpSplitCentreQuotient_countable_lc D hOpen hπ
  let : DiscreteTopology Γ := kpSplitCentreRational_discreteTopology D σ hσ hOpen hπ hr
  let := leftQuotient_t2Space Γ Subgroup.isClosed_of_discreteTopology
  let := leftQuotient_locallyCompactSpace Γ
  let := (leftQuotient_isOpenQuotientMap Γ).secondCountableTopology
  let e := kpSplitCentreAutomorphicHomeomorph D σ hOpen
  let X := KPAutomorphicQuotient D σ
  let : BorelSpace X := ⟨rfl⟩
  let : T2Space X := e.isEmbedding.t2Space
  let : LocallyCompactSpace X := e.isOpenEmbedding.locallyCompactSpace
  let : SecondCountableTopology X := e.isEmbedding.secondCountableTopology
  let Δ := kpAutomorphicSubgroup D σ
  let t : C(E × X, X) := ⟨fun p => LeftCosetSpace.rightTranslate Δ p.1 p.2, by
    have h := LeftCosetSpace.isOpenQuotientMap_mk Δ
    rw [← (IsOpenQuotientMap.id.prodMap h).continuous_comp_iff]
    exact h.continuous.comp (continuous_snd.mul continuous_fst)⟩
  exact (continuous_const (y := w)).compMeasurePreservingLp t.curry.continuous hν (by norm_num)

set_option maxHeartbeats 1200000 in
/-- The irreducible summand has a continuous central character trivial on the
central elements in the automorphic subgroup. -/
theorem nonempty_kpDiscreteCentralCharacter {ε : A →* ℂˣ} {V : Submodule ℂ H}
    (h : IsKPDiscreteAutomorphicRepresentation ν hν ε V) :
    Nonempty (KPDiscreteCentralCharacter hν V) := by
  let := D.adelicTopology
  have hV := h.2
  obtain ⟨w, hwV, hw⟩ := (Submodule.ne_bot_iff V).mp hV.2.1
  let : Nontrivial V := ⟨⟨⟨w, hwV⟩, 0, fun he => hw (congrArg Subtype.val he)⟩⟩
  let : CompleteSpace V := hV.1.completeSpace_coe
  let B : E →* (H →L[ℂ] H) :=
    { toFun := fun g => (kpL2RightTranslate ν hν g).toContinuousLinearMap
      map_one' := by
        ext1 v
        exact LinearMap.congr_fun (map_one R) v
      map_mul' := by
        intro g g'
        ext1 v
        exact LinearMap.congr_fun (map_mul R g g') v }
  let π := restrictAction B V hV.2.2.1
  have hinner : ∀ g (v v' : V), inner ℂ (π g v) (π g v') = inner ℂ v v' :=
    restrictAction_inner B V hV.2.2.1 fun g => (kpL2RightTranslate ν hν g).inner_map_map
  have hstar : ∀ a ∈ Set.range π, star a ∈ Set.range π := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g⁻¹, by rw [ContinuousLinearMap.star_eq_adjoint, adjoint_eq_inv π hinner]⟩
  have hirr (W : Submodule ℂ V) (hc : IsClosed (W : Set V))
      (hi : ∀ a ∈ Set.range π, ∀ v ∈ W, a v ∈ W) : W = ⊥ ∨ W = ⊤ :=
    restrictAction_irreducible B V hV.2.2.1 hV.2.2.2 W hc (fun g => hi (π g) ⟨g, rfl⟩)
  have hscalar (z : Z) : ∃ c : ℂ, ∀ v ∈ V, R z.val v = c • v := by
    obtain ⟨c, hc⟩ := Langlands.Analysis.exists_eq_scalar_of_commute_of_star_mem
      (Set.range π) hstar hirr (π z.val) (by
        rintro _ ⟨g, rfl⟩
        exact (Commute.symm (Subgroup.mem_center_iff.mp z.property g)).map π)
    refine ⟨c, fun v hv => ?_⟩
    exact congrArg (fun f : V →L[ℂ] V => (f ⟨v, hv⟩ : H)) hc
  obtain ⟨χ, hχ⟩ := Langlands.EndomorphismBound.exists_character_of_forall_eigen
    (MonoidHom.comp R (Subgroup.center E).subtype) hw (fun z => by
      obtain ⟨c, hc⟩ := hscalar z
      exact ⟨c, hc w hwV⟩)
  have hχw (z : Z) : R z.val w = (χ z : ℂ) • w := hχ z
  have hcont : Continuous χ := by
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    let ell := innerSL ℂ w
    have hell : ell w ≠ 0 := inner_self_ne_zero.mpr hw
    refine ((ell.continuous.comp ((continuous_kpL2RightAction_orbit hν hσ hOpen hπ hr hA w).comp
      continuous_subtype_val)).div_const (ell w)).congr ?_
    intro z
    change ell (R z.val w) / ell w = (χ z : ℂ)
    rw [hχw, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hell]
  refine ⟨⟨χ, hcont, ?_, ?_⟩⟩
  · intro z v hv
    obtain ⟨c, hc⟩ := hscalar z
    have hcz : c = (χ z : ℂ) := smul_left_injective ℂ hw ((hc w hwV).symm.trans (hχw z))
    exact hcz ▸ hc v hv
  · intro z hz
    apply Units.ext
    exact smul_left_injective ℂ hw ((hχw z).symm.trans
      ((kpL2RightAction_central_trivial hν z hz w).trans (one_smul ℂ w).symm))

end Topology

/-- A common irreducible local component determines every scalar action of an
inserted element, by injectivity of nonzero intertwiners. -/
theorem kpL2RightAction_scalar_eq_of_isotypic {G : Type*} [Group G] {W : Type*}
    [AddCommGroup W] [Module ℂ W] {τ : Representation ℂ G W} [τ.IsIrreducible]
    {j : G →* E} {V V' : Submodule ℂ H} (h : IsKPL2RightTranslationIsotypic ν hν τ j V)
    (h' : IsKPL2RightTranslationIsotypic ν hν τ j V') (g : G) {c c' : ℂ}
    (hc : ∀ w ∈ V, R (j g) w = c • w) (hc' : ∀ w ∈ V', R (j g) w = c' • w) : c = c' := by
  obtain ⟨T, ⟨hT, hτ⟩, hn⟩ := h.1
  obtain ⟨U, ⟨hU, hτ'⟩, hm⟩ := h'.1
  let F : τ.IntertwiningMap (MonoidHom.comp R j) := ⟨T, fun a => LinearMap.ext (hτ a)⟩
  have hinj : Function.Injective T := (Representation.IsIrreducible.injective_or_eq_zero F).resolve_right
    fun he => hn (congrArg Representation.IntertwiningMap.toLinearMap he)
  have hs (x : W) : τ g x = c • x := hinj (by rw [hτ, hc _ (hT x), map_smul])
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hm
  apply smul_left_injective ℂ (show U x ≠ 0 from hx)
  change c • U x = c' • U x
  rw [← map_smul, ← hs, hτ', hc' _ (hU x)]

end Langlands.KazhdanPatterson
