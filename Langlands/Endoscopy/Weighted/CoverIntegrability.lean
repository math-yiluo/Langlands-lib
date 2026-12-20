import Langlands.Endoscopy.Weighted.CoverCharts

/-! # Integrability of the restricted weight on the centralizer orbit -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme MeasureTheory QuotientIntegration MulAction RationalLie ActionOrbital
open Langlands.AlgebraicGeometry.PointTopology _root_.Topology SimultaneousTransfer
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u v

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace RationalLie

section Orbit

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SigmaCompactSpace G] {V : Type v} [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
  [MulAction G V] [ContinuousSMul G V] (x : V)

/-- With the inverse action convention, the orbit map embeds the left
quotient as a closed subspace whenever the orbit is closed. -/
theorem closedOrbitEmbedding (hc : IsClosed (orbit G x)) :
    IsClosedEmbedding (orbitFunction G x id) := by
  have := hc.locallyCompactSpace
  let : ContinuousSMul G (orbit G x) :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let t : orbit G x := ⟨x, mem_orbit_self x⟩
  let f : LeftQuotient (stabilizer G x) → orbit G x :=
    fun q => ⟨orbitFunction G x id q, by
      induction q using Quotient.inductionOn with | h g => exact ⟨g⁻¹, rfl⟩⟩
  have hq := leftQuotient_isOpenQuotientMap (stabilizer G x)
  have hcont : Continuous f := hq.isQuotientMap.continuous_iff.mpr
    (show Continuous (fun g : G => g⁻¹ • t) from continuous_inv.smul continuous_const)
  have hopen : IsOpenMap f := hq.isOpenMap_iff.mpr
    ((isOpenMap_smul_of_sigmaCompact t).comp (Homeomorph.inv G).isOpenMap)
  have hinj : Function.Injective f := by
    rintro ⟨g⟩ ⟨h⟩ he
    have e : g⁻¹ • x = h⁻¹ • x := congrArg Subtype.val he
    apply Quotient.sound
    change QuotientGroup.rightRel (stabilizer G x) g h
    rw [QuotientGroup.rightRel_apply, mem_stabilizer_iff, mul_smul, e, smul_inv_smul]
  have hsurj : Function.Surjective f := by
    rintro ⟨_, g, rfl⟩
    refine ⟨Quotient.mk _ (g⁻¹), Subtype.ext ?_⟩
    change (g⁻¹)⁻¹ • x = g • x
    rw [inv_inv]
  exact hc.isClosedEmbedding_subtypeVal.comp
    ⟨(IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen).isEmbedding,
      by rw [hsurj.range_eq]; exact isClosed_univ⟩

/-- An arbitrary locally constant weight can be inserted into the orbital
integral of a compact open unit on a closed rational orbit. -/
theorem integrable_orbit_weight (hc : IsClosed (orbit G x))
    (ν : Measure (LeftQuotient (stabilizer G x))) [IsLocallyFiniteMeasure ν]
    (U : Set V) (ho : IsOpen U) (hk : IsCompact U)
    (w : LeftQuotient (stabilizer G x) → ℂ) (hw : IsLocallyConstant w) :
    Integrable (fun q => orbitFunction G x (unitTest U) q * w q) ν := by
  have he := closedOrbitEmbedding G x hc
  have ht : Continuous (unitTest U) :=
    continuous_indicator (by simp [IsClopen.frontier_eq (show IsClopen U from ⟨hk.isClosed, ho⟩)])
      continuous_const.continuousOn
  have hcomp : orbitFunction G x (unitTest U) = unitTest U ∘ orbitFunction G x id := by
    funext q
    induction q using Quotient.inductionOn with | h g => rfl
  rw [hcomp]
  apply ((ht.comp he.continuous).mul hw.continuous).integrable_of_hasCompactSupport
  refine (he.isCompact_preimage hk).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (hk.isClosed.preimage he.continuous))
  intro q hq
  by_contra h
  exact hq (by simp [unitTest, Set.indicator_of_notMem (show orbitFunction G x id q ∉ U from h)])

end Orbit

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (M : LocalFieldIntegralModel F G)

/-- Integrability with the quotient of the hyperspecial Haar measure. -/
theorem integrable_lattice_weight (hG : IsConnectedReductive G) (hM : IsReductive M.group)
    (x : Space G) (hc : IsClosed (orbit (rationalPoints G) x))
    (m : OrbitMeasure (groupHaar M) (stabilizer (rationalPoints G) x))
    (w : LeftQuotient (stabilizer (rationalPoints G) x) → ℂ) (hw : IsLocallyConstant w) :
    Integrable (fun q => orbitFunction (rationalPoints G) x (unitTest (lattice M)) q * w q) m.ν := by
  have hm := M.isSmooth_of_reductive_localField hG (hM.isConnectedReductive_algebraMap _)
  obtain ⟨hk, ho⟩ := UnipotentHaar.isCompact_isOpen_lattice M hm
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  obtain ⟨d, b, _⟩ := UnipotentHaar.exists_basis_lattice M hm
  let e : Space G ≃ₜ (Fin d → F) :=
    { b.equivFun.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap }
  have : T2Space (Space G) := e.isEmbedding.t2Space
  have : LocallyCompactSpace (Space G) := e.isOpenEmbedding.locallyCompactSpace
  have := adjoint_continuous G
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have : SecondCountableTopology (rationalPoints G) := rationalPoint_secondCountableTopology F G
  have := leftQuotient_locallyCompactSpace (stabilizer (rationalPoints G) x)
  have := m.compat.regular
  exact integrable_orbit_weight _ x hc m.ν _ ho hk w hw

/-- Regularity and a maximal torus representing the full Lie element centralizer. -/
def RegularTorus (x : Space G) : Prop :=
  lieDiscriminant F x ≠ 0 ∧
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (t : S.toGrp ⟶ G),
      IsMaximalTorus t ∧ (Lie.elementCentralizer G x.toMul).IsRepresentedBy t

/-- The closed orbit criterion suffices for each representative of this kind. -/
theorem RegularTorus.integrable [CharZero F] (hG : IsConnectedReductive G)
    (hM : IsReductive M.group) (hc : ToralOrbitClosedStatement.{u})
    {x : Space G} (hx : RegularTorus x)
    (m : OrbitMeasure (groupHaar M) (stabilizer (rationalPoints G) x))
    (w : LeftQuotient (stabilizer (rationalPoints G) x) → ℂ) (hw : IsLocallyConstant w) :
    Integrable (fun q => orbitFunction (rationalPoints G) x (unitTest (lattice M)) q * w q) m.ν := by
  obtain ⟨hreg, S, t, ht, he⟩ := hx
  exact integrable_lattice_weight M hG hM x (hc G hG x hreg S t ht he) m w hw

end RationalLie

/-- The character and height weight stay constant on right cosets of the
inverse image of the twisted hyperspecial level. -/
theorem locallyConstant_restrictedWeight {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {D : Type v} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    (j : D →* G) (hj : Continuous j) {S : Subgroup G} {T : Subgroup D} (hS : S = T.map j)
    (ω : G →* ℂˣ) (hω : ∀ s : S, ω s = 1)
    (v : G → ℂ) (hv : ∀ s : S, ∀ g, v (s.val * g) = v g)
    (K : Subgroup G) (hK : IsOpen (K : Set G)) (hωK : ∀ a ∈ K, ω a = 1)
    (hvK : ∀ g, ∀ a ∈ K, v (g * a) = v g) :
    IsLocallyConstant (restrictedWeight j hS ω hω v hv) := by
  apply locallyConstant_of_open_right _ (K := K.comap j) (hK.preimage hj)
  intro g a ha
  change (ω (j (g * a)) : ℂ) * v (j (g * a)) = (ω (j g) : ℂ) * v (j g)
  rw [map_mul, map_mul, hωK _ ha, mul_one, hvK _ _ ha]

end Langlands.Endoscopy.Weighted
