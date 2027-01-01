import Langlands.Stabilization.Ordinary.Local.FullPlaceTopology
import Langlands.Stabilization.Ordinary.Local.TorusCoordinateRegularityProof
import Langlands.Stabilization.Ordinary.Local.RegularNormTensorProof
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm

/-! # Agreement of the topologies at matching places -/

open CategoryTheory Langlands.Tate Langlands.Global Langlands.ClassFieldTheory.Local
open Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic Filter Topology
open scoped MonoidalCategory NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

open TorusNorm

universe u v

namespace FullPlace

private theorem continuous_both {p r : ℕ} [Fact p.Prime] [Fact r.Prime]
    (L : PadicField.{u} p) (L' : PadicField.{u} r)
    [TopologicalSpace L.Carrier] [TopologicalSpace L'.Carrier]
    [ContinuousAdd L.Carrier] [ContinuousAdd L'.Carrier]
    [IsModuleTopology (Padic p) L.Carrier] [IsModuleTopology (Padic r) L'.Carrier]
    (f : L.Carrier ≃+* L'.Carrier) (h : OverPadic L L' f) : Continuous f ∧ Continuous f.symm := by
  obtain ⟨hp, he⟩ := h
  subst r
  let g : L.Carrier ≃ₐ[Padic p] L'.Carrier := { f with commutes' := fun x => he x x HEq.rfl }
  let := IsModuleTopology.toContinuousSMul (Padic p) L.Carrier
  let := IsModuleTopology.toContinuousSMul (Padic p) L'.Carrier
  exact ⟨IsModuleTopology.continuous_of_linearMap g.toLinearMap,
    IsModuleTopology.continuous_of_linearMap g.symm.toLinearMap⟩

variable {F E : Type u} [Field F] [Field E] [NumberField F] [NumberField E]
  [Algebra F E] [IsGalois F E] {M D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)}
  {T : Type v} [AddCommGroup T] (P Q : FullPlace M) (t : (M ⊗ D).ρ.invariants ≃+ T)

local instance : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
local instance : Q.w.1.asIdeal.LiesOver Q.v.asIdeal := Q.w.2

private theorem continuous_character (φ : D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) :
    letI := P.characterTopology t
    Continuous (tensorCharacter P.q t φ) := by
  let := P.characterTopology t
  have h : Continuous (AddMonoidHom.pi (tensorCharacter P.q t)) := continuous_induced_dom
  exact (continuous_apply φ).comp h

private theorem topology_le (f : P.w.1.adicCompletion E ≃+* Q.w.1.adicCompletion E)
    (hf : Continuous f) (hq : ∀ x : M, Q.q.hom.hom x = unitsConjugacy f (P.q.hom.hom x)) :
    P.characterTopology t ≤ Q.characterTopology t := by
  let := P.characterTopology t
  apply continuous_id_iff_le.mp
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro φ
  change Continuous (tensorCharacter Q.q t φ)
  have he : ⇑(tensorCharacter Q.q t φ) = unitsConjugacy f ∘ tensorCharacter P.q t φ := by
    funext x
    change pairTensor Q.q φ (t.symm x).val = unitsConjugacy f (pairTensor P.q φ (t.symm x).val)
    rw [pair_contract, pair_contract]
    exact hq _
  rw [he]
  have hu : Continuous (unitsConjugacy f) :=
    Units.continuous_map (f := f.toRingHom.toMonoidHom) hf
  exact hu.comp (continuous_character P t φ)

private theorem topology_eq (h : P.Matches Q) : P.characterTopology t = Q.characterTopology t := by
  obtain ⟨e, f, hcomm, hp, _, hq⟩ := h
  let := padicAlgebra P.v
  let := padicAlgebra Q.v
  have hf : OverPadic (FiniteExtension.towerPadicField P.v P.w.1)
      (FiniteExtension.towerPadicField Q.v Q.w.1) f := by
    refine ⟨hp.1, fun x y he => ?_⟩
    exact (hcomm (algebraMap (Padic (residuePrime P.v)) (padicField P.v).Carrier x)).trans
      (congrArg (algebraMap (padicField Q.v).Carrier (Q.w.1.adicCompletion E)) (hp.2 x y he))
  let := FiniteExtension.tower_isModuleTopology P.v P.w.1
  let := FiniteExtension.tower_isModuleTopology Q.v Q.w.1
  obtain ⟨hc, hi⟩ := continuous_both (FiniteExtension.towerPadicField P.v P.w.1)
    (FiniteExtension.towerPadicField Q.v Q.w.1) f hf
  refine le_antisymm (topology_le P Q t f hc hq) (topology_le Q P t f.symm hi ?_)
  intro a
  rw [hq]
  exact ((unitsConjugacy f).symm_apply_apply (P.q.hom.hom a)).symm

private theorem accumulates (v : FinitePlace F) : NeBot (𝓝[≠] (0 : v.adicCompletion F)) := by
  have ht : Tendsto (padicMap v) (𝓝[≠] (0 : Padic (residuePrime v))) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (continuous_padicMap v).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0 : Padic (residuePrime v))}ᶜ) (a := 0))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (map_ne_zero (padicMap v)).mpr hx
  exact ht.neBot

private theorem continuous_localNorm [Fintype (E ≃ₐ[F] E)] (d : D) :
    letI := P.characterTopology t
    Continuous (P.localNorm t d) := by
  let := P.characterTopology t
  let : IsGalois (P.v.adicCompletion F) (P.w.1.adicCompletion E) :=
    isGalois_adicCompletion P.v P.w.1
  let : FiniteDimensional (P.v.adicCompletion F) (P.w.1.adicCompletion E) :=
    FiniteExtension.local_finite P.v P.w.1
  let : CharZero (P.w.1.adicCompletion E) :=
    charZero_of_injective_algebraMap (algebraMap E (P.w.1.adicCompletion E)).injective
  let := accumulates P.v
  have hd : Function.Bijective P.dec := (uniquePlaceCompletionAutEquiv P.w P.unique).symm.bijective
  have h := (regularNormTensor.{u,v,0} (P.v.adicCompletion F) (P.w.1.adicCompletion E)
    _ P.dec hd M D P.q T t).1
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro φ
  change Continuous (fun x => tensorCharacter P.q t φ (normPoint P.q t d x))
  simp only [h]
  change Continuous (monomial (fun σ => (φ (D.ρ (P.dec σ) d)).down))
  apply continuous_finsetProd
  intro σ _
  let L := FiniteExtension.towerPadicField P.v P.w.1
  have hs : OverPadic L L σ.toRingEquiv := by
    refine ⟨rfl, fun x y he => ?_⟩
    obtain rfl := eq_of_heq he
    let := padicAlgebra P.v
    exact σ.commutes (algebraMap (Padic (residuePrime P.v)) (P.v.adicCompletion F) x)
  let := FiniteExtension.tower_isModuleTopology P.v P.w.1
  have hc : Continuous σ := (continuous_both L L σ.toRingEquiv hs).1
  exact (Units.continuous_map (f := σ.toRingEquiv.toMonoidHom) hc).zpow _

end FullPlace

open FullPlace

theorem fullPlaceTopology : FullPlaceTopologyStatement.{u,v} := by
  intro F E _ _ _ _ _ _ _ M D P T _ t
  let : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
  exact ⟨isTopologicalAddGroup_induced (AddMonoidHom.pi (tensorCharacter P.q t)),
    continuous_character P t, continuous_localNorm P t, fun Q => topology_eq P Q t⟩

end Langlands.Stabilization.Ordinary.Local
