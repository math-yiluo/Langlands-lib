import Langlands.Stabilization.Local.Weighted.Expansions.Isogeny
import Langlands.Stabilization.Local.Weighted.Expansions.RationalSpaceLawsProof

/-! # Isogenies on lattice classes and almost everywhere germs -/

noncomputable section
open Filter Topology MeasureTheory Langlands.LocalField Langlands.Endoscopy.Weighted.LogGerm
open Langlands.LocalGalois

namespace Langlands.Stabilization.Local.Weighted.Expansions
namespace Isogenies

private lemma map_local {G H : Type*} [CommGroup G] [CommGroup H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]
    (f : G →* H) (hf : IsOpenEmbedding f) (μ : Measure G) (ν : Measure H)
    [μ.IsHaarMeasure] [ν.IsHaarMeasure] :
    map f (𝓝 1 ⊓ ae μ) = 𝓝 1 ⊓ ae ν := by
  have := Measure.IsHaarMeasure.comap (mH := inferInstance) ν hf
  have h : ae μ = ae (ν.comap f) := le_antisymm
    (Measure.absolutelyContinuous_isHaarMeasure μ (ν.comap f)).ae_le
    (Measure.absolutelyContinuous_isHaarMeasure (ν.comap f) μ).ae_le
  have hm : map f (ae (ν.comap f)) = ae (ν.restrict (Set.range f)) := by
    rw [← hf.measurableEmbedding.map_comap]
    ext s
    exact hf.measurableEmbedding.ae_map_iff.symm
  rw [h, Filter.map_inf hf.injective, hm, ae_restrict_eq hf.measurableEmbedding.measurableSet_range,
    hf.map_nhds_eq, map_one, ← inf_assoc]
  exact inf_eq_left.mpr (le_trans inf_le_left (le_principal_iff.mpr
    (hf.isOpen_range.mem_nhds ⟨1, map_one f⟩)))

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {I K : Type} [Fintype I] [Fintype K] {d : ℕ}

omit [Fintype K] in
private lemma local_inj (ξ : Torus F I →* Torus F K) (ψ : Torus F K →* Torus F I)
    (hd : 0 < d) (hψξ : ∀ a, ψ (ξ a) = a ^ d) :
    ∃ W ∈ 𝓝 (1 : Torus F I), Set.InjOn ξ W := by
  let := localNormedField F
  let := localNormedField_complete F
  have hpow : HasStrictDerivAt (fun x : F => x ^ d) (d : F) 1 := by
    simpa using hasStrictDerivAt_pow d (1 : F)
  have hn : (d : F) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have he := hpow.hasStrictFDerivAt_equiv hn
  let e := he.toOpenPartialHomeomorph (fun x : F => x ^ d)
  have hw : ∀ᶠ t : Torus F I in 𝓝 1, ∀ i, (t i : F) ∈ e.source := by
    refine eventually_all.mpr fun i => ?_
    exact (Units.continuous_val.comp (continuous_apply i)).continuousAt.eventually
      (e.open_source.mem_nhds he.mem_toOpenPartialHomeomorph_source)
  refine ⟨_, hw, ?_⟩
  intro x hx y hy hxy
  have h : x ^ d = y ^ d := by rw [← hψξ, ← hψξ, hxy]
  funext i
  apply Units.ext
  apply e.injOn (hx i) (hy i)
  change (x i : F) ^ d = (y i : F) ^ d
  simpa using congrArg (fun t : Torus F I => (t i : F)) h

omit [CharZero F] in
private lemma map_haar (ξ : Torus F I →* Torus F K) (hξ : Continuous ξ)
    (ho : IsOpenMap ξ) {W : Set (Torus F I)} (hw : W ∈ 𝓝 1) (hi : Set.InjOn ξ W) :
    map ξ (atOne F I) = atOne F K := by
  let := borel (Torus F I)
  have : BorelSpace (Torus F I) := ⟨rfl⟩
  let := borel (Torus F K)
  have : BorelSpace (Torus F K) := ⟨rfl⟩
  have : TotallyDisconnectedSpace Fˣ := by
    let := localNormedField F
    let := localNormedField_ultrametric F
    exact Units.isEmbedding_val₀.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  obtain ⟨V, hV, hk⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig (Torus F I)).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 W hw
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV
  have : IsTopologicalGroup V := inferInstanceAs (IsTopologicalGroup V.toSubgroup)
  have : SecondCountableTopology Fˣ := by
    let := localNormedField F
    have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
    exact Units.isEmbedding_val₀.secondCountableTopology
  let i : V →* Torus F I := V.toSubgroup.subtype
  let p : V →* Torus F K := ξ.comp i
  have ei : IsOpenEmbedding i := V.isOpen.isOpenEmbedding_subtypeVal
  have : SecondCountableTopology V := ei.isEmbedding.secondCountableTopology
  have ep : IsOpenEmbedding p := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hξ.comp ei.continuous) (fun x y h => Subtype.ext (hi (hk x.property) (hk y.property) h))
    (ho.comp ei.isOpenMap)
  have hi' : map i (𝓝 1 ⊓ ae Measure.haar) = atOne F I :=
    map_local i ei Measure.haar Measure.haar
  exact (congrArg (map ξ) hi'.symm).trans
    ((map_map).trans (map_local p ep Measure.haar Measure.haar))

omit [CharZero F] in
private lemma equiv (ξ : Torus F I →* Torus F K) (h : map ξ (atOne F I) = atOne F K)
    {W : Set (Torus F I)} (hw : W ∈ 𝓝 1) (hi : Set.InjOn ξ W) :
    ∃ e : Germ (atOne F K) ℂ ≃ₗ[ℂ] Germ (atOne F I) ℂ,
      ∀ f, e (germ F K f) = germ F I (f ∘ ξ) := by
  let g : Germ (atOne F K) ℂ →ₗ[ℂ] Germ (atOne F I) ℂ := {
    toFun := fun v => v.compTendsto ξ h.le
    map_add' := fun v w => Germ.inductionOn₂ v w fun _ _ => rfl
    map_smul' := fun _ v => Germ.inductionOn v fun _ => rfl }
  have hg : Function.Bijective g := by
    constructor
    · intro v w
      induction v, w using Germ.inductionOn₂ with
      | _ v w =>
        change germ F I (v ∘ ξ) = germ F I (w ∘ ξ) → germ F K v = germ F K w
        intro he
        apply Germ.coe_eq.mpr
        rw [← h]
        change (v ∘ ξ) =ᶠ[atOne F I] (w ∘ ξ)
        exact Germ.coe_eq.mp he
    · intro v
      refine Germ.inductionOn v fun f => ?_
      refine ⟨germ F K (f ∘ Function.invFunOn ξ W), Germ.coe_eq.mpr ?_⟩
      have hw' : W ∈ atOne F I := mem_inf_of_left hw
      filter_upwards [hw'] with t ht
      exact congrArg f (hi.leftInvOn_invFunOn ht)
  exact ⟨LinearEquiv.ofBijective g hg, fun _ => rfl⟩

end Isogenies

/-- Pullback of lattice classes and germs as in II.3.8. -/
theorem isogeny : IsogenyStatement := by
  intro F _ _ _ _ _ I K _ _ ξ ψ d hd hξ hψ hψξ hξψ
  have h₁ : map ξ (𝓝 1) = 𝓝 1 := by
    have ht : Tendsto ψ (𝓝 1) (𝓝 1) := by
      simpa using hψ.tendsto 1
    refine le_antisymm (show Tendsto ξ (𝓝 1) (𝓝 1) by simpa using hξ.tendsto 1) ?_
    have hp : map ξ (map ψ (𝓝 1)) = 𝓝 1 := by
      rw [map_map, show ξ ∘ ψ = (fun t => t ^ d) from funext hξψ]
      exact (powerChart F K d hd).1
    exact hp.ge.trans (map_mono ht)
  obtain ⟨W, hw, hi⟩ := Isogenies.local_inj ξ ψ hd hψξ
  have ho : IsOpenMap ξ := IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr h₁.ge
  have h₂ := Isogenies.map_haar ξ hξ ho hw hi
  obtain ⟨e, he⟩ := Isogenies.equiv ξ h₂ hw hi
  refine ⟨h₁, h₂, e, he, ?_⟩
  intro b B hB hcast
  have hb : Function.Injective b := by
    intro m m' hm
    have hh : (fun i => (m i : ℝ)) = (fun i => (m' i : ℝ)) :=
      hB (by rw [hcast, hcast, hm])
    funext i
    exact Int.cast_injective (congrFun hh i)
  refine ⟨Submodule.map_injective_of_injective (f := b) hb, ?_⟩
  intro S S' hS n J
  have perm (m : Fin n → K → ℤ) (hp : Permitted S' m) : Permitted S (b ∘ m) := by
    refine ⟨fun i => (hS _ (hp.1 i)).1, ?_⟩
    have h := hp.2.map' B (LinearMap.ker_eq_bot.mpr hB)
    simpa only [Function.comp_def, hcast] using h
  have lat (m : Fin n → K → ℤ) (hl : lattice m = J) : lattice (b ∘ m) = J.map b := by
    rw [← hl, lattice, lattice, Submodule.map_span, Set.range_comp]
  have hu : (U F S' n J).map e.toLinearMap ≤ U F S n (J.map b) := by
    rw [U, representatives, ← Submodule.map_comp, Submodule.map_span_le]
    rintro _ ⟨m, hp, hl, rfl⟩
    change e (germ F K (monomial m)) ∈ _
    have hm : monomial m ∘ ξ = monomial (b ∘ m) := by
      funext t
      unfold Function.comp monomial
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [(hS _ (hp.1 i)).2]
    rw [he, hm]
    exact Submodule.mem_map.mpr ⟨_, Submodule.subset_span
      ⟨b ∘ m, perm m hp, lat m hl, rfl⟩, rfl⟩
  refine ⟨?_, hu, ?_⟩
  · intro hJ
    obtain ⟨m, hp, hl⟩ := mem_classes.mp hJ
    exact mem_classes.mpr ⟨b ∘ m, perm m hp, lat m hl⟩
  intro N hN
  obtain ⟨eI, heI, hI⟩ := rationalSpaceLaws F I N hN
  obtain ⟨eK, heK, hK⟩ := rationalSpaceLaws F K N hN
  have comm : eI.toLinearMap.comp e.toLinearMap = e.toLinearMap.comp eK.toLinearMap := by
    apply LinearMap.ext
    intro g
    refine Germ.inductionOn g fun f => ?_
    change eI (e (germ F K f)) = e (eK (germ F K f))
    rw [he, heI, heK, he]
    simp only [Function.comp_def, map_pow]
  apply (Submodule.map_le_map_iff_of_injective (f := eI.toLinearMap) eI.injective _ _).mp
  rw [← Submodule.map_comp, comm, Submodule.map_comp, (hK S' n J).1, (hI S n _).1]
  exact hu

end Langlands.Stabilization.Local.Weighted.Expansions
