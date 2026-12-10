import Langlands.Covering.KazhdanPatterson.KPAdelicTorusLocalTopology
import Langlands.Covering.KazhdanPatterson.KPNumberFieldFiniteTopologies
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing

/-!
# Open splittings realizing a given cover topology

Let `π : E →* G` be a homomorphism onto a nonarchimedean topological group and `τ` a group
topology on `E` for which `π` is a local homeomorphism. Then `π` is injective on an open subgroup
`U` of `E`, its image is an open subgroup of `G`, and the inverse of `π` on `U` is a splitting
over that open subgroup. These data form `LocalSplitData π`, and the topology they define is `τ`
(`LocalSplitData.exists_topology_eq`).

For the number field cover of Kazhdan and Patterson and a finite place `v`, every topology on the
local factor at `v` of the adelic cocycle data making it a topological group with locally
homeomorphic projection is carried, by the isomorphism
`WeilHilbertSymbol.kpFinitePlaceCoverEquiv` from the local factor onto the extension of the local
cover `WeilHilbertSymbol.kpFinitePlaceLocalCocycle`, to the topology of local splitting data
(`exists_kpFinitePlaceLocalSplitData_isHomeomorph`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Function Set
open scoped _root_.Topology
open NormalizedTwoCocycle.Extension (projection)

section Generic

variable {E G : Type*} [Group E] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]

/-- **The splitting data of a given topology.** If `τ` is a group topology on `E` for which the
homomorphism `π` to the nonarchimedean group `G` is a local homeomorphism, there are local
splitting data for `π` whose topology is `τ`: the inverse of `π` on an open subgroup of `E` on
which `π` is injective. -/
theorem LocalSplitData.exists_topology_eq (π : E →* G) (τ : TopologicalSpace E)
    (hτ : @IsTopologicalGroup E τ _) (hπ : @IsLocalHomeomorph E G τ _ π) :
    ∃ D : LocalSplitData π, D.topology = τ := by
  let _ := τ
  obtain ⟨W, hWo, hW1, hWinj⟩ := hπ.isLocallyInjective (1 : E)
  obtain ⟨U, hUW⟩ := exists_openSubgroup_subset_of_isLocalHomeomorph π hπ (hWo.mem_nhds hW1)
  have hinj : InjOn π (U : Set E) := hWinj.mono hUW
  -- the image of `U` is an open subgroup of `G`
  let B : OpenSubgroup G :=
    ⟨U.toSubgroup.map π, by
      change IsOpen (π '' (U : Set E))
      exact hπ.isOpenMap _ U.isOpen⟩
  let f : U →* B := (π.comp U.toSubgroup.subtype).codRestrict B.toSubgroup
    (fun u => ⟨u.1, u.2, rfl⟩)
  have hf : Bijective f := by
    refine ⟨fun a b hab => Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab)), ?_⟩
    rintro ⟨_, y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  let e : U ≃* B := MulEquiv.ofBijective f hf
  let s : B →* E := U.toSubgroup.subtype.comp e.symm.toMonoidHom
  have hs : ∀ u : B, π (s u) = u.val := fun u => by
    have h := congrArg Subtype.val (e.apply_symm_apply u)
    exact h
  have hsU : ∀ u : B, s u ∈ U := fun u => (e.symm u).2
  -- `s` inverts `π` on `U`
  have hsπ : ∀ (y : E) (hy : y ∈ U), s ⟨π y, y, hy, rfl⟩ = y := fun y hy =>
    hinj (hsU _) hy (hs _)
  -- `s` tends to `1` at `1`
  have hscont : Tendsto s (𝓝 (1 : B)) (𝓝 (1 : E)) := by
    intro N hN
    obtain ⟨N', hN'N, hN'o, hN'1⟩ := mem_nhds_iff.mp hN
    have hopen : IsOpen (π '' ((U : Set E) ∩ N')) := hπ.isOpenMap _ (U.isOpen.inter hN'o)
    have hmem : (Subtype.val : B → G) ⁻¹' (π '' ((U : Set E) ∩ N')) ∈ 𝓝 (1 : B) :=
      (hopen.preimage continuous_subtype_val).mem_nhds ⟨1, ⟨U.one_mem, hN'1⟩, map_one π⟩
    refine Filter.mem_map.mpr (Filter.mem_of_superset hmem fun u hu => ?_)
    obtain ⟨y, ⟨hyU, hyN⟩, hyu⟩ := hu
    have h : s u = y := hinj (hsU u) hyU ((hs u).trans hyu.symm)
    exact hN'N (h ▸ hyN)
  let D : LocalSplitData π :=
    { base := B
      lift := s
      projects := hs
      conjugate_range := fun x => by
        have hc : Tendsto (fun u : B => x * s u * x⁻¹) (𝓝 (1 : B)) (𝓝 (1 : E)) := by
          have h : Tendsto (fun y : E => x * y * x⁻¹) (𝓝 1) (𝓝 (x * 1 * x⁻¹)) :=
            ((continuous_const.mul continuous_id).mul continuous_const).tendsto 1
          rw [mul_one, mul_inv_cancel] at h
          exact h.comp hscont
        refine ⟨_, hc (U.isOpen.mem_nhds U.one_mem), fun u hu => ?_⟩
        exact ⟨⟨π (x * s u * x⁻¹), _, hu, rfl⟩, hsπ _ hu⟩ }
  refine ⟨D, IsTopologicalGroup.ext D.isTopologicalGroup hτ ?_⟩
  rw [D.nhds_one_eq_map_lift]
  refine le_antisymm hscont (fun N hN => ?_)
  -- a neighbourhood for `D` contains the elements of `U` whose projection lies in its preimage
  rw [Filter.mem_map] at hN
  have hcont : ContinuousAt (fun y : U => (⟨π y, y, y.2, rfl⟩ : B)) 1 :=
    (Continuous.subtype_mk (hπ.continuous.comp continuous_subtype_val) _).continuousAt
  have hpre : (fun y : U => (⟨π y, y, y.2, rfl⟩ : B)) ⁻¹' (s ⁻¹' N) ∈ 𝓝 (1 : U) :=
    hcont.preimage_mem_nhds (by
      have h1 : (⟨π ((1 : U) : E), _, (1 : U).2, rfl⟩ : B) = 1 := Subtype.ext (map_one π)
      rw [h1]
      exact hN)
  have hU : (Subtype.val : U → E) '' ((fun y : U => (⟨π y, y, y.2, rfl⟩ : B)) ⁻¹' (s ⁻¹' N)) ∈
      𝓝 (1 : E) := by
    rw [← show ((1 : U) : E) = 1 from rfl, ← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq]
    exact image_mem_map hpre
  refine Filter.mem_of_superset hU ?_
  rintro _ ⟨y, hy, rfl⟩
  have h := hsπ y y.2
  change s _ ∈ N at hy
  rwa [h] at hy

end Generic

section FinitePlace

open IsDedekindDomain NumberField KTheory GlobalClassFieldTheory.Reciprocity

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "Φv" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

/-- **Local splitting data for the topology of the local factor.** At a finite place `v`, if the
local factor at `v` of the number field cover carries a group topology with locally homeomorphic
projection, there are local splitting data for the local cover `σ_v` whose topology makes the
isomorphism `WeilHilbertSymbol.kpFinitePlaceCoverEquiv` a homeomorphism from the local factor, with
its given topology, onto the extension of `σ_v`. -/
theorem exists_kpFinitePlaceLocalSplitData_isHomeomorph (v : HeightOneSpectrum (𝓞 K))
    [TopologicalSpace ((D₀).localCocycle (.inl v)).Extension]
    [IsTopologicalGroup ((D₀).localCocycle (.inl v)).Extension]
    (hπ : IsLocalHomeomorph (projection ((D₀).localCocycle (.inl v)))) :
    ∃ Dv : LocalSplitData (projection σv), @IsHomeomorph _ _ _ Dv.topology Φv := by
  have hNA : NonarchimedeanGroup (GeneralLinear r (HeightOneSpectrum.adicAbv K v).Completion) :=
    LocalFieldTopology.generalLinear_nonarchimedean _ r
  obtain ⟨hgrp, hloc, hhom⟩ := induced_mulEquiv_topology (Φv).symm inferInstance inferInstance
    (π₁ := projection σv) (π₂ := projection ((D₀).localCocycle (.inl v)))
    (fun x => (kpFinitePlaceCoverEquiv_symm_right hζ c hc ρ hJ s hs v x).symm) hπ
  obtain ⟨Dv, hDv⟩ := @LocalSplitData.exists_topology_eq _ _ _ _ _ hNA (projection σv) _ hgrp hloc
  refine ⟨Dv, ?_⟩
  rw [hDv]
  let _ : TopologicalSpace (σv).Extension :=
    TopologicalSpace.induced (Φv).symm inferInstance
  let h := hhom.homeomorph
  have he : ((Φv : _ → _)) = h.symm := by
    funext x
    apply (Φv).symm.injective
    rw [MulEquiv.symm_apply_apply]
    exact (h.apply_symm_apply x).symm
  rw [he]
  exact h.symm.isHomeomorph

end FinitePlace

end Langlands.KazhdanPatterson
