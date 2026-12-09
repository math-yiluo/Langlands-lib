import Langlands.Covering.KazhdanPatterson.KPNumberFieldCoverTopologyStatement
import Langlands.Covering.KazhdanPatterson.KPOpenIntegralSplitting
import Langlands.Covering.KazhdanPatterson.SplittingGerms

/-! # Cover topologies at the finite places of a number field -/

noncomputable section

namespace Langlands.KazhdanPatterson

open IsDedekindDomain NumberField KTheory _root_.Topology
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

section Transport

variable {E₁ E₂ G : Type*} [Group E₁] [Group E₂] [TopologicalSpace G]

/-- The topology induced along a group isomorphism from a group topology with locally
homeomorphic projection is a group topology with locally homeomorphic projection, and the
isomorphism is a homeomorphism. -/
theorem induced_mulEquiv_topology (e : E₁ ≃* E₂) (t : TopologicalSpace E₂)
    (ht : @IsTopologicalGroup E₂ t _) {π₁ : E₁ → G} {π₂ : E₂ → G} (hπ : ∀ x, π₁ x = π₂ (e x))
    (hl : @IsLocalHomeomorph E₂ G t _ π₂) :
    @IsTopologicalGroup E₁ (t.induced e) _ ∧ @IsLocalHomeomorph E₁ G (t.induced e) _ π₁ ∧
      @IsHomeomorph E₁ E₂ (t.induced e) t e := by
  let _ := t
  let _ : TopologicalSpace E₁ := t.induced e
  have hind : Topology.IsInducing (e : E₁ → E₂) := ⟨rfl⟩
  let h : E₁ ≃ₜ E₂ := e.toEquiv.toHomeomorphOfIsInducing hind
  refine ⟨hind.isTopologicalGroup e, ?_, h.isHomeomorph⟩
  have hc : π₁ = π₂ ∘ h := funext hπ
  rw [hc]
  exact hl.comp h.isLocalHomeomorph

end Transport

namespace WeilHilbertSymbol

section FinitePlace

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)

variable {r : ℕ} (c : ℤ)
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
  (hcoeff : ∀ (w : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1))
    (a b : (placeCompletion K w)ˣ),
    ρ w (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ w a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

/-- Powers of elements near the identity of `GL_r` of a completion at a finite place fill a
neighborhood of the identity. -/
theorem kpFinitePlace_powerMapOpenAtOne (w : HeightOneSpectrum (𝓞 K)) :
    PowerMapOpenAtOne (GeneralLinear r (HeightOneSpectrum.adicAbv K w).Completion) n :=
  localFieldPowerMapOpenAtOne_generalLinear n (kpFinitePlace_natCast_ne_zero w) r

omit [NeZero n] in
/-- At a finite place in `kpNumberFieldTamePlaces`, the level of the adelic data is the integral
general linear group. -/
theorem integralSubgroup_le_adelicTameLinearLevel (w : HeightOneSpectrum (𝓞 K))
    (hw : (.inl w : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    GeneralLinearGroup.integralSubgroup (Fin r) (kpNumberFieldIntegralRings (.inl w)) ≤
      adelicTameLinearLevel kpNumberFieldIntegralRings (kpNumberFieldTamePlaces (K := K) n) r
        (.inl w) := by
  simp [adelicTameLinearLevel, hw]

/-- At a finite place in `kpNumberFieldTamePlaces`, the level lift of the adelic data carried to
the local cover `kpFinitePlaceLocalCocycle` by `kpFinitePlaceCoverEquiv` is local splitting data
over the integral general linear group. -/
def kpFiniteTameSplitData (w : HeightOneSpectrum (𝓞 K))
    (hw : (.inl w : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    LocalSplitData (projection (kpFinitePlaceLocalCocycle hζ w c hc ρ)) :=
  LocalSplitData.ofPowerMapOpenAtOne (kpFinitePlace_powerMapOpenAtOne w)
    (kpFinitePlaceLocalCocycle hζ w c hc ρ).ker_projection_le_center
    ((kpFinitePlaceLocalCocycle hζ w c hc ρ).ker_projection_pow n
      (kpFinitePlace_rootsOfUnity_pow w))
    (GeneralLinearGroup.integralOpenSubgroup (Fin r) (kpNumberFieldIntegralRings (.inl w))
      (isOpen_kpNumberFieldIntegralRings (.inl w)))
    ((kpFinitePlaceCoverEquiv hζ w c hc ρ hJ s hs).toMonoidHom.comp
      (((D₀).levelLift (.inl w)).comp
        (Subgroup.inclusion (integralSubgroup_le_adelicTameLinearLevel w hw))))
    (fun _ => (kpFinitePlaceCoverEquiv_right hζ w c hc ρ hJ s hs _).trans rfl)

include hcoeff in
/-- Local splitting data for the local cover at every finite place: the given data `Dv` at `v`,
the transported level lift at the other places of `kpNumberFieldTamePlaces`, and an open integral
splitting (`exists_integral_localSplitData`) at the remaining places. -/
def kpFiniteSplitData (v : HeightOneSpectrum (𝓞 K))
    (Dv : LocalSplitData (projection (kpFinitePlaceLocalCocycle hζ v c hc ρ)))
    (w : HeightOneSpectrum (𝓞 K)) :
    LocalSplitData (projection (kpFinitePlaceLocalCocycle hζ w c hc ρ)) := by
  classical
  by_cases h : w = v
  · subst h
    exact Dv
  · by_cases hw : (.inl w : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n
    · exact kpFiniteTameSplitData hζ c hc ρ hJ s hs w hw
    · exact Classical.choose (exists_integral_localSplitData (kpFinitePlace_natCast_ne_zero w)
        (kpFinitePlaceHilbertPairing hζ w) c (hc (.inl w)) (kpFinitePlaceKernelCharacter hζ w ρ)
        (kpFinitePlaceKernelCharacter_defect hζ w ρ hcoeff)
        (kpFinitePlace_rootsOfUnity_pow w))

theorem kpFiniteSplitData_self (v : HeightOneSpectrum (𝓞 K))
    (Dv : LocalSplitData (projection (kpFinitePlaceLocalCocycle hζ v c hc ρ))) :
    kpFiniteSplitData hζ c hc ρ hJ s hs hcoeff v Dv v = Dv := by
  simp [kpFiniteSplitData]

theorem kpFiniteSplitData_of_tame (v : HeightOneSpectrum (𝓞 K))
    (Dv : LocalSplitData (projection (kpFinitePlaceLocalCocycle hζ v c hc ρ)))
    (w : HeightOneSpectrum (𝓞 K)) (hwv : w ≠ v)
    (hw : (.inl w : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    kpFiniteSplitData hζ c hc ρ hJ s hs hcoeff v Dv w = kpFiniteTameSplitData hζ c hc ρ hJ s hs w hw := by
  simp [kpFiniteSplitData, hwv, hw]

/-- The topology on the factor of the adelic cocycle data at a finite place, induced through
`kpFinitePlaceCoverEquiv` from the topology of `kpFiniteSplitData`. -/
@[instance_reducible]
def kpFiniteTopology (v : HeightOneSpectrum (𝓞 K))
    (Dv : LocalSplitData (projection (kpFinitePlaceLocalCocycle hζ v c hc ρ)))
    (w : HeightOneSpectrum (𝓞 K)) :
    TopologicalSpace ((D₀).localCocycle (.inl w)).Extension :=
  (kpFiniteSplitData hζ c hc ρ hJ s hs hcoeff v Dv w).topology.induced
    (kpFinitePlaceCoverEquiv hζ w c hc ρ hJ s hs)

theorem kpFiniteTopology_properties (v : HeightOneSpectrum (𝓞 K))
    (Dv : LocalSplitData (projection (kpFinitePlaceLocalCocycle hζ v c hc ρ)))
    (w : HeightOneSpectrum (𝓞 K)) :
    @IsTopologicalGroup _ (kpFiniteTopology hζ c hc ρ hJ s hs hcoeff v Dv w) _ ∧
      @IsLocalHomeomorph _ _ (kpFiniteTopology hζ c hc ρ hJ s hs hcoeff v Dv w) _
        (projection ((D₀).localCocycle (.inl w))) ∧
      @IsHomeomorph _ _ (kpFiniteTopology hζ c hc ρ hJ s hs hcoeff v Dv w)
        (kpFiniteSplitData hζ c hc ρ hJ s hs hcoeff v Dv w).topology
        (kpFinitePlaceCoverEquiv hζ w c hc ρ hJ s hs) :=
  induced_mulEquiv_topology _ _ (kpFiniteSplitData hζ c hc ρ hJ s hs hcoeff v Dv w).isTopologicalGroup
    (fun x => (kpFinitePlaceCoverEquiv_right hζ w c hc ρ hJ s hs x).symm)
    (kpFiniteSplitData hζ c hc ρ hJ s hs hcoeff v Dv w).isLocalHomeomorph_projection

theorem kpFiniteTopology_isHomeomorph (v : HeightOneSpectrum (𝓞 K))
    (Dv : LocalSplitData (projection (kpFinitePlaceLocalCocycle hζ v c hc ρ))) :
    @IsHomeomorph _ _ (kpFiniteTopology hζ c hc ρ hJ s hs hcoeff v Dv v) Dv.topology
      (kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs) := by
  have h := (kpFiniteTopology_properties hζ c hc ρ hJ s hs hcoeff v Dv v).2.2
  rwa [kpFiniteSplitData_self] at h

theorem kpFiniteTopology_isOpen_liftedLevel (v : HeightOneSpectrum (𝓞 K))
    (Dv : LocalSplitData (projection (kpFinitePlaceLocalCocycle hζ v c hc ρ)))
    (w : HeightOneSpectrum (𝓞 K)) (hwv : w ≠ v)
    (hw : (.inl w : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    @IsOpen _ (kpFiniteTopology hζ c hc ρ hJ s hs hcoeff v Dv w)
      ((D₀).liftedLevel (.inl w) : Set ((D₀).localCocycle (.inl w)).Extension) := by
  let e := kpFinitePlaceCoverEquiv hζ w c hc ρ hJ s hs
  let T := kpFiniteTameSplitData hζ c hc ρ hJ s hs w hw
  have hopen : @IsOpen _ T.topology (Set.range T.lift) :=
    @IsClopen.isOpen _ T.topology _ T.isClopen_range_lift
  have hpre : ((D₀).liftedLevel (.inl w) : Set ((D₀).localCocycle (.inl w)).Extension) =
      e ⁻¹' Set.range T.lift := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      have hg : (g : GeneralLinear r _) ∈
          GeneralLinearGroup.integralSubgroup (Fin r) (kpNumberFieldIntegralRings (.inl w)) := by
        have h := g.property
        simpa [adelicTameLinearLevel, hw] using h
      exact ⟨⟨g.val, hg⟩, rfl⟩
    · rintro ⟨u, hu⟩
      refine ⟨Subgroup.inclusion (integralSubgroup_le_adelicTameLinearLevel w hw) u, ?_⟩
      exact e.injective hu
  unfold kpFiniteTopology
  rw [kpFiniteSplitData_of_tame hζ c hc ρ hJ s hs hcoeff v Dv w hwv hw, hpre]
  exact ⟨_, hopen, rfl⟩

end FinitePlace

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
