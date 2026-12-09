import Langlands.Covering.KazhdanPatterson.KPNumberFieldFiniteTopologies
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceLocalCover
import Langlands.Covering.KazhdanPatterson.RealKPSpinPullback
import Langlands.Covering.KazhdanPatterson.RingEquivSteinberg
import Langlands.Covering.KazhdanPatterson.SteinbergKernelCharacter

/-! # Cover topologies at the infinite places of a number field -/

noncomputable section

namespace Langlands.KazhdanPatterson

open IsDedekindDomain NumberField KTheory _root_.Topology
open Matrix (SpecialLinearGroup)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

section Product

variable {E A G : Type*} [Group E] [CommGroup A] [Group G] [TopologicalSpace G]

/-- An extension identified with the direct product `A × G`, compatibly with the projection to
`G`, has local splitting data over the whole group: the section `g ↦ (1, g)`. -/
def LocalSplitData.ofMulEquivProd {π : E →* G} (e : E ≃* A × G) (he : ∀ x, (e x).2 = π x) :
    LocalSplitData π where
  base := ⊤
  lift :=
    { toFun := fun u => e.symm (1, u.val)
      map_one' := map_one e.symm
      map_mul' := fun u v => by
        change e.symm (1, u.val * v.val) = e.symm (1, u.val) * e.symm (1, v.val)
        rw [← map_mul, Prod.mk_mul_mk, one_mul] }
  projects u := by
    change π (e.symm (1, u.val)) = u.val
    rw [← he, MulEquiv.apply_symm_apply]
  conjugate_range x := by
    refine ⟨Set.univ, Filter.univ_mem, fun u _ =>
      ⟨⟨π x * u.val * (π x)⁻¹, OpenSubgroup.mem_top _⟩, ?_⟩⟩
    change e.symm (1, π x * u.val * (π x)⁻¹) = x * e.symm (1, u.val) * x⁻¹
    rw [MulEquiv.symm_apply_eq, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · simp
    · simp [he]

/-- An extension identified with the direct product `A × G`, compatibly with the projection to
`G`, carries a group topology for which the projection is a local homeomorphism. -/
theorem exists_topology_of_mulEquivProd [IsTopologicalGroup G] {π : E →* G} (e : E ≃* A × G)
    (he : ∀ x, (e x).2 = π x) :
    ∃ t : TopologicalSpace E, @IsTopologicalGroup E t _ ∧ @IsLocalHomeomorph E G t _ π :=
  ⟨(LocalSplitData.ofMulEquivProd e he).topology,
    (LocalSplitData.ofMulEquivProd e he).isTopologicalGroup,
    (LocalSplitData.ofMulEquivProd e he).isLocalHomeomorph_projection⟩

end Product

/-- Every element of the group of square roots of unity is its own inverse. -/
theorem rootsOfUnity_two_inv {M : Type*} [CommMonoid M] (a : rootsOfUnity 2 M) : a⁻¹ = a :=
  inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact Subtype.ext a.property)

namespace WeilHilbertSymbol

section RealPlace

variable {K : Type u} [Field K] [NumberField K] (hζ : (primitiveRoots 2 K).Nonempty)
  {w : InfinitePlace K} (hw : w.IsReal)

/-- The isomorphism of the square roots of unity of `K` with those of `ℝ` induced by the real
embedding attached to a real place `w`. -/
abbrev realPlaceRootsEquiv : rootsOfUnity 2 K ≃* rootsOfUnity 2 ℝ :=
  rootsOfUnityEquivOfRingHom (InfinitePlace.embedding_of_isReal hw) hζ

/-- The isomorphism of the completion at a real place with `ℝ`. -/
abbrev realPlaceRingEquiv : placeCompletion K (.inr w) ≃+* ℝ :=
  InfinitePlace.Completion.ringEquivRealOfIsReal hw

/-- At a real place, the arithmetic Hilbert symbol of order two is the real quadratic Hilbert
symbol of the images in `ℝ`. -/
theorem realPlaceRootsEquiv_placeSteinbergSymbol (x y : (placeCompletion K (.inr w))ˣ) :
    realPlaceRootsEquiv hζ hw (placeSteinbergSymbol hζ (.inr w) x y) =
      realQuadraticHilbertSymbol (Units.map (realPlaceRingEquiv hw).toMonoidHom x)
        (Units.map (realPlaceRingEquiv hw).toMonoidHom y) := by
  change realPlaceRootsEquiv hζ hw (infinitePlaceSteinbergSymbol hζ w x y) = _
  simp only [infinitePlaceSteinbergSymbol, hw, ↓reduceDIte]
  change realPlaceRootsEquiv hζ hw ((realPlaceRootsEquiv hζ hw).symm
    (realHilbertSymbol 2 (eq_one_or_eq_two_of_isReal hζ hw) _ _)) = _
  rw [MulEquiv.apply_symm_apply, realHilbertSymbol_two]
  rfl

/-- At a real place, the place pairing `kpNumberFieldPlacePairing` of order two is the real
quadratic Hilbert symbol of the images in `ℝ`. -/
theorem realPlaceRootsEquiv_kpNumberFieldPlacePairing (x y : (placeCompletion K (.inr w))ˣ) :
    realPlaceRootsEquiv hζ hw (kpNumberFieldPlacePairing hζ (.inr w) x y) =
      realQuadraticHilbertSymbol (Units.map (realPlaceRingEquiv hw).toMonoidHom x)
        (Units.map (realPlaceRingEquiv hw).toMonoidHom y) := by
  rw [kpNumberFieldPlacePairing_apply, SteinbergSymbol.swap, map_inv,
    realPlaceRootsEquiv_placeSteinbergSymbol, rootsOfUnity_two_inv]

/-- The change of coefficients along `realPlaceRingEquiv` is a homeomorphism of the general
linear groups. -/
def realPlaceLinearHomeomorph (r : ℕ) :
    GeneralLinear r (placeCompletion K (.inr w)) ≃ₜ GeneralLinear r ℝ where
  toFun := Matrix.GeneralLinearGroup.map (realPlaceRingEquiv hw).toRingHom
  invFun := Matrix.GeneralLinearGroup.map (realPlaceRingEquiv hw).symm.toRingHom
  left_inv g := by
    ext i j
    simp
  right_inv g := by
    ext i j
    simp
  continuous_toFun :=
    Continuous.generalLinearGroup_map
      (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).continuous
  continuous_invFun :=
    Continuous.generalLinearGroup_map
      (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).toHomeomorph.symm.continuous

include hw in
/-- **The cover at a real place of order two.** At a real place, with `n = 2`, if `ρ` sends every
torus defect to the inverse of the place pairing, the determinant-twisted pullback of the
level-normalized Steinberg pushout carries a group topology for which the projection to the
general linear group is a local homeomorphism: the topology transported from the real spin cover
`realSpinKPTopology`. -/
theorem exists_realPlaceTopology {r : ℕ} (c : ℤ)
    (hc : (typeASteinbergProjection r (placeCompletion K (.inr w))).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K (.inr w))))
    (ρ : (typeASteinbergProjection r (placeCompletion K (.inr w))).ker →* rootsOfUnity 2 K)
    {J : Subgroup (SpecialLinearGroup (Fin (r + 1)) (placeCompletion K (.inr w)))}
    (s : J →* (steinbergPushoutCocycle hc ρ).Extension)
    (hcoeff : ∀ (α : TypeARoot (r + 1)) (a b : (placeCompletion K (.inr w))ˣ),
      ρ (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ (.inr w) a b)⁻¹) :
    ∃ t : TopologicalSpace (kpPullbackCocycle ((steinbergPushoutCocycle hc ρ).levelNormalizedCocycle s)
        (kpNumberFieldPlacePairing hζ (.inr w)) c).Extension,
      @IsTopologicalGroup _ t _ ∧ @IsLocalHomeomorph _ _ t _
        (projection (kpPullbackCocycle ((steinbergPushoutCocycle hc ρ).levelNormalizedCocycle s)
          (kpNumberFieldPlacePairing hζ (.inr w)) c)) := by
  let e := realPlaceRingEquiv hw
  let φ := realPlaceRootsEquiv hζ hw
  let H := kpNumberFieldPlacePairing hζ (.inr w)
  have hc' : (typeASteinbergProjection r ℝ).ker ≤
      Subgroup.center (TypeASteinbergGroup r ℝ) :=
    typeASteinberg_ker_le_center_of_ringEquiv e.symm hc
  have hH : ∀ x y, realQuadraticHilbertSymbol (Units.map e.toMonoidHom x)
      (Units.map e.toMonoidHom y) = φ (H x y) := fun x y =>
    (realPlaceRootsEquiv_kpNumberFieldPlacePairing hζ hw x y).symm
  have h2F : ((2 : ℕ) : placeCompletion K (.inr w)) ≠ 0 := by
    intro h
    have h' := congrArg e h
    rw [map_natCast, map_zero] at h'
    norm_num at h'
  have hA2 : ∀ a : rootsOfUnity 2 K, a ^ 2 = 1 := fun a => Subtype.ext a.property
  have hdef : ∀ α a b, (φ.symm.toMonoidHom.comp ((realSpinSteinbergCoefficient r).comp
      (typeASteinbergKernelMap e.toRingHom)) / ρ) (typeASteinbergDefect α a b) = 1 := by
    intro α a b
    rw [MonoidHom.div_apply, div_eq_one]
    refine Eq.trans ?_ (hcoeff α a b).symm
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, typeASteinbergKernelMap_defect,
      realSpinSteinbergCoefficient_defect]
    rw [show realQuadraticHilbertSymbol (Units.map e.toRingHom.toMonoidHom a)
        (Units.map e.toRingHom.toMonoidHom b) = φ (H a b) from hH a b,
      MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    exact (rootsOfUnity_two_inv (H a b)).symm
  have hρ' : ∀ k, realSpinSteinbergCoefficient r (typeASteinbergKernelMap e.toRingHom k) =
      φ (ρ k) := by
    intro k
    have hk := steinbergKernelCharacter_eq_one_of_defects hc _ 2 h2F hA2 hdef k
    rw [MonoidHom.div_apply, div_eq_one, MonoidHom.comp_apply, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_eq] at hk
    exact hk
  let m₁ := kpLevelCoefficientMapData (steinbergPushoutCocycle hc ρ) s H c
    (steinbergPushoutCocycle hc ρ) H (MulEquiv.refl _).toMonoidHom (fun _ _ => rfl)
    (fun _ _ => rfl)
  let m₂ := kpPullbackMapData e φ hc hc' ρ (realSpinSteinbergCoefficient r) hρ' H
    realQuadraticHilbertSymbol c hH
  let E := (m₁.toMulEquiv (MulEquiv.refl _).bijective Function.bijective_id).trans
    (m₂.toMulEquiv φ.bijective (generalLinearMap_bijective e))
  let h := realPlaceLinearHomeomorph hw r
  obtain ⟨t, ht, hl⟩ : ∃ t : TopologicalSpace (kpPullbackCocycle
      (steinbergPushoutCocycle hc' (realSpinSteinbergCoefficient r)) realQuadraticHilbertSymbol c).Extension,
      @IsTopologicalGroup _ t _ ∧ @IsLocalHomeomorph _ _ t _ (projection (kpPullbackCocycle
        (steinbergPushoutCocycle hc' (realSpinSteinbergCoefficient r)) realQuadraticHilbertSymbol c)) := by
    rw [← realSpinKPCocycle_eq_pushout r hc' c]
    exact ⟨realSpinKPTopology r c, realSpinKP_isTopologicalGroup r c, by
      let := realSpinKPTopology r c
      exact (realSpinKP_isCoveringMap r c).isLocalHomeomorph⟩
  obtain ⟨h₁, h₂, -⟩ := induced_mulEquiv_topology E t ht
    (π₁ := projection (kpPullbackCocycle ((steinbergPushoutCocycle hc ρ).levelNormalizedCocycle s)
      H c))
    (π₂ := h.symm ∘ projection (kpPullbackCocycle
      (steinbergPushoutCocycle hc' (realSpinSteinbergCoefficient r)) realQuadraticHilbertSymbol c))
    (fun x => (h.symm_apply_apply x.right).symm) (h.symm.isLocalHomeomorph.comp hl)
  exact ⟨_, h₁, h₂⟩

end RealPlace

section InfinitePlace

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

include hcoeff in
/-- **Cover topologies at the infinite places.** At every infinite place the local factor of the
adelic cocycle data carries a group topology for which the projection to the general linear group
is a local homeomorphism: at a complex place, and at a real place when `n = 1`, the factor is a
direct product (`kpTrivialSymbolCoverEquiv`); at a real place with `n = 2` the topology is
transported from the real spin cover (`exists_realPlaceTopology`). -/
theorem exists_kpInfinitePlaceTopology (w : InfinitePlace K) :
    ∃ t : TopologicalSpace ((D₀).localCocycle (.inr w)).Extension,
      @IsTopologicalGroup _ t _ ∧
        @IsLocalHomeomorph _ _ t _ (projection ((D₀).localCocycle (.inr w))) := by
  by_cases hw : w.IsReal
  · rcases eq_one_or_eq_two_of_isReal hζ hw with h1 | h2
    · subst h1
      have hA : ∀ a : rootsOfUnity 1 K, a = 1 := fun a =>
        Subtype.ext ((pow_one _).symm.trans ((mem_rootsOfUnity 1 (a : Kˣ)).mp a.property))
      have hρ : ρ (.inr w) = 1 := MonoidHom.ext fun _ => hA _
      have hH : kpNumberFieldPlacePairing hζ (.inr w) = 1 :=
        MonoidHom.ext fun _ => MonoidHom.ext fun _ => hA _
      exact exists_topology_of_mulEquivProd
        (kpTrivialSymbolCoverEquiv (hc (.inr w)) (ρ (.inr w)) (s (.inr w))
          (kpNumberFieldPlacePairing hζ (.inr w)) c hρ hH) (fun _ => rfl)
    · subst h2
      exact exists_realPlaceTopology hζ hw c (hc (.inr w)) (ρ (.inr w)) (s (.inr w))
        (hcoeff (.inr w))
  · have hw' : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    have hH := kpNumberFieldPlacePairing_of_isComplex hζ hw'
    have hn : ((n : ℕ) : placeCompletion K (.inr w)) ≠ 0 := by
      rw [← map_natCast (algebraMap K (placeCompletion K (.inr w)))]
      exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))
    have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := fun a =>
      Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
    have hρ : ρ (.inr w) = 1 := MonoidHom.ext fun z =>
      steinbergKernelCharacter_eq_one_of_defects (hc (.inr w)) (ρ (.inr w)) n hn hA
        (fun α a b => (hcoeff (.inr w) α a b).trans (by rw [hH]; simp)) z
    exact exists_topology_of_mulEquivProd (kpComplexPlaceCoverEquiv hζ hw' c hc ρ hJ s hs hρ)
      (fun _ => rfl)

end InfinitePlace

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
