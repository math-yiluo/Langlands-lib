import Langlands.Analysis.CompactAveragedInner
import Langlands.Representation.Archimedean.RealGKSubmodule
import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.Bridge.HarishChandraTransport
import Langlands.Representation.RealReductive.HarishChandraClosure
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.Induction
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-!
# Hilbert subrepresentations and quotients attached to Harish-Chandra submodules

Let `V` be an admissible Hilbert representation of a real reductive group with a Harish-Chandra
module structure `(ρ, dπ)` on its space of smooth `K`-finite vectors, and let `U` be a
`(𝔤_ℂ, K)`-submodule. The closure `S` of `U` in `V` is a closed `G`-invariant subspace
(`topologicalClosure_map_invariant`). This file realizes the subrepresentation on `S` and a
quotient representation as Hilbert representations, joined to `V` by bounded intertwiners forming
an exact sequence, and identifies their Harish-Chandra modules with `U` and with the quotient of
the Harish-Chandra module of `V` by `U` (Knapp 1986, Corollary 8.10, printed p. 212).

The quotient is realized on the orthogonal complement of the image of `S` in `V` equipped with the
inner product averaged over `K` (`Langlands.Analysis.CompactAveragedInner`). For this inner product
every element of `K` acts unitarily, so the complement is `K`-invariant and `K` acts on it by
restriction; this gives the admissibility of the quotient.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.Analysis.CompactAveragedInner Langlands.Archimedean
open scoped InnerProductSpace

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

section KFinite

variable {G : Type*} [Group G] {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
  [Module ℂ V₂] {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} (K : Subgroup G)
  (f : V₁ →ₗ[ℂ] V₂) (hf : ∀ (k : K) (x : V₁), f (ρ₁ k x) = ρ₂ k (f x))

include hf in
theorem range_orbit_map (v : V₁) :
    Set.range (fun k : K => ρ₂ (k : G) (f v)) = f '' Set.range (fun k : K => ρ₁ (k : G) v) := by
  rw [← Set.range_comp]
  congr 1
  funext k
  exact (hf k v).symm

include hf in
/-- A linear map intertwining the actions of `K` carries `K`-finite vectors to `K`-finite
vectors. -/
theorem map_mem_kFiniteVectors_of_compact {v : V₁}
    (hv : v ∈ Langlands.Archimedean.kFiniteVectors ρ₁ K) :
    f v ∈ Langlands.Archimedean.kFiniteVectors ρ₂ K := by
  have := (Langlands.Archimedean.mem_kFiniteVectors_iff _ _ _).mp hv
  refine (Langlands.Archimedean.mem_kFiniteVectors_iff _ _ _).mpr ?_
  rw [range_orbit_map K f hf, Submodule.span_image]
  infer_instance

include hf in
/-- An injective linear map intertwining the actions of `K` reflects `K`-finiteness. -/
theorem mem_kFiniteVectors_of_injective (hinj : Function.Injective f) {v : V₁}
    (hv : f v ∈ Langlands.Archimedean.kFiniteVectors ρ₂ K) :
    v ∈ Langlands.Archimedean.kFiniteVectors ρ₁ K := by
  have h := (Langlands.Archimedean.mem_kFiniteVectors_iff _ _ _).mp hv
  refine (Langlands.Archimedean.mem_kFiniteVectors_iff _ _ _).mpr ?_
  rw [range_orbit_map K f hf, Submodule.span_image] at h
  exact LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective f hinj _).symm

end KFinite

namespace HilbertRepresentation

section Sub

variable {G : Type v} [Group G] [TopologicalSpace G] (V : HilbertRepresentation.{v, w} G)
  (S : Submodule ℂ V.Space) (hS : IsClosed (S : Set V.Space))
  (hSG : ∀ (g : G), ∀ x ∈ S, V.action g x ∈ S)

/-- The subrepresentation of `V` on a closed invariant subspace `S`. -/
abbrev restrictSub : HilbertRepresentation.{v, w} G :=
  haveI : CompleteSpace S := hS.completeSpace_coe
  { Space := S
    action :=
      { toFun := fun g => ((V.action g).comp S.subtypeL).codRestrict S fun x => hSG g x x.2
        map_one' := ContinuousLinearMap.ext fun x =>
          Subtype.ext (show V.action 1 x.1 = x.1 by rw [map_one]; rfl)
        map_mul' := fun g h => ContinuousLinearMap.ext fun x =>
          Subtype.ext (show V.action (g * h) x.1 = V.action g (V.action h x.1) by
            rw [map_mul]; rfl) }
    continuous_action := (V.continuous_action.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _ }

/-- The inclusion of the subrepresentation on `S`. -/
def restrictSubIncl : (V.restrictSub S hS hSG).Space →L[ℂ] V.Space := S.subtypeL

theorem restrictSub_action_apply (g : G) (x : (V.restrictSub S hS hSG).Space) :
    V.restrictSubIncl S hS hSG ((V.restrictSub S hS hSG).action g x) =
      V.action g (V.restrictSubIncl S hS hSG x) := rfl

theorem restrictSubIncl_injective : Function.Injective (V.restrictSubIncl S hS hSG) :=
  Subtype.val_injective

theorem range_restrictSubIncl :
    LinearMap.range (V.restrictSubIncl S hS hSG).toLinearMap = S :=
  Submodule.range_subtype S

/-- Admissibility passes to the subrepresentation on a closed invariant subspace. -/
theorem isAdmissibleLC_restrictSub (K : Subgroup G) (hadm : IsAdmissibleLC V.action K) :
    IsAdmissibleLC (V.restrictSub S hS hSG).action K := by
  change IsAdmissibleGKModule
    ((V.restrictSub S hS hSG).toFrechet.linearRepresentation.comp K.subtype)
  change IsAdmissibleGKModule (V.toFrechet.linearRepresentation.comp K.subtype) at hadm
  exact IsAdmissibleGKModule.of_injective hadm
    ⟨(V.restrictSubIncl S hS hSG).toLinearMap, fun _ => rfl⟩ (V.restrictSubIncl_injective S hS hSG)

end Sub

section Quot

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : Subgroup G) [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsProbabilityMeasure μ] (V : HilbertRepresentation.{v, w} G)

/-- The restriction of the action of `V` to `K`. -/
def compactRestrict : K →* (V.Space →L[ℂ] V.Space) := V.action.comp K.subtype

instance fact_continuous_compactRestrict :
    Fact (Continuous fun p : K × V.Space => V.compactRestrict K p.1 p.2) :=
  ⟨V.continuous_action.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩

/-- The identity of `V.Space` onto the space with the inner product averaged over `K`. -/
def averagedL : V.Space ≃L[ℂ] AveragedSpace (V.compactRestrict K) μ := toAveragedL

/-- The action of `G`, transported to the averaged space. -/
def averagedAction (g : G) :
    AveragedSpace (V.compactRestrict K) μ →L[ℂ] AveragedSpace (V.compactRestrict K) μ :=
  ((V.averagedL K μ : V.Space →L[ℂ] AveragedSpace (V.compactRestrict K) μ).comp (V.action g)).comp
    ((V.averagedL K μ).symm : AveragedSpace (V.compactRestrict K) μ →L[ℂ] V.Space)

theorem averagedAction_apply (g : G) (x : V.Space) :
    V.averagedAction K μ g (V.averagedL K μ x) = V.averagedL K μ (V.action g x) := by
  simp only [averagedAction, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]

theorem averagedAction_mul (g h : G) (z : AveragedSpace (V.compactRestrict K) μ) :
    V.averagedAction K μ (g * h) z = V.averagedAction K μ g (V.averagedAction K μ h z) := by
  simp only [averagedAction, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, map_mul,
    mul_apply_eq_comp]

theorem averagedAction_one (z : AveragedSpace (V.compactRestrict K) μ) :
    V.averagedAction K μ 1 z = z := by
  simp only [averagedAction, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    Function.comp_apply, map_one, one_apply_eq_self,
    ContinuousLinearEquiv.apply_symm_apply]

variable (S : Submodule ℂ V.Space) (hS : IsClosed (S : Set V.Space))
  (hSG : ∀ (g : G), ∀ x ∈ S, V.action g x ∈ S)

/-- The image of `S` in the averaged space. -/
def averagedSub : Submodule ℂ (AveragedSpace (V.compactRestrict K) μ) :=
  S.map (V.averagedL K μ : V.Space →ₗ[ℂ] AveragedSpace (V.compactRestrict K) μ)

theorem mem_averagedSub_iff (x : V.Space) :
    V.averagedL K μ x ∈ V.averagedSub K μ S ↔ x ∈ S := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    rwa [← (V.averagedL K μ).injective hxy]
  · exact fun hx => ⟨x, hx, rfl⟩

include hS in
theorem isClosed_averagedSub :
    IsClosed (V.averagedSub K μ S : Set (AveragedSpace (V.compactRestrict K) μ)) := by
  rw [averagedSub, Submodule.map_coe]
  exact (V.averagedL K μ).toHomeomorph.isClosedMap _ hS

include hSG in
theorem averagedAction_mem (g : G) {z : AveragedSpace (V.compactRestrict K) μ}
    (hz : z ∈ V.averagedSub K μ S) : V.averagedAction K μ g z ∈ V.averagedSub K μ S := by
  obtain ⟨x, hx, rfl⟩ := hz
  change V.averagedAction K μ g (V.averagedL K μ x) ∈ _
  rw [averagedAction_apply, mem_averagedSub_iff]
  exact hSG g x hx

/-- The complement on which the quotient representation is realized. -/
abbrev quotSpace : Submodule ℂ (AveragedSpace (V.compactRestrict K) μ) :=
  (V.averagedSub K μ S)ᗮ

include hS in
theorem completeSpace_averagedSub : CompleteSpace (V.averagedSub K μ S) :=
  (V.isClosed_averagedSub K μ S hS).completeSpace_coe

include hS in
theorem orthogonal_quotSpace : (V.quotSpace K μ S)ᗮ = V.averagedSub K μ S := by
  have := V.completeSpace_averagedSub K μ S hS
  exact Submodule.orthogonal_orthogonal _

include hS hSG in
/-- Compressing to the complement commutes with the transported action. -/
theorem proj_averagedAction (g : G) (z : AveragedSpace (V.compactRestrict K) μ) :
    (V.quotSpace K μ S).orthogonalProjectionOnto (V.averagedAction K μ g z) =
      (V.quotSpace K μ S).orthogonalProjectionOnto
        (V.averagedAction K μ g ((V.quotSpace K μ S).orthogonalProjectionOnto z)) := by
  set Q := V.quotSpace K μ S
  have hmem : z - Q.starProjection z ∈ V.averagedSub K μ S :=
    (V.orthogonal_quotSpace K μ S hS).le (Q.sub_starProjection_mem_orthogonal z)
  have h0 : Q.orthogonalProjectionOnto (V.averagedAction K μ g (z - Q.starProjection z)) = 0 :=
    Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
      (V.averagedAction_mem K μ S hSG g hmem)
  rw [map_sub, map_sub, sub_eq_zero] at h0
  exact h0

/-- The quotient of `V` by `S`, realized on the orthogonal complement of the image of `S` for the
averaged inner product, with the compressed action. -/
abbrev quotRep : HilbertRepresentation.{v, w} G where
  Space := V.quotSpace K μ S
  action :=
    { toFun := fun g => ((V.quotSpace K μ S).orthogonalProjectionOnto.comp
        (V.averagedAction K μ g)).comp (V.quotSpace K μ S).subtypeL
      map_one' := ContinuousLinearMap.ext fun y => by
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
          Submodule.subtypeL_apply, averagedAction_one,
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, one_apply_eq_self]
      map_mul' := fun g h => ContinuousLinearMap.ext fun y => by
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
          Submodule.subtypeL_apply, mul_apply_eq_comp]
        rw [averagedAction_mul, proj_averagedAction K μ V S hS hSG g] }
  continuous_action := by
    refine (V.quotSpace K μ S).orthogonalProjectionOnto.continuous.comp ?_
    refine (V.averagedL K μ).continuous.comp ?_
    refine V.continuous_action.comp (continuous_fst.prodMk ?_)
    exact (V.averagedL K μ).symm.continuous.comp (continuous_subtype_val.comp continuous_snd)

theorem quotRep_action_apply (g : G) (y : (V.quotRep K μ S hS hSG).Space) :
    (V.quotRep K μ S hS hSG).action g y =
      (V.quotSpace K μ S).orthogonalProjectionOnto
        (V.averagedAction K μ g (y : V.quotSpace K μ S)) := rfl

/-- The quotient map `V → V/S`. -/
def quotMap : V.Space →L[ℂ] (V.quotRep K μ S hS hSG).Space :=
  (V.quotSpace K μ S).orthogonalProjectionOnto.comp
    (V.averagedL K μ : V.Space →L[ℂ] AveragedSpace (V.compactRestrict K) μ)

theorem quotMap_apply (x : V.Space) :
    V.quotMap K μ S hS hSG x = (V.quotSpace K μ S).orthogonalProjectionOnto (V.averagedL K μ x) :=
  rfl

theorem quotMap_intertwines (g : G) (x : V.Space) :
    V.quotMap K μ S hS hSG (V.action g x) =
      (V.quotRep K μ S hS hSG).action g (V.quotMap K μ S hS hSG x) := by
  rw [quotMap_apply, quotRep_action_apply, ← averagedAction_apply,
    proj_averagedAction K μ V S hS hSG g]
  rfl

theorem quotMap_averagedL_symm (y : (V.quotRep K μ S hS hSG).Space) :
    V.quotMap K μ S hS hSG ((V.averagedL K μ).symm (y : V.quotSpace K μ S)) = y := by
  rw [quotMap_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := V.quotSpace K μ S) y

theorem quotMap_surjective : Function.Surjective (V.quotMap K μ S hS hSG) :=
  fun y => ⟨_, V.quotMap_averagedL_symm K μ S hS hSG y⟩

theorem quotMap_eq_zero_iff (x : V.Space) : V.quotMap K μ S hS hSG x = 0 ↔ x ∈ S := by
  change (V.quotSpace K μ S).orthogonalProjectionOnto (V.averagedL K μ x) = 0 ↔ x ∈ S
  rw [ Submodule.orthogonalProjectionOnto_eq_zero_iff,
    V.orthogonal_quotSpace K μ S hS, mem_averagedSub_iff]

theorem ker_quotMap : LinearMap.ker (V.quotMap K μ S hS hSG).toLinearMap = S := by
  ext x
  exact V.quotMap_eq_zero_iff K μ S hS hSG x

variable [μ.IsMulLeftInvariant]

/-- The elements of `K` act unitarily on the averaged space. -/
theorem inner_averagedAction (k : K) (z z' : AveragedSpace (V.compactRestrict K) μ) :
    ⟪V.averagedAction K μ k z, V.averagedAction K μ k z'⟫_ℂ = ⟪z, z'⟫_ℂ := by
  obtain ⟨x, rfl⟩ := (V.averagedL K μ).surjective z
  obtain ⟨x', rfl⟩ := (V.averagedL K μ).surjective z'
  rw [averagedAction_apply, averagedAction_apply]
  exact inner_toAveraged_map (σ := V.compactRestrict K) (μ := μ) k x x'

include hSG in
theorem averagedAction_mem_quotSpace (k : K) {y : AveragedSpace (V.compactRestrict K) μ}
    (hy : y ∈ V.quotSpace K μ S) : V.averagedAction K μ k y ∈ V.quotSpace K μ S := by
  intro u hu
  have hu' : V.averagedAction K μ (k⁻¹ : K) u ∈ V.averagedSub K μ S :=
    V.averagedAction_mem K μ S hSG _ hu
  have h := V.inner_averagedAction K μ k (V.averagedAction K μ (k⁻¹ : K) u) y
  rw [← averagedAction_mul] at h
  simp only [Subgroup.coe_inv, mul_inv_cancel, averagedAction_one] at h
  rw [h]
  exact hy _ hu'

/-- On the complement, the elements of `K` act by restriction of the transported action. -/
theorem quotRep_action_compact (k : K) (y : (V.quotRep K μ S hS hSG).Space) :
    (((V.quotRep K μ S hS hSG).action k y : V.quotSpace K μ S) :
      AveragedSpace (V.compactRestrict K) μ) = V.averagedAction K μ k (y : V.quotSpace K μ S) := by
  rw [quotRep_action_apply]
  exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
    (K := V.quotSpace K μ S) ⟨_, V.averagedAction_mem_quotSpace K μ S hSG k y.2⟩)

theorem averagedL_symm_quotRep_action (k : K) (y : (V.quotRep K μ S hS hSG).Space) :
    (V.averagedL K μ).symm ((V.quotRep K μ S hS hSG).action k y).1 =
      V.action k ((V.averagedL K μ).symm y.1) := by
  rw [quotRep_action_compact, ContinuousLinearEquiv.symm_apply_eq, ← averagedAction_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Admissibility passes to the quotient representation. -/
theorem isAdmissibleLC_quotRep (hadm : IsAdmissibleLC V.action K) :
    IsAdmissibleLC (V.quotRep K μ S hS hSG).action K := by
  change IsAdmissibleGKModule
    ((V.quotRep K μ S hS hSG).toFrechet.linearRepresentation.comp K.subtype)
  change IsAdmissibleGKModule (V.toFrechet.linearRepresentation.comp K.subtype) at hadm
  let j : (V.quotRep K μ S hS hSG).Space →ₗ[ℂ] V.Space :=
    ((V.averagedL K μ).symm : AveragedSpace (V.compactRestrict K) μ →ₗ[ℂ] V.Space) ∘ₗ
      (V.quotSpace K μ S).subtype
  refine IsAdmissibleGKModule.of_injective hadm
    ⟨j, fun k => LinearMap.ext fun y => V.averagedL_symm_quotRep_action K μ S hS hSG k y⟩ ?_
  · intro y y' h
    exact Subtype.val_injective ((V.averagedL K μ).symm.injective h)

end Quot

end HilbertRepresentation

open HilbertRepresentation

section HarishChandra

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- The Harish-Chandra module of a Hilbert representation for its canonical structure
(`isHarishChandraModuleOf_harishChandra`). -/
abbrev hilbertGKModule (W : HilbertRepresentation.{v, w} G) : GKModule.{u, v, w} R :=
  GKModule.ofRepresentation W.toFrechet (harishChandraKAction R _) (harishChandraLieAction R _)
    (isHarishChandraModuleOf_harishChandra R _)

variable (V : HilbertRepresentation.{v, w} G) (hadm : IsAdmissibleLC V.action R.maximalCompact)
  {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet)}
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet)}
  (h : IsHarishChandraModuleOf R V.toFrechet ρ dπ)
  (U : Submodule ℂ (harishChandraSpace R V.toFrechet)) (hU : IsGKSubmodule ρ dπ U)

/-- The inclusion of the Harish-Chandra space of `V` into `V`. -/
def hcIncl : harishChandraSpace R V.toFrechet →ₗ[ℂ] V.Space :=
  (harishChandraSpace R V.toFrechet).subtype

/-- The closure in `V` of a submodule of its Harish-Chandra space. -/
def hcClosure : Submodule ℂ V.Space :=
  (U.map (hcIncl R V)).topologicalClosure

theorem isClosed_hcClosure : IsClosed (hcClosure R V U : Set V.Space) :=
  Submodule.isClosed_topologicalClosure _

include hadm h hU in
theorem hcClosure_invariant : ∀ (g : G), ∀ x ∈ hcClosure R V U, V.action g x ∈ hcClosure R V U :=
  fun g x hx => topologicalClosure_map_invariant (π := V.toFrechet) (ρ := ρ) (dπ := dπ) hadm h U
    hU.1 hU.2 g x hx

include hadm h hU in
theorem mem_hcClosure_iff (x : harishChandraSpace R V.toFrechet) :
    hcIncl R V x ∈ hcClosure R V U ↔ x ∈ U := by
  have h' := topologicalClosure_map_comap_eq (π := V.toFrechet) (ρ := ρ) (dπ := dπ) hadm h U hU.1
  show x ∈ Submodule.comap (harishChandraSpace R V.toFrechet).subtype
    (Submodule.map (harishChandraSpace R V.toFrechet).subtype U).topologicalClosure ↔ x ∈ U
  rw [h']

/-- The subrepresentation of `V` on the closure of `U`. -/
abbrev subRep : HilbertRepresentation.{v, w} G :=
  V.restrictSub (hcClosure R V U) (isClosed_hcClosure R V U) (hcClosure_invariant R V hadm h U hU)

/-- The quotient representation of `V` by the closure of `U`. -/
abbrev quotientRep : HilbertRepresentation.{v, w} G :=
  V.quotRep R.maximalCompact R.maximalCompactHaar (hcClosure R V U) (isClosed_hcClosure R V U)
    (hcClosure_invariant R V hadm h U hU)

theorem isAdmissibleLC_subRep : IsAdmissibleLC (subRep R V hadm h U hU).action R.maximalCompact :=
  V.isAdmissibleLC_restrictSub _ _ _ _ hadm

theorem isAdmissibleLC_quotientRep :
    IsAdmissibleLC (quotientRep R V hadm h U hU).action R.maximalCompact :=
  V.isAdmissibleLC_quotRep _ _ _ _ _ hadm

/-- The Harish-Chandra module of the subrepresentation on the closure of `U` embeds into that of
`V` with image `U`. -/
theorem exists_intertwiner_subRep :
    ∃ F : harishChandraSpace R (subRep R V hadm h U hU).toFrechet →ₗ[ℂ]
        harishChandraSpace R V.toFrechet,
      (hilbertGKModule R (subRep R V hadm h U hU)).IsIntertwiner
        (GKModule.ofRepresentation V.toFrechet ρ dπ h) F ∧
      Function.Injective F ∧ LinearMap.range F = U := by
  set S := hcClosure R V U
  let T := V.restrictSubIncl S (isClosed_hcClosure R V U) (hcClosure_invariant R V hadm h U hU)
  have hT : ∀ g x, T ((subRep R V hadm h U hU).action g x) = V.action g (T x) := fun _ _ => rfl
  refine ⟨harishChandraSpaceMap R T hT, ⟨fun k x => Subtype.ext ?_, fun Z x => ?_⟩,
    harishChandraSpaceMap_injective R T hT Subtype.val_injective, ?_⟩
  · change T ((subRep R V hadm h U hU).action k x.1) = (ρ k (harishChandraSpaceMap R T hT x)).1
    rw [h.1 k]
    rfl
  · exact harishChandraSpaceMap_lie R T hT (isHarishChandraModuleOf_harishChandra R _) h Z x
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [← mem_hcClosure_iff R V hadm h U hU]
      exact x.1.2
    · intro hy
      have hyS : y.1 ∈ S := (mem_hcClosure_iff R V hadm h U hU y).mpr hy
      let x₀ : (subRep R V hadm h U hU).Space := ⟨y.1, hyS⟩
      have hx₀ : x₀ ∈ harishChandraSpace R (subRep R V hadm h U hU).toFrechet := by
        rw [harishChandraSpace_eq_kFiniteVectors R (subRep R V hadm h U hU).toFrechet
          (isAdmissibleLC_subRep R V hadm h U hU)]
        refine mem_kFiniteVectors_of_injective
          (ρ₁ := (subRep R V hadm h U hU).toFrechet.linearRepresentation)
          (ρ₂ := V.toFrechet.linearRepresentation) R.maximalCompact T.toLinearMap
          (fun _ _ => rfl) Subtype.val_injective ?_
        exact y.2.1
      exact ⟨⟨x₀, hx₀⟩, Subtype.ext rfl⟩

/-- The Harish-Chandra module of `V` maps onto that of the quotient representation by the closure
of `U`, with kernel `U`. -/
theorem exists_intertwiner_quotientRep :
    ∃ F : harishChandraSpace R V.toFrechet →ₗ[ℂ]
        harishChandraSpace R (quotientRep R V hadm h U hU).toFrechet,
      (GKModule.ofRepresentation V.toFrechet ρ dπ h).IsIntertwiner
        (hilbertGKModule R (quotientRep R V hadm h U hU)) F ∧
      Function.Surjective F ∧ LinearMap.ker F = U := by
  set S := hcClosure R V U
  let T := V.quotMap R.maximalCompact R.maximalCompactHaar S (isClosed_hcClosure R V U)
    (hcClosure_invariant R V hadm h U hU)
  have hT : ∀ g x, T (V.action g x) = (quotientRep R V hadm h U hU).action g (T x) :=
    V.quotMap_intertwines _ _ _ _ _
  refine ⟨harishChandraSpaceMap R T hT,
    ⟨fun k (x : harishChandraSpace R V.toFrechet) => Subtype.ext ?_, fun Z x => ?_⟩,
    fun y => ?_, ?_⟩
  · change T (ρ k x).1 = (quotientRep R V hadm h U hU).action k (T x.1)
    rw [h.1 k]
    exact hT k x.1
  · exact harishChandraSpaceMap_lie R T hT h (isHarishChandraModuleOf_harishChandra R _) Z x
  · let j : (quotientRep R V hadm h U hU).Space →ₗ[ℂ] V.Space :=
      ((V.averagedL R.maximalCompact R.maximalCompactHaar).symm :
        AveragedSpace (V.compactRestrict R.maximalCompact) R.maximalCompactHaar →ₗ[ℂ] V.Space) ∘ₗ
        (V.quotSpace R.maximalCompact R.maximalCompactHaar S).subtype
    have hj : ∀ (k : R.maximalCompact) (y : (quotientRep R V hadm h U hU).Space),
        j ((quotientRep R V hadm h U hU).action k y) = V.action k (j y) :=
      fun k y => V.averagedL_symm_quotRep_action _ _ _ _ _ k y
    have hx₀ : j y.1 ∈ harishChandraSpace R V.toFrechet := by
      rw [harishChandraSpace_eq_kFiniteVectors R V.toFrechet hadm]
      exact map_mem_kFiniteVectors_of_compact
        (ρ₁ := (quotientRep R V hadm h U hU).toFrechet.linearRepresentation)
        (ρ₂ := V.toFrechet.linearRepresentation) R.maximalCompact j hj y.2.1
    exact ⟨⟨j y.1, hx₀⟩, Subtype.ext (V.quotMap_averagedL_symm _ _ _
      (isClosed_hcClosure R V U) (hcClosure_invariant R V hadm h U hU) y.1)⟩
  · ext x
    rw [LinearMap.mem_ker]
    exact Submodule.coe_eq_zero.symm.trans
      ((V.quotMap_eq_zero_iff _ _ _ (isClosed_hcClosure R V U)
        (hcClosure_invariant R V hadm h U hU) x.1).trans (mem_hcClosure_iff R V hadm h U hU x))

end HarishChandra

end Langlands.RealReductive
