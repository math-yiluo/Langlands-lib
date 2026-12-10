import Langlands.Representation.RealReductive.Bridge.IsometricTransport
import Langlands.Representation.RealReductive.CharacterExpansionData
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthStatement
import Langlands.Representation.RealReductive.HilbertRepresentationTransport

/-! # Infinitesimal characters along isometric embeddings of Hilbert representations -/

noncomputable section

open Filter Topology

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

section Enveloping

variable {L V W : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- A linear map intertwining two Lie algebra actions intertwines the actions of the universal
enveloping algebra. -/
theorem lift_apply_map_of_intertwines (d₁ : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (d₂ : L →ₗ⁅ℂ⁆ Module.End ℂ W) (f : V →ₗ[ℂ] W) (hf : ∀ Y x, f (d₁ Y x) = d₂ Y (f x))
    (u : UniversalEnvelopingAlgebra ℂ L) (x : V) :
    f (UniversalEnvelopingAlgebra.lift ℂ d₁ u x) =
      UniversalEnvelopingAlgebra.lift ℂ d₂ u (f x) := by
  obtain ⟨t, rfl⟩ := RingCon.mkₐ_surjective (α := ℂ) (UniversalEnvelopingAlgebra.ringCon ℂ L) u
  change f (UniversalEnvelopingAlgebra.lift ℂ d₁ (UniversalEnvelopingAlgebra.mkAlgHom ℂ L t) x) =
    UniversalEnvelopingAlgebra.lift ℂ d₂ (UniversalEnvelopingAlgebra.mkAlgHom ℂ L t) (f x)
  induction t using TensorAlgebra.induction generalizing x with
  | algebraMap c =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply,
      Module.End.one_apply]
  | «ι» Y =>
    change f (UniversalEnvelopingAlgebra.lift ℂ d₁ (UniversalEnvelopingAlgebra.ι ℂ Y) x) =
      UniversalEnvelopingAlgebra.lift ℂ d₂ (UniversalEnvelopingAlgebra.ι ℂ Y) (f x)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply, hf]
  | mul a b ha hb =>
    simp only [map_mul, Module.End.mul_apply]
    rw [ha, hb]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply]
    rw [ha, hb]

section Map

variable {L₂ : Type*} [LieRing L₂] [LieAlgebra ℂ L₂]

/-- The algebra map of universal enveloping algebras induced by a Lie algebra map: the lift of
`ι ∘ e`. -/
abbrev envelopingHom (e : L →ₗ⁅ℂ⁆ L₂) :
    UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ L₂ :=
  UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp e)

/-- Lifting a composite Lie action is lifting along the induced enveloping algebra map. -/
theorem lift_comp_apply (e : L →ₗ⁅ℂ⁆ L₂) (d : L₂ →ₗ⁅ℂ⁆ Module.End ℂ W)
    (u : UniversalEnvelopingAlgebra ℂ L) :
    UniversalEnvelopingAlgebra.lift ℂ (d.comp e) u =
      UniversalEnvelopingAlgebra.lift ℂ d (envelopingHom e u) := by
  have h : UniversalEnvelopingAlgebra.lift ℂ (d.comp e) =
      (UniversalEnvelopingAlgebra.lift ℂ d).comp (envelopingHom e) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    simp only [LieHom.comp_apply, UniversalEnvelopingAlgebra.lift_ι_apply, AlgHom.toLieHom_apply,
      AlgHom.comp_apply]
  exact DFunLike.congr_fun h u

/-- The enveloping algebra map of a Lie equivalence has a right inverse. -/
theorem envelopingHom_symm_apply (e : L ≃ₗ⁅ℂ⁆ L₂) (b : UniversalEnvelopingAlgebra ℂ L₂) :
    envelopingHom (e : L →ₗ⁅ℂ⁆ L₂) (envelopingHom (e.symm : L₂ →ₗ⁅ℂ⁆ L) b) = b := by
  have h : (envelopingHom (e : L →ₗ⁅ℂ⁆ L₂)).comp (envelopingHom (e.symm : L₂ →ₗ⁅ℂ⁆ L)) =
      AlgHom.id ℂ _ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    simp only [LieHom.comp_apply, UniversalEnvelopingAlgebra.lift_ι_apply, AlgHom.toLieHom_apply,
      AlgHom.comp_apply, LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply, AlgHom.id_apply]
  exact DFunLike.congr_fun h b

/-- The enveloping algebra map of a Lie equivalence carries the centre into the centre. -/
theorem envelopingHom_mem_center (e : L ≃ₗ⁅ℂ⁆ L₂) {z : UniversalEnvelopingAlgebra ℂ L}
    (hz : z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) :
    envelopingHom (e : L →ₗ⁅ℂ⁆ L₂) z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L₂) := by
  rw [Subalgebra.mem_center_iff] at hz ⊢
  intro b
  rw [← envelopingHom_symm_apply e b, ← map_mul, ← map_mul, hz]

/-- If an injective linear map intertwines `d₁` with `d₂ ∘ e`, an element of `U(L)` whose image
acts on `W` by a scalar acts on `V` by the same scalar. -/
theorem lift_eq_smul_one_of_intertwines (e : L →ₗ⁅ℂ⁆ L₂) (d₁ : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (d₂ : L₂ →ₗ⁅ℂ⁆ Module.End ℂ W) (f : V →ₗ[ℂ] W) (hf : ∀ Y x, f (d₁ Y x) = d₂ (e Y) (f x))
    (hinj : Function.Injective f) (u : UniversalEnvelopingAlgebra ℂ L) (c : ℂ)
    (h : UniversalEnvelopingAlgebra.lift ℂ d₂ (envelopingHom e u) = c • 1) :
    UniversalEnvelopingAlgebra.lift ℂ d₁ u = c • 1 := by
  ext x
  apply hinj
  rw [lift_apply_map_of_intertwines d₁ (d₂.comp e) f hf, lift_comp_apply, h]
  simp

end Map

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- A specified infinitesimal character pulls back along an injective intertwiner. -/
theorem HasSpecifiedInfinitesimalCharacter.of_injective
    {d₁ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
    {d₂ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W} (f : V →ₗ[ℂ] W)
    (hf : ∀ Y x, f (d₁ Y x) = d₂ Y (f x)) (hinj : Function.Injective f)
    {ξ : R.envelopingCenter →ₐ[ℂ] ℂ} (h : HasSpecifiedInfinitesimalCharacter R d₂ ξ) :
    HasSpecifiedInfinitesimalCharacter R d₁ ξ := by
  intro z
  ext x
  apply hinj
  rw [lift_apply_map_of_intertwines d₁ d₂ f hf, h z]
  simp

/-- A specified infinitesimal character pushes forward along a surjective intertwiner. -/
theorem HasSpecifiedInfinitesimalCharacter.of_surjective
    {d₁ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
    {d₂ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W} (f : V →ₗ[ℂ] W)
    (hf : ∀ Y x, f (d₁ Y x) = d₂ Y (f x)) (hsurj : Function.Surjective f)
    {ξ : R.envelopingCenter →ₐ[ℂ] ℂ} (h : HasSpecifiedInfinitesimalCharacter R d₁ ξ) :
    HasSpecifiedInfinitesimalCharacter R d₂ ξ := by
  intro z
  ext y
  obtain ⟨x, rfl⟩ := hsurj y
  rw [← lift_apply_map_of_intertwines d₁ d₂ f hf, h z]
  simp

end Enveloping

section KFinite

variable {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W]

/-- An intertwining linear map carries `K`-finite vectors to `K`-finite vectors. -/
theorem map_mem_kFiniteVectors_of_intertwines {ρ₁ : Representation ℂ G V}
    {ρ₂ : Representation ℂ G W} (f : V →ₗ[ℂ] W) (hf : ∀ g x, f (ρ₁ g x) = ρ₂ g (f x))
    (K : Subgroup G) {v : V} (hv : v ∈ Langlands.Archimedean.kFiniteVectors ρ₁ K) :
    f v ∈ Langlands.Archimedean.kFiniteVectors ρ₂ K := by
  have := (Langlands.Archimedean.mem_kFiniteVectors_iff _ _ _).mp hv
  refine (Langlands.Archimedean.mem_kFiniteVectors_iff _ _ _).mpr ?_
  have hr : Set.range (fun k : K => ρ₂ (k : G) (f v)) =
      f '' Set.range (fun k : K => ρ₁ (k : G) v) := by
    rw [← Set.range_comp]
    congr 1
    funext k
    exact (hf k v).symm
  rw [hr, Submodule.span_image]
  infer_instance

end KFinite

section Embedding

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) {π₁ : HilbertRepresentation G}
  {π₂ : HilbertRepresentation G}
  (T : π₁.Space →L[ℂ] π₂.Space) (hT : ∀ g x, T (π₁.action g x) = π₂.action g (T x))

/-- The restriction of an intertwining continuous linear map to the Harish-Chandra spaces. -/
def harishChandraSpaceMap : harishChandraSpace R π₁.toFrechet →ₗ[ℂ]
    harishChandraSpace R π₂.toFrechet :=
  T.toLinearMap.restrict fun _ hv =>
    FrechetRepresentation.map_mem_harishChandraSpace R (π₁ := π₁.toFrechet) (π₂ := π₂.toFrechet)
      T hT hv

@[simp] theorem coe_harishChandraSpaceMap (x : harishChandraSpace R π₁.toFrechet) :
    (harishChandraSpaceMap R T hT x).1 = T x.1 :=
  rfl

theorem harishChandraSpaceMap_injective (hinj : Function.Injective T) :
    Function.Injective (harishChandraSpaceMap R T hT) :=
  fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h))

/-- The restricted map intertwines the Lie algebra actions of any two Harish-Chandra
module structures. -/
theorem harishChandraSpaceMap_lie {ρ₁ : Representation ℂ R.maximalCompact
      (harishChandraSpace R π₁.toFrechet)}
    {dπ₁ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π₁.toFrechet)}
    {ρ₂ : Representation ℂ R.maximalCompact (harishChandraSpace R π₂.toFrechet)}
    {dπ₂ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π₂.toFrechet)}
    (h₁ : IsHarishChandraModuleOf R π₁.toFrechet ρ₁ dπ₁)
    (h₂ : IsHarishChandraModuleOf R π₂.toFrechet ρ₂ dπ₂)
    (Y : R.complexLieAlgebra) (x : harishChandraSpace R π₁.toFrechet) :
    harishChandraSpaceMap R T hT (dπ₁ Y x) = dπ₂ Y (harishChandraSpaceMap R T hT x) := by
  induction Y using TensorProduct.inductionOn with
  | tmul c X =>
    have hc : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul]
    congr 1
    apply Subtype.ext
    rw [coe_harishChandraSpaceMap, h₁.2.1 X x, h₂.2.1 X, coe_harishChandraSpaceMap]
    have h := FrechetRepresentation.iteratedLieDerivativeFrechet_map R (π₁ := π₁.toFrechet)
      (π₂ := π₂.toFrechet) T hT x.2.2 [X]
    exact h.symm
  | add Y Z hY hZ =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hY, hZ]

/-- A specified infinitesimal character of the target pulls back along an intertwining isometric
embedding. -/
theorem HasSpecifiedInfinitesimalCharacter.of_linearIsometry
    (ι : π₁.Space →ₗᵢ[ℂ] π₂.Space) (hι : ∀ g x, ι (π₁.action g x) = π₂.action g (ι x))
    {ρ₁ : Representation ℂ R.maximalCompact (harishChandraSpace R π₁.toFrechet)}
    {dπ₁ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π₁.toFrechet)}
    {ρ₂ : Representation ℂ R.maximalCompact (harishChandraSpace R π₂.toFrechet)}
    {dπ₂ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π₂.toFrechet)}
    (h₁ : IsHarishChandraModuleOf R π₁.toFrechet ρ₁ dπ₁)
    (h₂ : IsHarishChandraModuleOf R π₂.toFrechet ρ₂ dπ₂)
    {ξ : R.envelopingCenter →ₐ[ℂ] ℂ} (h : HasSpecifiedInfinitesimalCharacter R dπ₂ ξ) :
    HasSpecifiedInfinitesimalCharacter R dπ₁ ξ :=
  h.of_injective R (harishChandraSpaceMap R ι.toContinuousLinearMap hι)
    (harishChandraSpaceMap_lie R ι.toContinuousLinearMap hι h₁ h₂)
    (harishChandraSpaceMap_injective R ι.toContinuousLinearMap hι ι.injective)

end Embedding

section Module

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- If a module of a Hilbert representation `π₁` has an infinitesimal character, every
Harish-Chandra module structure on a Hilbert representation `π₂` embedded in `π₁` by an
intertwining isometry has it. -/
theorem GKModule.hasSpecifiedInfinitesimalCharacter_of_linearIsometry
    {X : GKModule R} {π₁ : HilbertRepresentation G} (hX : X.IsOfHilbertRepresentation π₁)
    {ξ : R.envelopingCenter →ₐ[ℂ] ℂ} (hξ : X.HasInfinitesimalCharacter ξ)
    {π₂ : HilbertRepresentation G} (ι : π₂.Space →ₗᵢ[ℂ] π₁.Space)
    (hι : ∀ g x, ι (π₂.action g x) = π₁.action g (ι x))
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π₂.toFrechet)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π₂.toFrechet)}
    (h : IsHarishChandraModuleOf R π₂.toFrechet ρ dπ) :
    HasSpecifiedInfinitesimalCharacter R dπ ξ := by
  obtain ⟨ρ₀, dπ₀, h₀, e, he⟩ := hX
  have h₀ξ : HasSpecifiedInfinitesimalCharacter R dπ₀ ξ :=
    HasSpecifiedInfinitesimalCharacter.of_surjective R e.toLinearMap he.2 e.surjective hξ
  exact HasSpecifiedInfinitesimalCharacter.of_linearIsometry R ι hι h h₀ h₀ξ

/-- If a module of a Hilbert representation has an infinitesimal character, every
Harish-Chandra module structure on the representation has it. -/
theorem GKModule.hasSpecifiedInfinitesimalCharacter_of_isOfHilbertRepresentation
    {X : GKModule R} {π : HilbertRepresentation G} (hX : X.IsOfHilbertRepresentation π)
    {ξ : R.envelopingCenter →ₐ[ℂ] ℂ} (hξ : X.HasInfinitesimalCharacter ξ)
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ) :
    HasSpecifiedInfinitesimalCharacter R dπ ξ :=
  GKModule.hasSpecifiedInfinitesimalCharacter_of_linearIsometry hX hξ LinearIsometry.id
    (fun _ _ => rfl) h

end Module

end Langlands.RealReductive
