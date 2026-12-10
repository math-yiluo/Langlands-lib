import Langlands.Representation.RealReductive.UnitaryGlobalizationStatement

/-!
# Transport of representations along intertwining isomorphisms
-/

noncomputable section

open Filter Topology
open scoped InnerProductSpace TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w₁ w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

namespace FrechetRepresentation

section Intertwining

variable {π₁ : FrechetRepresentation.{v, w₁} G} {π₂ : FrechetRepresentation.{v, w₂} G}

/-- A continuous linear intertwiner carries difference quotients to difference quotients, so
it carries a derivative `dπ₁(X) x = y` to the derivative `dπ₂(X) (L x) = L y`. -/
theorem hasLieDerivativeFrechet_map (L : π₁.Space →L[ℂ] π₂.Space)
    (hL : ∀ (g : G) (x : π₁.Space), L (π₁.action g x) = π₂.action g (L x))
    {X : R.lieAlgebra} {x y : π₁.Space} (h : HasLieDerivativeFrechet R π₁ X x y) :
    HasLieDerivativeFrechet R π₂ X (L x) (L y) := by
  unfold HasLieDerivativeFrechet at h ⊢
  refine ((L.continuous.tendsto y).comp h).congr fun t => ?_
  change L (((t⁻¹ : ℝ) : ℂ) • (π₁.action (R.exp (t • X)) x - x)) =
    ((t⁻¹ : ℝ) : ℂ) • (π₂.action (R.exp (t • X)) (L x) - L x)
  rw [map_smul, map_sub, hL]

/-- On a smooth vector, the iterated derivatives commute with a continuous linear
intertwiner. -/
theorem iteratedLieDerivativeFrechet_map (L : π₁.Space →L[ℂ] π₂.Space)
    (hL : ∀ (g : G) (x : π₁.Space), L (π₁.action g x) = π₂.action g (L x))
    {x : π₁.Space} (hx : x ∈ smoothVectorsFrechet R π₁) (Xs : List R.lieAlgebra) :
    iteratedLieDerivativeFrechet R π₂ Xs (L x) = L (iteratedLieDerivativeFrechet R π₁ Xs x) := by
  have hx' := (mem_smoothVectorsFrechet_iff R π₁ x).1 hx
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
    rw [iteratedLieDerivativeFrechet_cons, ih]
    exact (hasLieDerivativeFrechet_map R L hL ((hx' Xs).1 X)).lieDerivativeFrechet_eq

/-- A continuous linear intertwiner maps smooth vectors to smooth vectors. -/
theorem map_mem_smoothVectorsFrechet (L : π₁.Space →L[ℂ] π₂.Space)
    (hL : ∀ (g : G) (x : π₁.Space), L (π₁.action g x) = π₂.action g (L x))
    {x : π₁.Space} (hx : x ∈ smoothVectorsFrechet R π₁) :
    L x ∈ smoothVectorsFrechet R π₂ := by
  have hx' := (mem_smoothVectorsFrechet_iff R π₁ x).1 hx
  rw [mem_smoothVectorsFrechet_iff]
  intro Xs
  refine ⟨fun X => ?_, ?_⟩
  · rw [iteratedLieDerivativeFrechet_map R L hL hx, iteratedLieDerivativeFrechet_map R L hL hx]
    exact hasLieDerivativeFrechet_map R L hL ((hx' Xs).1 X)
  · rw [iteratedLieDerivativeFrechet_map R L hL hx]
    simp_rw [← hL]
    exact L.continuous.comp (hx' Xs).2

/-- On a smooth vector, the derivative commutes with a continuous linear intertwiner. -/
theorem lieDerivativeFrechet_map (L : π₁.Space →L[ℂ] π₂.Space)
    (hL : ∀ (g : G) (x : π₁.Space), L (π₁.action g x) = π₂.action g (L x))
    {x : π₁.Space} (hx : x ∈ smoothVectorsFrechet R π₁) (X : R.lieAlgebra) :
    lieDerivativeFrechet R π₂ X (L x) = L (lieDerivativeFrechet R π₁ X x) :=
  (hasLieDerivativeFrechet_map R L hL
    (((mem_smoothVectorsFrechet_iff R π₁ x).1 hx []).1 X)).lieDerivativeFrechet_eq

omit [IsTopologicalGroup G] in
/-- A linear intertwiner maps `K`-finite vectors to `K`-finite vectors, for any subgroup `K`. -/
theorem map_mem_kFiniteVectors (L : π₁.Space →L[ℂ] π₂.Space)
    (hL : ∀ (g : G) (x : π₁.Space), L (π₁.action g x) = π₂.action g (L x))
    (K : Subgroup G) {x : π₁.Space}
    (hx : x ∈ Langlands.Archimedean.kFiniteVectors π₁.linearRepresentation K) :
    L x ∈ Langlands.Archimedean.kFiniteVectors π₂.linearRepresentation K := by
  rw [Langlands.Archimedean.mem_kFiniteVectors_iff] at hx ⊢
  have hrange : (Set.range fun k : K => π₂.linearRepresentation (k : G) (L x)) =
      (L : π₁.Space →ₗ[ℂ] π₂.Space) ''
        Set.range fun k : K => π₁.linearRepresentation (k : G) x := by
    rw [← Set.range_comp]
    congr 1
    funext k
    exact (hL (k : G) x).symm
  rw [hrange, Submodule.span_image]
  have := hx
  infer_instance

/-- A continuous linear intertwiner maps the Harish-Chandra space into the Harish-Chandra
space. -/
theorem map_mem_harishChandraSpace (L : π₁.Space →L[ℂ] π₂.Space)
    (hL : ∀ (g : G) (x : π₁.Space), L (π₁.action g x) = π₂.action g (L x))
    {x : π₁.Space} (hx : x ∈ harishChandraSpace R π₁) :
    L x ∈ harishChandraSpace R π₂ := by
  rw [mem_harishChandraSpace_iff] at hx ⊢
  exact ⟨map_mem_kFiniteVectors L hL R.maximalCompact hx.1,
    map_mem_smoothVectorsFrechet R L hL hx.2⟩

omit [IsTopologicalGroup G] in
/-- The inverse of an intertwining continuous linear equivalence intertwines. -/
theorem symm_intertwines (L : π₁.Space ≃L[ℂ] π₂.Space)
    (hL : ∀ (g : G) (x : π₁.Space), L (π₁.action g x) = π₂.action g (L x))
    (g : G) (y : π₂.Space) : L.symm (π₂.action g y) = π₁.action g (L.symm y) := by
  apply L.injective
  rw [ContinuousLinearEquiv.apply_symm_apply, hL, ContinuousLinearEquiv.apply_symm_apply]

/-- An intertwining continuous linear equivalence restricts to a linear equivalence of the
Harish-Chandra spaces. -/
def harishChandraSpaceEquivOfIntertwining (L : π₁.Space ≃L[ℂ] π₂.Space)
    (hL : ∀ (g : G) (x : π₁.Space), L (π₁.action g x) = π₂.action g (L x)) :
    harishChandraSpace R π₁ ≃ₗ[ℂ] harishChandraSpace R π₂ where
  toFun x := ⟨L x.1, map_mem_harishChandraSpace R (L : π₁.Space →L[ℂ] π₂.Space) hL x.2⟩
  invFun y := ⟨L.symm y.1, map_mem_harishChandraSpace R (L.symm : π₂.Space →L[ℂ] π₁.Space)
    (symm_intertwines L hL) y.2⟩
  map_add' x y := Subtype.ext (map_add L x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul L c x.1)
  left_inv x := Subtype.ext (L.symm_apply_apply x.1)
  right_inv y := Subtype.ext (L.apply_symm_apply y.1)

@[simp]
theorem coe_harishChandraSpaceEquivOfIntertwining (L : π₁.Space ≃L[ℂ] π₂.Space)
    (hL : ∀ (g : G) (x : π₁.Space), L (π₁.action g x) = π₂.action g (L x))
    (x : harishChandraSpace R π₁) :
    (harishChandraSpaceEquivOfIntertwining R L hL x : π₂.Space) = L x.1 :=
  rfl

end Intertwining

end FrechetRepresentation

namespace HilbertRepresentation

section Intertwining

variable {H₁ : HilbertRepresentation.{v, w₁} G} {H₂ : HilbertRepresentation.{v, w₂} G}

omit [IsTopologicalGroup G] in
/-- Unitarity passes along an intertwining linear isometric equivalence. -/
theorem IsUnitary.of_linearIsometryEquiv (L : H₁.Space ≃ₗᵢ[ℂ] H₂.Space)
    (hL : ∀ (g : G) (x : H₁.Space), L (H₁.action g x) = H₂.action g (L x))
    (h : H₁.IsUnitary) : H₂.IsUnitary := by
  intro g x y
  obtain ⟨x, rfl⟩ := L.surjective x
  obtain ⟨y, rfl⟩ := L.surjective y
  rw [← hL, ← hL, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, h]

end Intertwining

section Transport

variable (H : HilbertRepresentation.{v, w₁} G) {E : Type w₂} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The **transport** of `H` along a linear isometric equivalence `L` of its space onto `E`:
the representation `g ↦ L ∘ H(g) ∘ L⁻¹` on `E`. -/
def transport (L : H.Space ≃ₗᵢ[ℂ] E) : HilbertRepresentation.{v, w₂} G where
  Space := E
  action :=
    { toFun := fun g => (L.toContinuousLinearEquiv : H.Space →L[ℂ] E).comp
        ((H.action g).comp (L.symm.toContinuousLinearEquiv : E →L[ℂ] H.Space))
      map_one' := by
        ext x
        simp
      map_mul' := fun g h => by
        ext x
        simp }
  continuous_action := by
    change Continuous fun p : G × E => L (H.action p.1 (L.symm p.2))
    exact L.continuous.comp (H.continuous_action.comp
      (continuous_fst.prodMk (L.symm.continuous.comp continuous_snd)))

omit [IsTopologicalGroup G] in
@[simp]
theorem transport_action_apply (L : H.Space ≃ₗᵢ[ℂ] E) (g : G) (x : E) :
    (H.transport L).action g x = L (H.action g (L.symm x)) :=
  rfl

/-- `L`, regarded as an isometry from the space of `H` onto the space of its transport. -/
def transportEquiv (L : H.Space ≃ₗᵢ[ℂ] E) : H.Space ≃ₗᵢ[ℂ] (H.transport L).Space := L

omit [IsTopologicalGroup G] in
/-- `L` intertwines `H` with its transport. -/
theorem transportEquiv_intertwines (L : H.Space ≃ₗᵢ[ℂ] E) (g : G) (x : H.Space) :
    H.transportEquiv L (H.action g x) = (H.transport L).action g (H.transportEquiv L x) := by
  change L (H.action g x) = L (H.action g (L.symm (L x)))
  rw [LinearIsometryEquiv.symm_apply_apply]

omit [IsTopologicalGroup G] in
/-- The inverse of `L` intertwines the transport of `H` with `H`. -/
theorem transportEquiv_symm_intertwines (L : H.Space ≃ₗᵢ[ℂ] E) (g : G)
    (z : (H.transport L).Space) :
    (H.transportEquiv L).symm ((H.transport L).action g z) =
      H.action g ((H.transportEquiv L).symm z) := by
  change L.symm (L (H.action g (L.symm z))) = H.action g (L.symm z)
  exact L.symm_apply_apply _

omit [IsTopologicalGroup G] in
/-- The transport of a unitary representation is unitary. -/
theorem IsUnitary.transport {H : HilbertRepresentation.{v, w₁} G} (h : H.IsUnitary)
    (L : H.Space ≃ₗᵢ[ℂ] E) : (H.transport L).IsUnitary :=
  IsUnitary.of_linearIsometryEquiv (H.transportEquiv L) (H.transportEquiv_intertwines L) h

end Transport

end HilbertRepresentation

section GKTransport

variable {K : Type*} [Group K] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {V : Type w} [AddCommGroup V] [Module ℂ V] {W : Type w₁} [AddCommGroup W] [Module ℂ W]

/-- The representation `k ↦ e ∘ ρ(k) ∘ e⁻¹` on `W`, transported from `ρ` along a linear
equivalence `e : V ≃ W`. -/
def conjRepresentation (e : V ≃ₗ[ℂ] W) (ρ : Representation ℂ K V) : Representation ℂ K W where
  toFun k := e.toLinearMap ∘ₗ ρ k ∘ₗ e.symm.toLinearMap
  map_one' := by
    ext w
    simp
  map_mul' k l := by
    ext w
    simp

@[simp]
theorem conjRepresentation_apply (e : V ≃ₗ[ℂ] W) (ρ : Representation ℂ K V) (k : K) (w : W) :
    conjRepresentation e ρ k w = e (ρ k (e.symm w)) :=
  rfl

/-- The Lie algebra action `X ↦ e ∘ π(X) ∘ e⁻¹` on `W`, transported from `π` along a linear
equivalence `e : V ≃ W`. -/
def conjLieHom (e : V ≃ₗ[ℂ] W) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) : L →ₗ⁅ℂ⁆ Module.End ℂ W :=
  e.lieConj.toLieHom.comp π

@[simp]
theorem conjLieHom_apply (e : V ≃ₗ[ℂ] W) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (X : L) (w : W) :
    conjLieHom e π X w = e (π X (e.symm w)) :=
  rfl

/-- The form `(x, y) ↦ b(e⁻¹ x, e⁻¹ y)` on `W`, invariant under `conjRepresentation e ρ`: the
pullback of `b` along the injective intertwiner `e⁻¹`. -/
def conjInvariantPositiveForm (e : V ≃ₗ[ℂ] W) {ρ : Representation ℂ K V}
    (b : Langlands.InvariantPositiveForm ρ) :
    Langlands.InvariantPositiveForm (conjRepresentation e ρ) :=
  b.comap (e.symm.toLinearMap.intertwiningMap_of_isIntertwiningMap (conjRepresentation e ρ) ρ
    fun k w => by simp) e.symm.injective

@[simp]
theorem conjInvariantPositiveForm_inner (e : V ≃ₗ[ℂ] W) {ρ : Representation ℂ K V}
    (b : Langlands.InvariantPositiveForm ρ) (x y : W) :
    (conjInvariantPositiveForm e b).inner x y = b.inner (e.symm x) (e.symm y) :=
  rfl

/-- The `(𝔤, K)`-module conditions pass along a linear equivalence. -/
theorem isGKModule_conj (P : Langlands.Archimedean.HarishChandraPair K L) [TopologicalSpace K]
    {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} (e : V ≃ₗ[ℂ] W)
    (h : P.IsGKModule ρ π) : P.IsGKModule (conjRepresentation e ρ) (conjLieHom e π) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun w => ?_, fun w ℓ => ?_, fun γ X hγ w ℓ => ?_, fun k X w => ?_⟩
  · have hspan : Langlands.FiniteVectors.orbitSpan (conjRepresentation e ρ) w =
        (Langlands.FiniteVectors.orbitSpan ρ (e.symm w)).map e.toLinearMap := by
      rw [Langlands.FiniteVectors.orbitSpan, Langlands.FiniteVectors.orbitSpan,
        Submodule.map_span, ← Set.range_comp]
      rfl
    have := h1 (e.symm w)
    unfold Langlands.FiniteVectors.IsFiniteVector at this ⊢
    rw [hspan]
    infer_instance
  · exact h2 (e.symm w) (ℓ ∘ₗ e.toLinearMap)
  · exact h3 γ X hγ (e.symm w) (ℓ ∘ₗ e.toLinearMap)
  · simp only [conjRepresentation_apply, conjLieHom_apply, LinearEquiv.symm_apply_apply, h4]

/-- Admissibility passes along a linear equivalence: `T ↦ e⁻¹ ∘ T` maps the `K`-intertwiners
into `conjRepresentation e ρ` into the `K`-intertwiners into `ρ`, injectively. -/
theorem isAdmissibleGKModule_conj [TopologicalSpace K] {ρ : Representation ℂ K V}
    (e : V ≃ₗ[ℂ] W) (h : Langlands.Archimedean.IsAdmissibleGKModule ρ) :
    Langlands.Archimedean.IsAdmissibleGKModule (conjRepresentation e ρ) := by
  intro d τ hτ
  have := h d τ hτ
  let Φ : ((Fin d → ℂ) →ₗ[ℂ] V) →ₗ[ℂ] ((Fin d → ℂ) →ₗ[ℂ] W) :=
    LinearMap.llcomp ℂ (Fin d → ℂ) V W e.toLinearMap
  have hle : Langlands.Archimedean.gkIntertwiners (conjRepresentation e ρ) d τ ≤
      (Langlands.Archimedean.gkIntertwiners ρ d τ).map Φ := by
    intro T hT
    refine Submodule.mem_map.2 ⟨e.symm.toLinearMap ∘ₗ T, fun k x => ?_, ?_⟩
    · have hTk : T (Matrix.mulVec (τ k) x) = e (ρ k (e.symm (T x))) := hT k x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hTk, LinearEquiv.symm_apply_apply]
    · ext x
      simp [Φ]
  exact Submodule.finiteDimensional_of_le hle

/-- Finite generation passes along a linear equivalence. -/
theorem isFinitelyGeneratedGKModule_conj {ρ : Representation ℂ K V}
    {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} (e : V ≃ₗ[ℂ] W) (h : IsFinitelyGeneratedGKModule ρ π) :
    IsFinitelyGeneratedGKModule (conjRepresentation e ρ) (conjLieHom e π) := by
  obtain ⟨s, hs, hgen⟩ := h
  refine ⟨e '' s, hs.image e, fun U hsU hρU hπU => ?_⟩
  have hcomap : U.comap e.toLinearMap = ⊤ := by
    refine hgen _ (fun x hx => hsU ⟨x, hx, rfl⟩) (fun k x hx => ?_) (fun Y x hx => ?_)
    · simpa using hρU k (e x) hx
    · simpa using hπU Y (e x) hx
  rw [eq_top_iff]
  intro w _
  have hw : e.symm w ∈ U.comap e.toLinearMap := hcomap ▸ Submodule.mem_top
  simpa using hw

end GKTransport

section Globalization

variable {V : Type w} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ R.maximalCompact V} {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
  {b : Langlands.InvariantPositiveForm ρ}

open FrechetRepresentation HilbertRepresentation in
/-- A unitary globalization passes along an intertwining linear isometric equivalence. -/
theorem IsUnitaryGlobalization.of_linearIsometryEquiv
    {H₁ H₂ : HilbertRepresentation.{v, w} G}
    {e : V ≃ₗ[ℂ] harishChandraSpace R H₁.toFrechet}
    (h : IsUnitaryGlobalization R ρ π b H₁ e) (L : H₁.Space ≃ₗᵢ[ℂ] H₂.Space)
    (hL : ∀ (g : G) (x : H₁.Space), L (H₁.action g x) = H₂.action g (L x)) :
    IsUnitaryGlobalization R ρ π b H₂
      (e.trans (harishChandraSpaceEquivOfIntertwining R
        (π₁ := H₁.toFrechet) (π₂ := H₂.toFrechet) L.toContinuousLinearEquiv hL)) := by
  obtain ⟨hU, hK, hD, hI⟩ := h
  refine ⟨IsUnitary.of_linearIsometryEquiv L hL hU, fun k x => ?_, fun Y x => ?_, fun x y => ?_⟩
  · change L (e (ρ k x) : H₁.toFrechet.Space) = H₂.action (k : G) (L (e x : H₁.toFrechet.Space))
    rw [hK k x]
    exact hL (k : G) _
  · change L (e (π ((1 : ℂ) ⊗ₜ[ℝ] Y) x) : H₁.toFrechet.Space) =
      lieDerivativeFrechet R H₂.toFrechet Y (L (e x : H₁.toFrechet.Space))
    rw [hD Y x]
    exact (lieDerivativeFrechet_map R (π₁ := H₁.toFrechet) (π₂ := H₂.toFrechet)
      (L.toContinuousLinearEquiv : H₁.Space →L[ℂ] H₂.Space) hL (e x).2.2 Y).symm
  · change ⟪L (e x : H₁.toFrechet.Space), L (e y : H₁.toFrechet.Space)⟫_ℂ = b.inner x y
    exact (L.inner_map_map (e x).1 (e y).1).trans (hI x y)

/-- The conditions of `IsUnitaryGlobalization` for a Hilbert representation `H` whose space lies
in an arbitrary universe, not necessarily that of `V`: `H` is unitary, and `e` carries `ρ(k)` to
`H(k)`, `π(1 ⊗ Y)` to the derivative `lieDerivativeFrechet R H.toFrechet Y`, and `b` to the inner
product. -/
def IsUnitaryGlobalization' (ρ : Representation ℂ R.maximalCompact V)
    (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (b : Langlands.InvariantPositiveForm ρ)
    (H : HilbertRepresentation.{v, w₁} G) (e : V ≃ₗ[ℂ] harishChandraSpace R H.toFrechet) :
    Prop :=
  H.IsUnitary ∧
  (∀ (k : R.maximalCompact) (x : V),
    (e (ρ k x) : H.toFrechet.Space) = H.toFrechet.action (k : G) (e x)) ∧
  (∀ (Y : R.lieAlgebra) (x : V),
    (e (π ((1 : ℂ) ⊗ₜ[ℝ] Y) x) : H.toFrechet.Space) =
      lieDerivativeFrechet R H.toFrechet Y (e x)) ∧
  ∀ x y : V, @inner ℂ H.Space _ (e x : H.toFrechet.Space) (e y : H.toFrechet.Space) =
    b.inner x y

/-- For a Hilbert representation in the universe of `V`, `IsUnitaryGlobalization'` is
`IsUnitaryGlobalization`. -/
theorem isUnitaryGlobalization'_iff {H : HilbertRepresentation.{v, w} G}
    {e : V ≃ₗ[ℂ] harishChandraSpace R H.toFrechet} :
    IsUnitaryGlobalization' R ρ π b H e ↔ IsUnitaryGlobalization R ρ π b H e :=
  Iff.rfl

open FrechetRepresentation HilbertRepresentation in
/-- The conditions of a unitary globalization pass along a linear equivalence `eV : V ≃ W` of
the module (with `(ρ, π, b)` transported by `conjRepresentation`, `conjLieHom` and
`conjInvariantPositiveForm`) and an intertwining linear isometric equivalence `L` of the Hilbert
spaces. -/
theorem IsUnitaryGlobalization'.conj {W : Type w₂} [AddCommGroup W] [Module ℂ W]
    (eV : V ≃ₗ[ℂ] W) {H₁ : HilbertRepresentation.{v, w₁} G}
    {H₂ : HilbertRepresentation.{v, w₂} G} {e : V ≃ₗ[ℂ] harishChandraSpace R H₁.toFrechet}
    (h : IsUnitaryGlobalization' R ρ π b H₁ e) (L : H₁.Space ≃ₗᵢ[ℂ] H₂.Space)
    (hL : ∀ (g : G) (x : H₁.Space), L (H₁.action g x) = H₂.action g (L x)) :
    IsUnitaryGlobalization' R (conjRepresentation eV ρ) (conjLieHom eV π)
      (conjInvariantPositiveForm eV b) H₂
      (eV.symm.trans (e.trans (harishChandraSpaceEquivOfIntertwining R
        (π₁ := H₁.toFrechet) (π₂ := H₂.toFrechet) L.toContinuousLinearEquiv hL))) := by
  obtain ⟨hU, hK, hD, hI⟩ := h
  refine ⟨IsUnitary.of_linearIsometryEquiv L hL hU, fun k x => ?_, fun Y x => ?_, fun x y => ?_⟩
  · change L (e (eV.symm (eV (ρ k (eV.symm x)))) : H₁.toFrechet.Space) =
      H₂.action (k : G) (L (e (eV.symm x) : H₁.toFrechet.Space))
    rw [LinearEquiv.symm_apply_apply, hK k]
    exact hL (k : G) _
  · change L (e (eV.symm (eV (π ((1 : ℂ) ⊗ₜ[ℝ] Y) (eV.symm x)))) : H₁.toFrechet.Space) =
      lieDerivativeFrechet R H₂.toFrechet Y (L (e (eV.symm x) : H₁.toFrechet.Space))
    rw [LinearEquiv.symm_apply_apply, hD Y]
    exact (lieDerivativeFrechet_map R (π₁ := H₁.toFrechet) (π₂ := H₂.toFrechet)
      (L.toContinuousLinearEquiv : H₁.Space →L[ℂ] H₂.Space) hL (e (eV.symm x)).2.2 Y).symm
  · exact (L.inner_map_map (e (eV.symm x)).1 (e (eV.symm y)).1).trans (hI _ _)

end Globalization

/-- The inner product of `E` on `ULift E`. -/
@[instance_reducible]
private def uliftInnerProductSpace (E : Type w₁) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] : InnerProductSpace ℂ (ULift.{w₂} E) where
  toNormedSpace := ULift.normedSpace
  inner x y := inner ℂ x.down y.down
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.down y.down
  add_left x y z := InnerProductSpace.add_left x.down y.down z.down
  smul_left x y c := InnerProductSpace.smul_left x.down y.down c

section Uniqueness

variable {V : Type w} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ R.maximalCompact V} {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
  {b : Langlands.InvariantPositiveForm ρ}

open HilbertRepresentation in
/-- **Uniqueness of unitary globalizations across universes.** From the uniqueness clause of
`UnitaryGlobalizationStatement` in the universe `max w w₁ w₂`: two unitary globalizations
`(H₁, e₁)` and `(H₂, e₂)` of an admissible finitely generated `(𝔤, K)`-module `(ρ, π)` on
`V : Type w` with a skew invariant positive form `b`, where `H₁` and `H₂` have spaces in
arbitrary universes `w₁` and `w₂`, are related by a unitary isomorphism `U` with
`U H₁(g) = H₂(g) U` and `U (e₁ x) = e₂ x`. The proof lifts `V`, `H₁` and `H₂` to `ULift`. -/
theorem exists_linearIsometryEquiv_of_isUnitaryGlobalization'
    (hUG : UnitaryGlobalizationStatement.{u, v, max w w₁ w₂})
    (hGK : R.IsGKModule ρ π) (hadm : Langlands.Archimedean.IsAdmissibleGKModule ρ)
    (hfg : IsFinitelyGeneratedGKModule ρ π)
    (hskew : ∀ (Y : R.lieAlgebra) (x y : V),
      b.inner (π ((1 : ℂ) ⊗ₜ[ℝ] Y) x) y + b.inner x (π ((1 : ℂ) ⊗ₜ[ℝ] Y) y) = 0)
    {H₁ : HilbertRepresentation.{v, w₁} G} {H₂ : HilbertRepresentation.{v, w₂} G}
    {e₁ : V ≃ₗ[ℂ] harishChandraSpace R H₁.toFrechet}
    {e₂ : V ≃ₗ[ℂ] harishChandraSpace R H₂.toFrechet}
    (h₁ : IsUnitaryGlobalization' R ρ π b H₁ e₁) (h₂ : IsUnitaryGlobalization' R ρ π b H₂ e₂) :
    ∃ U : H₁.Space ≃ₗᵢ[ℂ] H₂.Space,
      (∀ (g : G) (y : H₁.Space), U (H₁.action g y) = H₂.action g (U y)) ∧
      ∀ x : V, U ((e₁ x : H₁.toFrechet.Space) : H₁.Space) =
        ((e₂ x : H₂.toFrechet.Space) : H₂.Space) := by
  let := uliftInnerProductSpace.{w₁, max w w₂} H₁.Space
  let := uliftInnerProductSpace.{w₂, max w w₁} H₂.Space
  let L₁ : H₁.Space ≃ₗᵢ[ℂ] ULift.{max w w₂} H₁.Space :=
    (LinearIsometryEquiv.ulift ℂ H₁.Space).symm
  let L₂ : H₂.Space ≃ₗᵢ[ℂ] ULift.{max w w₁} H₂.Space :=
    (LinearIsometryEquiv.ulift ℂ H₂.Space).symm
  let eV : V ≃ₗ[ℂ] ULift.{max w₁ w₂} V := ULift.moduleEquiv.symm
  have h₁' := h₁.conj R eV (H₁.transportEquiv L₁) (H₁.transportEquiv_intertwines L₁)
  have h₂' := h₂.conj R eV (H₂.transportEquiv L₂) (H₂.transportEquiv_intertwines L₂)
  obtain ⟨U, hU, he⟩ := (hUG 𝔸 G R (ULift.{max w₁ w₂} V) (conjRepresentation eV ρ)
    (conjLieHom eV π) (isGKModule_conj R.harishChandraPair eV hGK)
    (isAdmissibleGKModule_conj eV hadm) (isFinitelyGeneratedGKModule_conj eV hfg)
    (conjInvariantPositiveForm eV b)
    (fun Y x y => by simpa using hskew Y (eV.symm x) (eV.symm y))).2
    (H₁.transport L₁) (H₂.transport L₂) _ _ h₁' h₂'
  refine ⟨(H₁.transportEquiv L₁).trans (U.trans (H₂.transportEquiv L₂).symm),
    fun g y => ?_, fun x => ?_⟩
  · simp only [LinearIsometryEquiv.trans_apply]
    rw [transportEquiv_intertwines, hU, transportEquiv_symm_intertwines]
  · have hx : U (H₁.transportEquiv L₁ (e₁ x : H₁.toFrechet.Space)) =
        H₂.transportEquiv L₂ (e₂ x : H₂.toFrechet.Space) := he (eV x)
    exact (congrArg (H₂.transportEquiv L₂).symm hx).trans
      ((H₂.transportEquiv L₂).symm_apply_apply _)

end Uniqueness

end Langlands.RealReductive
