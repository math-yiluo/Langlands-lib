import Langlands.Representation.Induction.ClosedSemidirect
import Langlands.Representation.Aubert.General.Conjugation
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors

/-! # Smooth induction across group and module isomorphisms

Smooth induction is transported along a topological group isomorphism `θ : H ≃ₜ* G`, an
isomorphism `e : Q ≃* P` of the inducing subgroups compatible with `θ`, and a linear isomorphism
`L : W ≃ₗ[R] V` of the inducing modules intertwining the two inducing actions: a smooth induced
function `f` on `G` goes to `x ↦ L⁻¹ (f (θ x))`. The groups and the modules may lie in four
different universes. For closed semidirect triples corresponding under `θ`, the Haar modulus,
the projection to the Levi factor and normalized induction with the trivial radical character
are transported in the same way.
-/

noncomputable section

namespace Langlands.Induction

universe uR uG uH uV uW

variable {R : Type uR} {G : Type uG} {H : Type uH} {V : Type uV} {W : Type uW}
variable [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
variable {P : Subgroup G} {Q : Subgroup H}
variable {σ : Representation R P V} {τ : Representation R Q W}

/-- Precomposition with `θ` and postcomposition with `L⁻¹` transport covariance and a uniform
open right stabilizer. -/
def transportSmoothFunctionEquiv (θ : H ≃ₜ* G) (e : Q ≃* P) (L : W ≃ₗ[R] V)
    (he : ∀ q : Q, (e q : G) = θ (q : H))
    (hστ : ∀ (q : Q) (w : W), σ (e q) (L w) = L (τ q w))
    (f : SmoothFunctions P σ) : SmoothFunctions Q τ :=
  ⟨⟨fun x => L.symm (eval P σ f (θ x)), by
    intro q x
    change L.symm (eval P σ f (θ ((q : H) * x))) = τ q (L.symm (eval P σ f (θ x)))
    rw [map_mul, ← he q]
    have hf : eval P σ f ((e q : G) * θ x) = σ (e q) (eval P σ f (θ x)) := f.1.2 (e q) (θ x)
    rw [hf]
    apply L.injective
    rw [LinearEquiv.apply_symm_apply, ← hστ, LinearEquiv.apply_symm_apply]⟩, by
    obtain ⟨K, hK⟩ := f.property
    refine ⟨K.comap θ.toMonoidHom θ.continuous, ?_⟩
    intro k
    apply Subtype.ext
    funext x
    change L.symm (eval P σ f (θ (x * (k : H)))) = L.symm (eval P σ f (θ x))
    rw [map_mul]
    exact congrArg (fun φ : EquivariantFunctions P σ => L.symm (φ.1 (θ x)))
      (hK ⟨θ (k : H), k.property⟩)⟩

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
private theorem transport_symm_subgroup (θ : H ≃ₜ* G) (e : Q ≃* P)
    (he : ∀ q : Q, (e q : G) = θ (q : H)) (p : P) :
    (e.symm p : H) = θ.symm (p : G) := by
  apply θ.injective
  rw [← he, e.apply_symm_apply, θ.apply_symm_apply]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
private theorem transport_symm_rep (e : Q ≃* P) (L : W ≃ₗ[R] V)
    (hστ : ∀ (q : Q) (w : W), σ (e q) (L w) = L (τ q w)) (p : P) (v : V) :
    τ (e.symm p) (L.symm v) = L.symm (σ p v) := by
  apply L.injective
  rw [← hστ, e.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Smooth induction transported along a group isomorphism and a module isomorphism. -/
def transportSmoothInducedEquiv (θ : H ≃ₜ* G) (e : Q ≃* P) (L : W ≃ₗ[R] V)
    (he : ∀ q : Q, (e q : G) = θ (q : H))
    (hστ : ∀ (q : Q) (w : W), σ (e q) (L w) = L (τ q w)) :
    Representation.Equiv ((smoothInduced P σ).comp θ.toMonoidHom) (smoothInduced Q τ) where
  toFun := transportSmoothFunctionEquiv θ e L he hστ
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact map_add L.symm (eval P σ f (θ x)) (eval P σ g (θ x))
  map_smul' c f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact map_smul L.symm c (eval P σ f (θ x))
  invFun := transportSmoothFunctionEquiv θ.symm e.symm L.symm
    (transport_symm_subgroup θ e he) (transport_symm_rep e L hστ)
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change L.symm.symm (L.symm (eval P σ f (θ (θ.symm x)))) = eval P σ f x
    rw [θ.apply_symm_apply]
    exact L.apply_symm_apply _
  right_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change L.symm (L.symm.symm (eval Q τ h (θ.symm (θ x)))) = eval Q τ h x
    rw [θ.symm_apply_apply]
    exact L.symm_apply_apply _
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change L.symm (eval P σ f (θ x * θ g)) = L.symm (eval P σ f (θ (x * g)))
    rw [map_mul]

@[simp]
theorem transportSmoothInducedEquiv_eval (θ : H ≃ₜ* G) (e : Q ≃* P) (L : W ≃ₗ[R] V)
    (he : ∀ q : Q, (e q : G) = θ (q : H))
    (hστ : ∀ (q : Q) (w : W), σ (e q) (L w) = L (τ q w))
    (f : SmoothFunctions P σ) (x : H) :
    eval Q τ (transportSmoothInducedEquiv θ e L he hστ f) x = L.symm (eval P σ f (θ x)) := rfl

@[simp]
theorem transportSmoothInducedEquiv_symm_eval (θ : H ≃ₜ* G) (e : Q ≃* P) (L : W ≃ₗ[R] V)
    (he : ∀ q : Q, (e q : G) = θ (q : H))
    (hστ : ∀ (q : Q) (w : W), σ (e q) (L w) = L (τ q w))
    (h : SmoothFunctions Q τ) (x : G) :
    eval P σ ((transportSmoothInducedEquiv θ e L he hστ).symm h) x =
      L (eval Q τ h (θ.symm x)) := rfl

end Langlands.Induction

namespace Langlands.ClosedSemidirect

open CategoryTheory

universe uG uH uV uW

section Subgroups

variable {G : Type uG} {H : Type uH} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

/-- Restriction of a topological group isomorphism to corresponding subgroups. -/
def transportSubgroupEquiv (θ : G ≃ₜ* H) {A : Subgroup G} {B : Subgroup H}
    (h : ∀ x : G, x ∈ A ↔ θ x ∈ B) : A ≃ₜ* B where
  toFun x := ⟨θ x, (h x).mp x.property⟩
  invFun x := ⟨θ.symm x, (h _).mpr (by simp)⟩
  left_inv x := Subtype.ext (θ.symm_apply_apply x)
  right_inv x := Subtype.ext (θ.apply_symm_apply x)
  map_mul' x y := Subtype.ext (θ.map_mul x y)
  continuous_toFun := (θ.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (θ.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp]
theorem transportSubgroupEquiv_apply (θ : G ≃ₜ* H) {A : Subgroup G} {B : Subgroup H}
    (h : ∀ x : G, x ∈ A ↔ θ x ∈ B) (x : A) :
    (transportSubgroupEquiv θ h x : H) = θ (x : G) := rfl

@[simp]
theorem transportSubgroupEquiv_symm_apply (θ : G ≃ₜ* H) {A : Subgroup G} {B : Subgroup H}
    (h : ∀ x : G, x ∈ A ↔ θ x ∈ B) (x : B) :
    ((transportSubgroupEquiv θ h).symm x : G) = θ.symm (x : H) := rfl

end Subgroups

section Modulus

variable {G : Type uG} {H : Type uH} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [LocallyCompactSpace G] [LocallyCompactSpace H]
  {U M : Subgroup G} {U' M' : Subgroup H}

/-- The Haar modulus of conjugation on corresponding closed subgroups is preserved. -/
theorem closedRestrictCharacter_transport (θ : G ≃ₜ* H)
    (hUU' : ∀ x : G, x ∈ U ↔ θ x ∈ U') (hMM' : ∀ x : G, x ∈ M ↔ θ x ∈ M')
    (hU : IsClosed (U : Set G)) (hU' : IsClosed (U' : Set H))
    (hMU : M ≤ Subgroup.normalizer (U : Set G))
    (hM'U' : M' ≤ Subgroup.normalizer (U' : Set H)) (m : M) :
    HaarModulus.closedRestrictCharacter U' hU' M' hM'U' (transportSubgroupEquiv θ hMM' m) =
      HaarModulus.closedRestrictCharacter U hU M hMU m := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let : LocallyCompactSpace U' := hU'.locallyCompactSpace
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : MeasurableSpace U' := borel U'
  let : BorelSpace U' := ⟨rfl⟩
  apply Units.ext
  change MeasureTheory.mulEquivHaarChar
      (HaarModulus.normalizerConj U' (Subgroup.inclusion hM'U' (transportSubgroupEquiv θ hMM' m))) =
    MeasureTheory.mulEquivHaarChar (HaarModulus.normalizerConj U (Subgroup.inclusion hMU m))
  have hconj : HaarModulus.normalizerConj U (Subgroup.inclusion hMU m) =
      ((transportSubgroupEquiv θ hUU').trans
        (HaarModulus.normalizerConj U'
          (Subgroup.inclusion hM'U' (transportSubgroupEquiv θ hMM' m)))).trans
        (transportSubgroupEquiv θ hUU').symm := by
    ext u
    apply θ.injective
    change θ ((m : G) * (u : G) * (m : G)⁻¹) =
      θ (θ.symm (θ (m : G) * θ (u : G) * (θ (m : G))⁻¹))
    simp only [map_mul, map_inv, θ.apply_symm_apply]
  rw [hconj, Aubert.General.mulEquivHaarChar_trans_symm]

end Modulus

namespace Triple

variable {G : Type uG} {H : Type uH} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  (T : Triple G) (T' : Triple H) (θ : G ≃ₜ* H)
  (hM : ∀ x : G, x ∈ T.M ↔ θ x ∈ T'.M) (hU : ∀ x : G, x ∈ T.U ↔ θ x ∈ T'.U)
  (hP : ∀ x : G, x ∈ T.P ↔ θ x ∈ T'.P)

include hU in
/-- The projections to the Levi factors correspond. -/
theorem projection_transport (p : T.P) :
    T'.projection (transportSubgroupEquiv θ hP p) =
      transportSubgroupEquiv θ hM (T.projection p) := by
  obtain ⟨⟨u, m⟩, rfl⟩ := T.combine_bijective.surjective p
  have h : transportSubgroupEquiv θ hP (T.combine u m) =
      T'.combine (transportSubgroupEquiv θ hU u) (transportSubgroupEquiv θ hM m) := by
    apply Subtype.ext
    simp [map_mul]
  simp only [h, projection_combine]

/-- The inflation of the trivial radical character is trivial. -/
theorem trivialRadicalCharacter_inflation (p : T.P) :
    (trivialRadicalCharacter T).inflation p = 1 := rfl

section Modulus

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [LocallyCompactSpace G]
  [LocallyCompactSpace H]

include hU in
/-- The half moduli correspond. -/
theorem halfModulus_transport (m : T.M) :
    T'.halfModulus (transportSubgroupEquiv θ hM m) = T.halfModulus m := by
  unfold halfModulus HaarModulus.closedHalfCharacter Jacquet.complexCharacter
    Jacquet.positiveHalfCharacter
  simp only [MonoidHom.comp_apply]
  rw [closedRestrictCharacter_transport θ hU hM T.closed_U T'.closed_U T.normalizes
    T'.normalizes m]

include hU hP in
/-- Normalized induction with the trivial radical character, transported along corresponding
triples and a linear isomorphism of the inducing representations. The forward map sends an
induced function `f` on `H` to `x ↦ L⁻¹ (f (θ x))`. -/
def trivialNormalizedInductionTransport (A : SmoothRep.{0, uG, uV} ℂ T.M)
    (A' : SmoothRep.{0, uH, uW} ℂ T'.M) (L : A ≃ₗ[ℂ] A')
    (hL : ∀ (m : T.M) (v : A), L (A.representation m v) =
      A'.representation (transportSubgroupEquiv θ hM m) (L v)) :
    Representation.Equiv
      (((trivialRadicalCharacter T').normalizedInductionFunctor.obj A').representation.comp
        θ.toMonoidHom)
      ((trivialRadicalCharacter T).normalizedInductionFunctor.obj A).representation :=
  Induction.transportSmoothInducedEquiv θ
    (transportSubgroupEquiv θ hP).toMulEquiv L (fun _ => rfl) (fun p v => by
      change ((((trivialRadicalCharacter T').inflation (transportSubgroupEquiv θ hP p) : ℂ) *
          (T'.halfModulus (T'.projection (transportSubgroupEquiv θ hP p)) : ℂ)) •
          A'.representation (T'.projection (transportSubgroupEquiv θ hP p)) (L v)) =
        L ((((trivialRadicalCharacter T).inflation p : ℂ) *
          (T.halfModulus (T.projection p) : ℂ)) • A.representation (T.projection p) v)
      rw [projection_transport T T' θ hM hU hP, halfModulus_transport T T' θ hM hU,
        trivialRadicalCharacter_inflation, trivialRadicalCharacter_inflation, map_smul]
      exact congrArg _ (hL (T.projection p) v).symm)

include hU hP in
/-- Evaluation formula for `trivialNormalizedInductionTransport`. -/
theorem trivialNormalizedInductionTransport_eval (A : SmoothRep.{0, uG, uV} ℂ T.M)
    (A' : SmoothRep.{0, uH, uW} ℂ T'.M) (L : A ≃ₗ[ℂ] A')
    (hL : ∀ (m : T.M) (v : A), L (A.representation m v) =
      A'.representation (transportSubgroupEquiv θ hM m) (L v))
    (f : (trivialRadicalCharacter T').normalizedInductionFunctor.obj A') (x : G) :
    (trivialRadicalCharacter T).eval T.halfModulus A.representation
        (trivialNormalizedInductionTransport T T' θ hM hU hP A A' L hL f) x =
      L.symm ((trivialRadicalCharacter T').eval T'.halfModulus A'.representation f (θ x)) :=
  rfl

end Modulus

end Triple

end Langlands.ClosedSemidirect
