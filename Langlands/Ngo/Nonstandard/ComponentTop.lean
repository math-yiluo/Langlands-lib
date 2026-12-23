import Langlands.Ngo.Nonstandard.StableTopFiber
import Langlands.Ngo.Nonstandard.PointedStableAction

/-! # A component basis for the top cohomology on a pointed chart -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

universe u v w z
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProEtale Opposite
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open Langlands.AlgebraicGeometry.EtaleRelationQuotient
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse

/-- If the orbit of a vector is the given basis and the trace is one
on that basis, it generates the module with normalized trace. -/
theorem HasOrbitTrace.of_basis {R : Type u} [Field R] {L T : ModuleCat.{w} R}
    {Γ : Type v} [Group Γ] {I : Type z} (τ : Γ →* End T) (tr : T ⟶ L)
    (c : L ≃ₗ[R] R) (b : Module.Basis I R T) (i₀ : I)
    (perm : ∀ g, ∃ i, (τ g).asHom (b i₀) = b i)
    (trans : ∀ i, ∃ g, (τ g).asHom (b i₀) = b i)
    (aug : ∀ i, c (tr (b i)) = 1) : ∃ e, HasOrbitTrace τ e tr := by
  let e : L ⟶ T := ModuleCat.ofHom (c.toLinearMap.smulRight (b i₀))
  have he (x : L) : e x = c x • b i₀ := rfl
  refine ⟨e, ?_, ?_⟩
  · intro g
    obtain ⟨i, hi⟩ := perm g
    ext x
    apply c.injective
    change c (tr ((τ g).asHom (e x))) = c x
    rw [he, map_smul, hi, map_smul, map_smul, aug, smul_eq_mul, mul_one]
  · intro Y a d h
    apply ModuleCat.hom_ext
    apply b.ext
    intro i
    obtain ⟨g, hg⟩ := trans i
    have eq := congrArg (fun f : L ⟶ Y => f (c.symm 1)) (h g)
    change a ((τ g).asHom (e (c.symm 1))) = d ((τ g).asHom (e (c.symm 1))) at eq
    rw [he, LinearEquiv.apply_symm_apply, one_smul, hg] at eq
    exact eq

variable {M : Type u} [AddCommGroup M] {n : ℕ} {X : Scheme.{u}} {N : X → AddSubgroup M}
    {ℓ : ℕ} [Fact ℓ.Prime] {T : Modules ℓ X}

/-- The fibre of a component representation has a basis indexed by lattice
classes. The neutral vector translates into the component of each cocharacter. -/
def HasTranslationBasis {R : Type v} [Field R] {A L : ModuleCat.{w} R}
    (P : AddSubgroup M) (ρ : Multiplicative M →* End A) (tr : A ⟶ L) (c : L ≃ₗ[R] R) : Prop :=
  ∃ b : Module.Basis (M ⧸ P) R A,
    (∀ m : M, (ρ (Multiplicative.ofAdd m)).asHom (b 0) = b (QuotientAddGroup.mk' P m)) ∧
    ∀ i, c (tr (b i)) = 1

/-- The component module of the top, expressed by a basis in every geometric
fibre. Translation by each cocharacter sends the neutral basis vector to its
class, and the trace has value one on each component. -/
def IsComponentTop (N : X → AddSubgroup M)
    (σ : Multiplicative M →* End T) (tr : T ⟶ Mod.regular (coeff ℓ X)) : Prop :=
  ∀ x : X, HasTranslationBasis (N x) (((fiber ℓ X x).mapEnd T).comp σ)
    ((fiber ℓ X x).map tr) (fiberRegularCoordinates ℓ X x)

private theorem orbitTrace_of_lattice_basis {R : Type v} [Field R]
    {C : Type w} [Category.{z} C] {A L : C} (F : C ⥤ ModuleCat.{u + 1} R)
    (σ : Multiplicative M →* End A) (τ : Multiplicative (ModN M n) →* End A) (tr : A ⟶ L)
    (c : F.obj L ≃ₗ[R] R) (P : AddSubgroup M)
    (he : ∀ m : M, τ (Multiplicative.ofAdd (ModN.mkQ n m)) = σ (Multiplicative.ofAdd m))
    (top : HasTranslationBasis P ((F.mapEnd A).comp σ) (F.map tr) c) :
    ∃ e, HasOrbitTrace ((F.mapEnd A).comp τ) e (F.map tr) := by
  obtain ⟨b, act, aug⟩ := top
  let ρ := (F.mapEnd A).comp τ
  have eq (m : M) : (ρ (Multiplicative.ofAdd (ModN.mkQ n m))).asHom (b 0) =
      b (QuotientAddGroup.mk' P m) := by
    unfold ρ
    rw [MonoidHom.comp_apply, he]
    exact act m
  refine HasOrbitTrace.of_basis ρ (F.map tr) c b 0 ?_ ?_ aug
  · intro g
    have surj : Function.Surjective (ModN.mkQ (G := M) n) :=
      (LinearMap.range (LinearMap.lsmul ℤ M n)).mkQ_surjective
    obtain ⟨m, hm⟩ := surj g.toAdd
    have hg : g = Multiplicative.ofAdd (ModN.mkQ n m) := congrArg Multiplicative.ofAdd hm.symm
    rw [hg]
    exact ⟨_, eq m⟩
  · intro i
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk'_surjective P i
    exact ⟨_, eq m⟩

set_option maxHeartbeats 500000 in
/-- The reduction acts through the same finite quotient as the perverse
grading. In each fibre its orbit exhausts the basis without any choice of
representatives compatible across strata. -/
theorem IsComponentTop.hasFiberOrbitTrace {σ : Multiplicative M →* End T}
    {tr : T ⟶ Mod.regular (coeff ℓ X)} (top : IsComponentTop N σ tr)
    (τ : Multiplicative (ModN M n) →* End T)
    (he : ∀ m : M, τ (Multiplicative.ofAdd (ModN.mkQ n m)) = σ (Multiplicative.ofAdd m)) :
    HasFiberOrbitTrace τ tr := fun x =>
  orbitTrace_of_lattice_basis (fiber ℓ X x) σ τ tr (fiberRegularCoordinates ℓ X x)
    (N x) he (top x)

set_option maxHeartbeats 500000 in
/-- On a pointed base the factorization condition follows from the component
sheaf reduction, with the same reduction map as for the perverse degrees. -/
theorem IsComponentTop.of_sections
    {σ : Multiplicative ((sheaf N).obj.obj (op (Scheme.Etale.mk (𝟙 X)))) →* End T}
    {tr : T ⟶ Mod.regular (coeff ℓ X)}
    (top : IsComponentTop N (σ.comp (componentSection (projection N)).toMultiplicative) tr)
    (h : HasComponentReduction n N) :
    HasFiberOrbitTrace (σ.comp (componentSection h.exists.choose).toMultiplicative) tr := by
  apply top.hasFiberOrbitTrace
  intro m
  have he := componentSection_comp (ModN.mkQ (G := M) n) h.exists.choose
  rw [h.exists.choose_spec.2] at he
  rw [he]
  rfl

end Langlands.Ngo.Nonstandard
