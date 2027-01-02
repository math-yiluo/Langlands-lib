import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.VoganOppositePBW
import Langlands.Representation.RealReductive.VoganLieComparison
import Langlands.Algebra.InducedAlgebraModule

/-! # Projectivity on restriction to a complementary Lie subalgebra -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra UniversalEnveloping InducedAlgebraModule UniversalEnvelopingAlgebra
open private VoganLieFree.covariant_iff from Langlands.Representation.RealReductive.VoganLieFree
open private onRange from Langlands.Representation.RealReductive.VoganLieComparison
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v t w z
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {N B : LieSubalgebra ℂ L} (h : IsCompl N.toSubmodule B.toSubmodule)
  {W : Type w} [AddCommGroup W] [Module ℂ W] {D : Type z} [AddCommGroup D] [Module ℂ D]
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "j" => LieEnvelopingEquiv.map B.incl

private def rightTranslate (σ : U N →ₐ[ℂ] Module.End ℂ D)
    (f : leftEquivariantMaps N.incl σ) (a : U L) : leftEquivariantMaps N.incl σ :=
  ⟨f.val.comp (LinearMap.mulRight ℂ a),fun b x => by
    change f.val (LieEnvelopingEquiv.map N.incl b * x * a) = σ b (f.val (x * a))
    rw [mul_assoc,f.prop b]⟩

private theorem complementLift_mul (σ : U N →ₐ[ℂ] Module.End ℂ D)
    (τ : U N →ₐ[ℂ] Module.End ℂ W) (s : D →ₗ[ℂ] W)
    (f g : leftEquivariantMaps N.incl σ) (b : U B) (he : ∀ x, f.val (x * (j) b) = g.val x)
    (a : U L) : (complementLift h σ τ s f).val (a * (j) b) =
      (complementLift h σ τ s g).val a := by
  suffices rightTranslate τ (complementLift h σ τ s f) ((j) b) = complementLift h σ τ s g from
    congrArg (fun u : leftEquivariantMaps N.incl τ => u.val a) this
  apply (complementRestriction h τ).injective
  apply LinearMap.ext
  intro x
  change (complementLift h σ τ s f).val ((j) x * (j) b) = _
  rw [← map_mul,complementLift_apply,map_mul,he,complementRestriction_apply,complementLift_apply]

variable {A : Type v} [Ring A] [Algebra ℂ A] {E : Type t} [AddCommGroup E] [Module ℂ E]
  (i : A →ₐ[ℂ] U L) (d : A →ₐ[ℂ] Module.End ℂ E)
  (hi : ∀ b, ∃ y : U B, i b = LieEnvelopingEquiv.map B.incl y)
  (π : N →ₗ⁅ℂ⁆ Module.End ℂ W) (δ : N →ₗ⁅ℂ⁆ Module.End ℂ D) (p : W →ₗ[ℂ] D)
local notation "S" => Space i d

/-- The induced left action restricted to a subalgebra. -/
def inducedRestriction (N : LieSubalgebra ℂ L) (i : A →ₐ[ℂ] U L)
    (d : A →ₐ[ℂ] Module.End ℂ E) : N →ₗ⁅ℂ⁆ Module.End ℂ (Space i d) :=
  (action i d).toLieHom.comp ((ι ℂ).comp N.incl)

local notation "ρ" => inducedRestriction N i d

private def family (f : (S) →ₗ[ℂ] D) (hf : ∀ x v, f ((ρ) x v) = δ x (f v)) :
    E →ₗ[ℂ] leftEquivariantMaps N.incl (lift ℂ δ) := by
  let b := ((LinearMap.llcomp ℂ E (U L ⊗[ℂ] E) D (f.comp (relations i d).mkQ)).comp
    (TensorProduct.mk ℂ (U L) E)).flip
  refine b.codRestrict _ fun e => (VoganLieFree.covariant_iff N.incl δ _).mp ?_
  intro x a
  change f (tensor i d (ι ℂ (N.incl x) * a) e) = δ x (f (tensor i d a e))
  rw [← action_tensor]
  exact hf x _

include h hi
set_option maxHeartbeats 650000 in
private theorem lift_induced (hp : ∀ x v, p (π x v) = δ x (p v)) (hs : Function.Surjective p)
    (f : (S) →ₗ[ℂ] D) (hf : ∀ x v, f ((ρ) x v) = δ x (f v)) :
    ∃ g : (S) →ₗ[ℂ] W, (∀ x v, g ((ρ) x v) = π x (g v)) ∧ ∀ v, p (g v) = f v := by
  obtain ⟨s,hsp⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let F := family i d δ f hf
  let G := (complementLift h (lift ℂ δ) (lift ℂ π) s).comp F
  let H := TensorProduct.lift (((leftEquivariantMaps N.incl (lift ℂ π)).subtype.comp G).flip)
  have he (a : U L) (e : E) : H (a ⊗ₜ[ℂ] e) = (G e).val a := rfl
  have hk : relations i d ≤ LinearMap.ker H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,b,e,rfl⟩
    change H _ = 0
    rw [map_sub,he,he,sub_eq_zero]
    obtain ⟨y,hy⟩ := hi b
    rw [hy]
    apply complementLift_mul h (lift ℂ δ) (lift ℂ π) s (F e) (F (d b e)) y
    intro x
    rw [← hy]
    exact congrArg f (balance i d x b e)
  let g := (relations i d).liftQ H hk
  have hg (a : U L) (e : E) : g (tensor i d a e) = (G e).val a := rfl
  refine ⟨g,?_,?_⟩
  · intro x v
    suffices g.comp ((ρ) x) = (π x).comp g from LinearMap.congr_fun this v
    apply InducedAlgebraModule.hom_ext
    intro a e
    change g (action i d (ι ℂ (N.incl x)) (tensor i d a e)) = π x (g (tensor i d a e))
    rw [action_tensor,hg,hg]
    exact (VoganLieFree.covariant_iff N.incl π _).mpr (G e).prop x a
  · suffices p.comp g = f from fun v => LinearMap.congr_fun this v
    apply InducedAlgebraModule.hom_ext
    intro a e
    exact complementLift_section h (lift ℂ δ) (lift ℂ π) s p (intertwines_lift π δ p hp)
      (fun x => LinearMap.congr_fun hsp x) (F e) a

/-- If the inducing algebra maps into the complementary enveloping algebra,
then maps into the range of a module morphism lift on restriction. -/
theorem lift_induced_into_range (hp : ∀ x v, p (π x v) = δ x (p v))
    (f : (S) →ₗ[ℂ] D) (hf : ∀ x v, f ((ρ) x v) = δ x (f v)) (hr : ∀ v, f v ∈ LinearMap.range p) :
    ∃ g : (S) →ₗ[ℂ] W, (∀ x v, g ((ρ) x v) = π x (g v)) ∧ ∀ v, p (g v) = f v := by
  let a := onRange π δ p hp
  have hs : Function.Surjective p.rangeRestrict := by
    rintro ⟨_,v,rfl⟩
    exact ⟨v,rfl⟩
  obtain ⟨g,hg,he⟩ := lift_induced h i d hi π a p.rangeRestrict (fun x v => Subtype.ext (hp x v)) hs
    (f.codRestrict _ hr) (fun x v => Subtype.ext (hf x v))
  exact ⟨g,hg,fun v => congrArg Subtype.val (he v)⟩

end Langlands.RealReductive.VoganLieResolution
