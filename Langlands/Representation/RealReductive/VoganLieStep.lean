import Langlands.Representation.RealReductive.VoganLieFree

/-! # Adjoining a single Lie direction to a character condition -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v i
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Scalar covariants of a representation on a subalgebra. Only the restriction
of the given linear form to the subalgebra enters the condition. -/
def lieCovariants (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (A : LieSubalgebra ℂ L) (χ : Module.Dual ℂ L) :
    Submodule ℂ (Module.Dual ℂ V) where
  carrier := {f | ∀ x ∈ A, ∀ v, f (π x v) = χ x * f v}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x hx v
    rw [LinearMap.add_apply,hf x hx,hg x hx,LinearMap.add_apply,mul_add]
  smul_mem' := by
    intro c f hf x hx v
    rw [LinearMap.smul_apply,hf x hx,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

/-- A codimension-one extension with a chosen complement and the character
of the smaller subalgebra acting on the quotient line. -/
structure VoganLieStep (A B : LieSubalgebra ℂ L) where
  le : A ≤ B
  y : L
  hy : y ∈ B
  d : Module.Dual ℂ L
  dy : d y = 1
  ker : ∀ x ∈ B, x ∈ A ↔ d x = 0
  α : Module.Dual ℂ L
  ay : α y = 0
  bracket : ∀ x ∈ B, ∀ z ∈ B, d ⁅x,z⁆ = α x * d z - α z * d x
  character : ∀ x ∈ B, ∀ z ∈ B, α ⁅x,z⁆ = 0

namespace VoganLieStep
variable {A B : LieSubalgebra ℂ L} (D : VoganLieStep A B)
  (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : Module.Dual ℂ L)

/-- The generator of the new direction, translated by the desired character. -/
def operator : Module.End ℂ V := π D.y - χ D.y • LinearMap.id

theorem operator_apply (v : V) : D.operator π χ v = π D.y v - χ D.y • v := rfl

theorem commute (x : L) (v : V) :
    D.operator π χ (π x v) = π x (D.operator π χ v) + π ⁅D.y,x⁆ v := by
  rw [operator_apply,operator_apply,map_sub,map_smul,LieHom.map_lie,
    LieRing.of_associative_ring_bracket,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply]
  abel

theorem decompose {f : Module.Dual ℂ V} (hf : f ∈ lieCovariants π A χ)
    (x : L) (hx : x ∈ B) (v : V) :
    f (π x v) = χ x * f v + D.d x * f (D.operator π χ v) := by
  have hm : x - D.d x • D.y ∈ A := by
    apply (D.ker _ (B.sub_mem hx (B.smul_mem _ D.hy))).mpr
    rw [map_sub,map_smul,D.dy,smul_eq_mul,mul_one,sub_self]
  have h := hf _ hm v
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,
    map_sub,map_smul,smul_eq_mul,smul_eq_mul] at h
  rw [operator_apply,map_sub,map_smul,smul_eq_mul]
  linear_combination h

variable (hχ : ∀ x ∈ B, ∀ z ∈ B, χ ⁅x,z⁆ = 0)
include hχ in
theorem derivative {f : Module.Dual ℂ V} (hf : f ∈ lieCovariants π A (χ + D.α)) :
    f.comp (D.operator π χ) ∈ lieCovariants π A χ := by
  intro x hx v
  have h := D.decompose π (χ + D.α) hf ⁅D.y,x⁆ (B.lie_mem D.hy (D.le hx)) v
  rw [LinearMap.add_apply,hχ _ D.hy _ (D.le hx),D.character _ D.hy _ (D.le hx),
    D.bracket _ D.hy _ (D.le hx),D.ay,D.dy] at h
  have he : D.operator π (χ + D.α) = D.operator π χ := by
    unfold operator
    rw [LinearMap.add_apply,D.ay,add_zero]
  rw [he] at h
  rw [LinearMap.comp_apply,D.commute,map_add,hf _ hx,h,LinearMap.add_apply,LinearMap.comp_apply]
  ring

theorem kernel {f : Module.Dual ℂ V} : f ∈ lieCovariants π B (χ + D.α) ↔
    f ∈ lieCovariants π A (χ + D.α) ∧ f.comp (D.operator π χ) = 0 := by
  constructor
  · intro hf
    refine ⟨fun x hx => hf x (D.le hx),?_⟩
    ext v
    rw [LinearMap.comp_apply,operator_apply,map_sub,map_smul,smul_eq_mul,hf _ D.hy,
      LinearMap.add_apply,D.ay,add_zero,sub_self,LinearMap.zero_apply]
  · rintro ⟨hf,hz⟩ x hx v
    have he : D.operator π (χ + D.α) = D.operator π χ := by
      unfold operator
      rw [LinearMap.add_apply,D.ay,add_zero]
    rw [D.decompose π (χ + D.α) hf x hx v,he,← LinearMap.comp_apply,hz,LinearMap.zero_apply,
      mul_zero,add_zero]

/-- Action on the values of the successive translated derivatives. -/
def sequences (hχ : ∀ x ∈ B, ∀ z ∈ B, χ ⁅x,z⁆ = 0) : B →ₗ⁅ℂ⁆ Module.End ℂ (ℕ → ℂ) where
  toFun x :=
    { toFun := fun f n => (χ x - n * D.α x) * f n + D.d x * f (n+1)
      map_add' := by intro f g; ext n; simp only [Pi.add_apply]; ring
      map_smul' := by intro c f; ext n; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  map_add' := by
    intro x z
    ext f n
    simp only [LinearMap.coe_mk,AddHom.coe_mk,show ((x + z : B) : L) = (x : L) + z from rfl,map_add,LinearMap.add_apply,
      Pi.add_apply]
    ring
  map_smul' := by
    intro c x
    ext f n
    simp only [LinearMap.coe_mk,AddHom.coe_mk,show ((c • x : B) : L) = c • (x : L) from rfl,RingHom.id_apply,map_smul,LinearMap.smul_apply,
      Pi.smul_apply,smul_eq_mul]
    ring
  map_lie' := by
    intro x z
    ext f n
    simp only [LinearMap.coe_mk,AddHom.coe_mk,show ((⁅x,z⁆ : B) : L) = ⁅(x : L),(z : L)⁆ from rfl,hχ _ x.2 _ z.2,
      D.bracket _ x.2 _ z.2,D.character _ x.2 _ z.2,LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply,Module.End.mul_apply,Pi.sub_apply,Nat.cast_add,Nat.cast_one]
    ring

theorem sequences_apply (x : B) (f : ℕ → ℂ) (n : ℕ) : D.sequences χ hχ x f n =
    (χ x - n * D.α x) * f n + D.d x * f (n+1) := rfl

/-- The sequence of values on powers of the translated generator. -/
def jet (f : Module.Dual ℂ V) : V →ₗ[ℂ] (ℕ → ℂ) :=
  LinearMap.pi fun n => f.comp (D.operator π χ ^ n)

theorem jet_zero (f : Module.Dual ℂ V) (v : V) : D.jet π χ f v 0 = f v := rfl

theorem jet_succ (f : Module.Dual ℂ V) (v : V) (n : ℕ) :
    D.jet π χ f v (n+1) = D.jet π χ f (D.operator π χ v) n := by
  change f ((D.operator π χ ^ (n+1)) v) = f ((D.operator π χ ^ n) _)
  rw [pow_succ,Module.End.mul_apply]

theorem jet_covariant {f : Module.Dual ℂ V} (hf : f ∈ lieCovariants π A χ)
    (x : B) (v : V) : D.jet π χ f (π x v) = D.sequences χ hχ x (D.jet π χ f v) := by
  ext n
  rw [D.sequences_apply]
  induction n generalizing x v with
  | zero =>
    rw [Nat.cast_zero,zero_mul,sub_zero,D.jet_succ,D.jet_zero,D.jet_zero,D.jet_zero]
    exact D.decompose π χ hf x x.2 v
  | succ n ih =>
    rw [D.jet_succ π χ f (π x v),D.commute,map_add,Pi.add_apply,ih x]
    have h := ih ⁅(⟨D.y,D.hy⟩ : B),x⁆ v
    change D.jet π χ f (π ⁅D.y,(x : L)⁆ v) n = (χ ⁅D.y,(x : L)⁆ - n * D.α ⁅D.y,(x : L)⁆) * _ +
      D.d ⁅D.y,(x : L)⁆ * _ at h
    rw [h,hχ _ D.hy _ x.2,D.character _ D.hy _ x.2,D.bracket _ D.hy _ x.2,D.ay,D.dy,
      D.jet_succ π χ f v (n+1),D.jet_succ π χ f v n,Nat.cast_succ]
    ring

private def shift : Module.End ℂ (ℕ → ℂ) := LinearMap.pi fun n => LinearMap.proj (n+1)

private theorem shift_surjective : Function.Surjective shift := by
  intro f
  exact ⟨fun n => f (n-1),rfl⟩

include hχ in
theorem add_character (x : L) (hx : x ∈ B) (z : L) (hz : z ∈ B) :
    (χ + D.α) ⁅x,z⁆ = 0 := by
  rw [LinearMap.add_apply,hχ _ hx _ hz,D.character _ hx _ hz,zero_add]

private theorem shift_intertwines (x : B) (f : ℕ → ℂ) :
    shift (D.sequences (χ + D.α) (D.add_character χ hχ) x f) = D.sequences χ hχ x (shift f) := by
  ext n
  change D.sequences _ (D.add_character χ hχ) x f (n+1) = D.sequences χ hχ x (shift f) n
  rw [sequences_apply,sequences_apply,Nat.cast_succ,LinearMap.add_apply]
  change _ = _ * f (n+1) + _ * f (n+1+1)
  ring

include hχ in
/-- Every covariant on a free module lifts under the translated derivative.
Together with `derivative` and `kernel` this gives a short exact sequence. -/
theorem derivative_surjective [FiniteDimensional ℂ L] {I : Type i}
    {f : Module.Dual ℂ (I →₀ UniversalEnvelopingAlgebra ℂ L)}
    (hf : f ∈ lieCovariants (VoganLieFree.action L I) A χ) :
    ∃ g ∈ lieCovariants (VoganLieFree.action L I) A (χ + D.α),
      g.comp (D.operator (VoganLieFree.action L I) χ) = f := by
  let ρ := VoganLieFree.action L I
  obtain ⟨g,hg,he⟩ := VoganLieFree.lift_restriction B.incl _ _ shift Subtype.val_injective
    (D.shift_intertwines χ hχ) shift_surjective (D.jet ρ χ f) (D.jet_covariant ρ χ hχ hf)
  have he' (x : L) (hx : x ∈ B) (v : I →₀ UniversalEnvelopingAlgebra ℂ L) :
      g (ρ x v) 0 = (χ x + D.α x) * g v 0 + D.d x * f v := by
    have hk := congrFun (hg ⟨x,hx⟩ v) 0
    rw [sequences_apply,Nat.cast_zero,zero_mul,sub_zero,LinearMap.add_apply] at hk
    have hh : g v 1 = f v := congrFun (DFunLike.congr_fun he v) 0
    rw [hh] at hk
    exact hk
  refine ⟨(LinearMap.proj 0).comp g,?_,?_⟩
  · intro x hx v
    change g (ρ x v) 0 = (χ x + D.α x) * g v 0
    rw [he' x (D.le hx),(D.ker x (D.le hx)).mp hx,zero_mul,add_zero]
  · apply LinearMap.ext
    intro v
    change g (D.operator ρ χ v) 0 = f v
    rw [operator_apply,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,he' _ D.hy,
      D.ay,D.dy]
    ring

end VoganLieStep
end Langlands.RealReductive
