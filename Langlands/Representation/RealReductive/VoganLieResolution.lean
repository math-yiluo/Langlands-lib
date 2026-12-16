import Langlands.Representation.RealReductive.VoganLieFree

/-! # Free resolutions with a common set of generators -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open UniversalEnvelopingAlgebra VoganLieFree
open Langlands.Archimedean.InfinitesimalCharacter
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v i w
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] {V : Type v} [AddCommGroup V] [Module ℂ V]
  (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (I : Type i)
local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "P" => (I →₀ U)
local notation "ρ" => action L I

/-- A resolution by free left modules with one fixed set of indices. The map
`d 0` is zero, and the augmentation is recorded separately. -/
structure VoganLieResolution where
  p : P →ₗ[ℂ] V
  surj : Function.Surjective p
  intertwines : ∀ x v, p ((ρ) x v) = π x (p v)
  d : ℕ → Module.End ℂ P
  d_zero : d 0 = 0
  d_intertwines : ∀ n x v, d n ((ρ) x v) = (ρ) x (d n v)
  exact_zero : LinearMap.range (d 1) = LinearMap.ker p
  exact_succ : ∀ n, LinearMap.range (d (n+2)) = LinearMap.ker (d (n+1))

namespace VoganLieResolution

/-- Finite trees encoding generators and finite sums of their enveloping multiples. -/
inductive Index (L : Type u) [LieRing L] [LieAlgebra ℂ L] (V : Type v) : Type (max u v) where
  | leaf : V → Index L V
  | branch : Index L V → UniversalEnvelopingAlgebra ℂ L → Index L V → Index L V

private def vector : Index L V → V
  | .leaf v => v
  | .branch _ _ _ => 0

private def word : Index L V → (Index L V →₀ U)
  | .leaf _ => 0
  | .branch a u b => Finsupp.single a u + word b

omit [Module ℂ V] in
private theorem word_surjective : Function.Surjective (word (L := L) (V := V)) := by
  intro v
  suffices h : ∀ w : Index L V, ∃ z, word z = v + word w by
    simpa only [word,add_zero] using h (.leaf 0)
  induction v using Finsupp.induction_linear with
  | zero => intro w; exact ⟨w,(zero_add _).symm⟩
  | single a u => intro w; exact ⟨.branch a u w,rfl⟩
  | add x y hx hy =>
    intro w
    obtain ⟨b,hb⟩ := hy w
    obtain ⟨a,ha⟩ := hx b
    exact ⟨a,by rw [ha,hb,add_assoc]⟩

variable {I}

theorem intertwines_lift {W : Type w} [AddCommGroup W] [Module ℂ W]
    (τ : L →ₗ⁅ℂ⁆ Module.End ℂ W) (p : V →ₗ[ℂ] W) (hp : ∀ x v, p (π x v) = τ x (p v))
    (a : U) (v : V) : p (lift ℂ π a v) = lift ℂ τ a (p v) := by
  induction a using envInduction generalizing v with
  | algebraMap c => simp only [AlgHom.commutes,Module.algebraMap_end_apply,map_smul]
  | ι x => rw [lift_ι_apply,lift_ι_apply,hp]
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | mul a b ha hb => simp only [map_mul,Module.End.mul_apply,ha,hb]

private theorem cover_kernel (index : I → P) (hI : Function.Surjective index)
    (f : P →ₗ[ℂ] V) (hf : ∀ x v, f ((ρ) x v) = π x (f v)) :
    ∃ g : Module.End ℂ P, (∀ x v, g ((ρ) x v) = (ρ) x (g v)) ∧
      LinearMap.range g = LinearMap.ker f := by
  classical
  let w : I → P := fun a => if f (index a) = 0 then index a else 0
  have hw (a : I) : f (w a) = 0 := by
    unfold w
    split
    · assumption
    · exact map_zero f
  refine ⟨extend (ρ) w, extend_intertwines (ρ) w,le_antisymm ?_ ?_⟩
  · rintro _ ⟨v,rfl⟩
    rw [LinearMap.mem_ker]
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
    | single a u => rw [extend_single,intertwines_lift (ρ) π f hf,hw,map_zero]
  · intro v hv
    obtain ⟨a,rfl⟩ := hI v
    exact ⟨Finsupp.single a 1,by rw [extend_single,map_one,Module.End.one_apply]; exact ite_eq_left hv⟩

private theorem nonempty_of_surjections (index : I → P) (hI : Function.Surjective index)
    (w : I → V) (hw : Function.Surjective w) : Nonempty (VoganLieResolution π I) := by
  let p := extend π w
  let S := {f : Module.End ℂ P // ∀ x v, f ((ρ) x v) = (ρ) x (f v)}
  obtain ⟨f₀,hf₀,hker⟩ := cover_kernel π index hI p (extend_intertwines π w)
  choose nextF hnext he using fun f : S => cover_kernel (ρ) index hI f.val f.property
  let seq : ℕ → S := Nat.rec ⟨f₀,hf₀⟩ fun _ f => ⟨nextF f,hnext f⟩
  let d : ℕ → Module.End ℂ P := fun m => Nat.casesOn m 0 (fun n => (seq n).val)
  refine ⟨⟨p,extend_surjective π w hw,extend_intertwines π w,d,rfl,?_,hker,fun n => he (seq n)⟩⟩
  rintro (_|n) x v
  · change (0 : P) = (ρ) x 0
    exact (map_zero _).symm
  · exact (seq n).property x v

/-- Every complex Lie representation has such a resolution, in the universe
of its space and its Lie algebra. -/
theorem nonempty : Nonempty (VoganLieResolution π (Index L V)) :=
  nonempty_of_surjections π word word_surjective vector (fun v => ⟨.leaf v,rfl⟩)

variable {π} (C : VoganLieResolution π I)

theorem p_d (v : P) : C.p (C.d 1 v) = 0 :=
  LinearMap.mem_ker.mp (C.exact_zero ▸ (show C.d 1 v ∈ LinearMap.range (C.d 1) from ⟨v,rfl⟩))

theorem d_d (n : ℕ) (v : P) : C.d n (C.d (n+1) v) = 0 := by
  cases n with
  | zero => rw [C.d_zero,LinearMap.zero_apply]
  | succ n =>
    apply LinearMap.mem_ker.mp
    rw [← C.exact_succ n]
    exact ⟨v,rfl⟩

end VoganLieResolution
end Langlands.RealReductive
