import Langlands.Representation.RealReductive.VoganLieComparison

/-! # Vanishing by a family of central operators -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open VoganLieFree UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v i q w z₁ a
variable {Q : Type q} [LieRing Q] [LieAlgebra ℂ Q]
  {W : Type w} [AddCommGroup W] [Module ℂ W] {N : Type z₁} [AddCommGroup N] [Module ℂ N]
  (τ : Q →ₗ⁅ℂ⁆ Module.End ℂ W) (σ : Q →ₗ⁅ℂ⁆ Module.End ℂ N)
  {J : Type a}
local notation "U" => UniversalEnvelopingAlgebra ℂ Q

/-- Pointwise action on a direct sum of copies of a representation. -/
def diagonal (J : Type a) : Q →ₗ⁅ℂ⁆ Module.End ℂ (J →₀ W) where
  toFun x := Finsupp.mapRange.linearMap (τ x)
  map_add' x y := LinearMap.ext fun v => Finsupp.ext fun b => by
    change τ (x+y) (v b) = τ x (v b) + τ y (v b)
    rw [map_add,LinearMap.add_apply]
  map_smul' c x := LinearMap.ext fun v => Finsupp.ext fun b => by
    change τ (c • x) (v b) = c • τ x (v b)
    rw [map_smul,LinearMap.smul_apply]
  map_lie' {x y} := LinearMap.ext fun v => Finsupp.ext fun b => by
    change τ ⁅x,y⁆ (v b) = τ x (τ y (v b)) - τ y (τ x (v b))
    rw [LieHom.map_lie,LieRing.of_associative_ring_bracket,LinearMap.sub_apply,
      Module.End.mul_apply,Module.End.mul_apply]

private theorem diagonal_single (x : Q) (b : J) (v : W) :
    diagonal τ J x (Finsupp.single b v) = Finsupp.single b (τ x v) :=
  Finsupp.mapRange_single (hf := map_zero (τ x))

private theorem copies_range (p : W →ₗ[ℂ] N) (w : J →₀ N)
    (h : ∀ b, w b ∈ LinearMap.range p) : w ∈ LinearMap.range (Finsupp.mapRange.linearMap p) := by
  change w ∈ Set.range (Finsupp.mapRange p (map_zero p))
  rw [Finsupp.range_mapRange]
  exact h

/-- The map from the direct sum obtained by acting with the corresponding
central element on each summand and adding. -/
def centralSum (z : J → ↥(Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Q))) : (J →₀ W) →ₗ[ℂ] W :=
  Finsupp.lsum ℂ fun b => lift ℂ τ (z b).val

variable (z : J → ↥(Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Q)))

theorem centralSum_single (b : J) (v : W) :
    centralSum τ z (Finsupp.single b v) = lift ℂ τ (z b).val v := by
  unfold centralSum
  rw [Finsupp.lsum_single]

theorem centralSum_equivariant (x : Q) (w : J →₀ W) :
    centralSum τ z (diagonal τ J x w) = τ x (centralSum τ z w) := by
  suffices h : (centralSum τ z).comp (diagonal τ J x) = (τ x).comp (centralSum τ z) from
    DFunLike.congr_fun h w
  apply Finsupp.lhom_ext
  intro b v
  rw [LinearMap.comp_apply,LinearMap.comp_apply,diagonal_single,centralSum_single,centralSum_single]
  have hc := Subalgebra.mem_center_iff.mp (z b).property (ι ℂ x)
  rw [← lift_ι_apply ℂ τ x,← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,hc]

theorem centralSum_natural (p : W →ₗ[ℂ] N) (hp : ∀ x v, p (τ x v) = σ x (p v)) (w : J →₀ W) :
    p (centralSum τ z w) = centralSum σ z (Finsupp.mapRange.linearMap p w) := by
  suffices h : p.comp (centralSum τ z) = (centralSum σ z).comp (Finsupp.mapRange.linearMap p) from
    DFunLike.congr_fun h w
  apply Finsupp.lhom_ext
  intro b v
  have h : Finsupp.mapRange.linearMap p (Finsupp.single b v) = Finsupp.single b (p v) :=
    Finsupp.mapRange_single (hf := map_zero p)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,h,centralSum_single,centralSum_single]
  exact intertwines_lift τ σ p hp _ v

/-- An equivariant splitting of the sum of central actions. -/
structure CentralSection where
  s : W →ₗ[ℂ] (J →₀ W)
  hs : ∀ x v, s (τ x v) = diagonal τ J x (s v)
  section_eq : ∀ v, centralSum τ z (s v) = v

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] {V : Type v} [AddCommGroup V] [Module ℂ V]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {I : Type i} (C : VoganLieResolution π I) (j : Q →ₗ⁅ℂ⁆ L)
local notation "ρ" => action L I

/-- Use the direct sum of restricted resolutions, one for each central operator. -/
def centralComparison (S : CentralSection (π.comp j) z) :
    C.Comparison j (diagonal ((ρ).comp j) J) (diagonal (π.comp j) J) where
  p := Finsupp.mapRange.linearMap C.p
  surj := Finsupp.mapRange_surjective C.p (map_zero C.p) C.surj
  hp x w := Finsupp.ext fun b => C.intertwines (j x) (w b)
  s := S.s
  hs := S.hs
  d n := Finsupp.mapRange.linearMap (C.d n)
  hd n x w := Finsupp.ext fun b => C.d_intertwines n (j x) (w b)
  exact_zero w hw := copies_range _ _ fun b => by
    rw [C.exact_zero,LinearMap.mem_ker]
    exact DFunLike.congr_fun hw b
  exact_succ n w hw := copies_range _ _ fun b => by
    rw [C.exact_succ,LinearMap.mem_ker]
    exact DFunLike.congr_fun hw b
  Z := centralSum ((ρ).comp j) z
  hZ := centralSum_equivariant _ z
  chain n := centralSum_natural ((ρ).comp j) ((ρ).comp j) z (C.d (n+1))
    (fun x => C.d_intertwines (n+1) (j x))
  augmented w v hw := by
    rw [centralSum_natural ((ρ).comp j) (π.comp j) z C.p (fun x => C.intertwines (j x)),hw]
    exact S.section_eq v

variable {A : LieSubalgebra ℂ L} {χ : Module.Dual ℂ L}

/-- Vanishing against the right ideal test on scalar functionals on `U(Q)`. -/
def KilledByCovariants (A : LieSubalgebra ℂ L) (χ : Module.Dual ℂ L) (u : U) : Prop :=
  ∀ f : Module.Dual ℂ U, (∀ x : Q, j x ∈ A → ∀ y, f (ι ℂ x * y) = χ (j x) * f y) → f u = 0

private theorem killed_lift (u : U) (hu : KilledByCovariants j A χ u)
    (f : Module.Dual ℂ V) (hf : f ∈ lieCovariants π A χ) (v : V) :
    f (lift ℂ (π.comp j) u v) = 0 := by
  apply hu (f.comp ((LinearMap.applyₗ (R := ℂ) v).comp (lift ℂ (π.comp j)).toLinearMap))
  intro x hx y
  change f (lift ℂ (π.comp j) (ι ℂ x * y) v) = χ (j x) * f (lift ℂ (π.comp j) y v)
  rw [map_mul,Module.End.mul_apply,lift_ι_apply]
  exact hf _ hx _

theorem acyclic_of_center [FiniteDimensional ℂ L] [FiniteDimensional ℂ Q]
    (hi : Function.Injective j) (ha : A ≤ j.range)
    (S : CentralSection (π.comp j) z) (hz : ∀ b, KilledByCovariants j A χ (z b).val) :
    C.Acyclic A χ := by
  apply (C.centralComparison z j S).acyclic hi ha
  intro f hf w
  suffices h : f.comp (centralSum ((ρ).comp j) z) = 0 from DFunLike.congr_fun h w
  apply Finsupp.lhom_ext
  intro b v
  rw [LinearMap.comp_apply,centralSum_single]
  exact killed_lift j _ (hz b) f hf v

/-- A single central operator acting as the identity suffices. -/
theorem acyclic_of_central_identity [FiniteDimensional ℂ L] [FiniteDimensional ℂ Q]
    (hi : Function.Injective j) (ha : A ≤ j.range) (u : Subalgebra.center ℂ U)
    (hu : ∀ v, lift ℂ (π.comp j) u.val v = v) (hz : KilledByCovariants j A χ u.val) :
    C.Acyclic A χ := by
  let z : Unit → ↥(Subalgebra.center ℂ U) := fun _ => u
  refine C.acyclic_of_center z j hi ha ?_ (fun _ => hz)
  refine ⟨Finsupp.lsingle (),?_,?_⟩
  · intro x v
    exact (diagonal_single (π.comp j) x () v).symm
  · intro v
    exact (centralSum_single (π.comp j) z () v).trans (hu v)

end Langlands.RealReductive.VoganLieResolution
