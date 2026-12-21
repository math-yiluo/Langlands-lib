import Langlands.Stabilization.Elliptic.KottwitzGroup
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Langlands.Endoscopy.LocalDuality.ComponentsProof
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Components in the regular elliptic Kottwitz sequence -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.LocalDuality Representation Multiplicative

set_option autoImplicit false

section Components

variable {Γ M : Type*} [Group Γ] [AddCommGroup M] [Module.Finite ℤ M]
  (ρ : Representation ℤ Γ M)

/-- Invariant integral forms detect the quotient of the coinvariants by torsion. -/
private theorem torsion_iff_invariant (x : M) :
    Coinvariants.mk ρ x ∈ Submodule.torsion ℤ (Coinvariants ρ) ↔
      ∀ f : M →ₗ[ℤ] ℤ, (∀ σ y, f (ρ σ y) = f y) → f x = 0 := by
  constructor
  · rintro ⟨n, hn⟩ f hf
    let g := Coinvariants.lift ρ f (fun σ => LinearMap.ext (hf σ))
    have h : n.val • f x = 0 := by
      change n.val • g (Coinvariants.mk ρ x) = 0
      rw [← map_smul, show n.val • Coinvariants.mk ρ x = 0 from hn, map_zero]
    exact (smul_eq_zero.mp h).resolve_left (nonZeroDivisors.coe_ne_zero n)
  · intro h
    have : Module.Finite ℤ (Coinvariants ρ) := Coinvariants.instFinite ρ
    let T := Submodule.torsion ℤ (Coinvariants ρ)
    apply (Submodule.Quotient.mk_eq_zero T).mp
    apply (Module.forall_dual_apply_eq_zero_iff ℤ _).mp
    intro φ
    exact h (φ.comp (T.mkQ.comp (Coinvariants.mk ρ))) fun σ y =>
      congrArg (fun t => φ (T.mkQ t)) (Coinvariants.mk_self_apply ρ σ y)

/-- Test the identity component by evaluation at those elements annihilated by
all invariant integral forms. -/
private theorem component_eq_one_iff (κ : fixedDual ρ) :
    component ρ κ = 1 ↔ ∀ x : M,
      (∀ f : M →ₗ[ℤ] ℤ, (∀ σ y, f (ρ σ y) = f y) → f x = 0) → κ.val (ofAdd x) = 1 := by
  obtain ⟨_, _, e, he⟩ := componentDuality ρ
  rw [← map_eq_one_iff e e.injective, he]
  constructor
  · intro h x hx
    let t : TorsionCoinvariants ρ := ⟨Coinvariants.mk ρ x, (torsion_iff_invariant ρ x).mpr hx⟩
    exact DFunLike.congr_fun h (ofAdd t)
  · intro h
    apply MonoidHom.ext
    intro t
    obtain ⟨x, hx⟩ := Coinvariants.mk_surjective ρ t.toAdd.val
    change onCoinvariants ρ κ (ofAdd t.toAdd.val) = 1
    rw [← hx]
    exact h x ((torsion_iff_invariant ρ x).mp (hx.symm ▸ t.toAdd.property))

private theorem component_bijective_of_vanishing
    (h : ∀ f : M →ₗ[ℤ] ℤ, (∀ σ x, f (ρ σ x) = f x) → f = 0) :
    Function.Bijective (component ρ) := by
  refine ⟨(injective_iff_map_eq_one _).mpr ?_, QuotientGroup.mk'_surjective _⟩
  intro κ hκ
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  exact (component_eq_one_iff ρ κ).mp hκ x.toAdd fun f hf => LinearMap.congr_fun (h f hf) _

end Components

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)

local notation "K" => AlgebraicClosure F

/-- Descent through the coroot quotient, for both integral forms and complex characters. -/
private theorem descend_invariant {B : Type*} [AddCommGroup B]
    (f : a.lattice K →ₗ[ℤ] B) (hf : ∀ σ x, f (torusAction a σ x) = f x)
    (hu : ∀ y, f (a.corootMap K y) = 0) :
    ∃ g : a.atChoice K →ₗ[ℤ] B, (∀ σ z, g (centreAction a σ z) = g z) ∧
      ∀ x, g (a.projection K x) = f x := by
  have h : a.corootImage K ≤ f.ker := by
    rintro _ ⟨y, rfl⟩
    exact hu y
  refine ⟨(a.corootImage K).liftQ f h, ?_, fun _ => rfl⟩
  intro σ z
  obtain ⟨x, rfl⟩ := (a.corootImage K).mkQ_surjective z
  exact hf σ x

/-- Ellipticity forces each invariant integral form on the torus lattice to
vanish on the image of the preimage lattice. -/
private theorem invariant_coroot_zero (ha : IsEllipticTorus a)
    (f : a.lattice K →ₗ[ℤ] ℤ) (hf : ∀ σ x, f (torusAction a σ x) = f x) (y : a.scLattice K) :
    f (a.corootMap K y) = 0 := by
  have h : f.comp (a.corootMap K) = 0 := by
    apply ha
    intro σ x
    change f (a.corootMap K (scAction a σ x)) = f (a.corootMap K x)
    rw [← a.corootMap_galois]
    exact hf σ _
  exact LinearMap.congr_fun h y

variable [NumberField F]

/-- A globally fixed character is trivial on the preimage torus precisely when
it comes from the globally fixed centre. -/
private theorem torusToKottwitz_eq_one_iff (t : fixedDual (torusAction a)) :
    torusToKottwitz a t = 1 ↔ ∃ z, centreInTorus a z = t := by
  constructor
  · intro ht
    let f := (MonoidHom.toAdditiveRight t.val).toIntLinearMap
    have hu (y : a.scLattice K) : f (a.corootMap K y) = 0 :=
      congrArg (fun s : kottwitzGroup a => Additive.ofMul (s.val.val (ofAdd y))) ht
    obtain ⟨g, hg, hq⟩ := descend_invariant a f (fun σ x =>
      congrArg Additive.ofMul (t.property σ x)) hu
    let z : fixedDual (centreAction a) :=
      ⟨AddMonoidHom.toMultiplicativeLeft g.toAddMonoidHom,
        fun σ x => congrArg Additive.toMul (hg σ x)⟩
    exact ⟨z, Subtype.ext (MonoidHom.ext fun x => congrArg Additive.toMul (hq x.toAdd))⟩
  · rintro ⟨z, rfl⟩
    refine Subtype.ext (Subtype.ext (MonoidHom.ext fun y => ?_))
    change z.val (ofAdd (a.projection K (a.corootMap K y.toAdd))) = 1
    have h : a.projection K (a.corootMap K y.toAdd) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨y.toAdd, rfl⟩
    rw [h, ofAdd_zero, map_one]

/-- The inverse image of the identity component of the fixed torus is the
identity component of the fixed centre. -/
private theorem centre_component_iff (ha : IsEllipticTorus a)
    (z : fixedDual (centreAction a)) :
    component (torusAction a) (centreInTorus a z) = 1 ↔ component (centreAction a) z = 1 := by
  have : Module.Finite ℤ (a.lattice K) :=
    (isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1).finite_cocharacterLattice
  have : Module.Finite ℤ (a.atChoice K) := a.atChoice_finite K
  rw [component_eq_one_iff, component_eq_one_iff]
  constructor
  · intro h y hy
    obtain ⟨x, rfl⟩ := (a.corootImage K).mkQ_surjective y
    apply h x
    intro f hf
    obtain ⟨g, hg, hq⟩ := descend_invariant a f hf (invariant_coroot_zero a ha f hf)
    exact (hq x).symm.trans (hy g hg)
  · intro h x hx
    apply h (a.projection K x)
    intro g hg
    exact hx (g.comp (a.projection K)) fun σ y => hg σ (a.projection K y)

/-- Restriction to the preimage torus kills the identity component. -/
private theorem torusToKottwitz_eq_one (ha : IsEllipticTorus a)
    (t : fixedDual (torusAction a)) (ht : component (torusAction a) t = 1) :
    torusToKottwitz a t = 1 := by
  have : Module.Finite ℤ (a.lattice K) :=
    (isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1).finite_cocharacterLattice
  refine Subtype.ext (Subtype.ext (MonoidHom.ext fun y => ?_))
  exact (component_eq_one_iff _ t).mp ht (a.corootMap K y.toAdd)
    fun f hf => invariant_coroot_zero a ha f hf _

/-- The initial exact sequence on components for a regular elliptic torus. -/
theorem kottwitzGroup_exact : KottwitzGroupStatement := by
  intro F _ _ G a ha
  have : Module.Finite ℤ (a.lattice (AlgebraicClosure F)) :=
    (isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1).finite_cocharacterLattice
  have : Module.Finite ℤ (a.scLattice (AlgebraicClosure F)) :=
    (isSplitTorus_baseChange_of_isSepClosure a.scTorus a.scPreimage_isTorus).finite_cocharacterLattice
  have : Module.Finite ℤ (a.atChoice (AlgebraicClosure F)) := a.atChoice_finite _
  have hbij := component_bijective_of_vanishing (scAction a) ha
  have : Finite (Components (scAction a)) := (componentDuality (scAction a)).2.1
  have : Finite (fixedDual (scAction a)) := Finite.of_injective _ hbij.1
  refine ⟨inferInstance, hbij, inferInstance, (componentDuality (centreAction a)).2.1,
    (componentDuality (torusAction a)).2.1, ?_⟩
  let j := (component (torusAction a)).comp (centreInTorus a)
  have hj : Subgroup.connectedComponentOfOne (fixedDual (centreAction a)) = j.ker := by
    apply Subgroup.ext
    intro z
    exact (QuotientGroup.eq_one_iff z).symm.trans (centre_component_iff a ha z).symm
  have hp : Subgroup.connectedComponentOfOne (fixedDual (torusAction a)) ≤
      (torusToKottwitz a).ker := fun t ht =>
    torusToKottwitz_eq_one a ha t ((QuotientGroup.eq_one_iff t).mpr ht)
  let i := QuotientGroup.lift _ j hj.le
  let p := QuotientGroup.lift _ (torusToKottwitz a) hp
  refine ⟨i, p, fun _ => rfl, fun _ => rfl,
    (QuotientGroup.injective_lift_iff _ _ _).mpr hj, ?_⟩
  apply Subgroup.ext
  intro c
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective _ c
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective _ b
    rw [← hb]
    exact (torusToKottwitz_eq_one_iff a _).mpr ⟨z, rfl⟩
  · intro ht
    obtain ⟨z, rfl⟩ := (torusToKottwitz_eq_one_iff a t).mp ht
    exact ⟨component (centreAction a) z, rfl⟩

end Langlands.Stabilization.Elliptic
