import Langlands.Endoscopy.LocalDuality.FiniteTensorProof
import Langlands.Cohomology.Tate.FreeTensorCupProof
import Langlands.Cohomology.Tate.NormZeroCocycleProof
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Contraction

/-! # Detection of crossed homomorphisms by lattice cocycles -/

noncomputable section

namespace Langlands.Tate

open CategoryTheory groupCohomology Representation Endoscopy.LocalDuality
open scoped MonoidalCategory TensorProduct

universe u

variable {G : Type u} [Group G]

/-- Evaluation against lattice cocycles detects degree one in the module of
maps from a lattice. The cocycle in the lattice is the left cup factor. -/
def DetectsLatticeCocycles {C : Type u} [AddCommGroup C] (σ : Representation ℤ G C) : Prop :=
  ∀ (Z : Type u) [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
    (ρ : Representation ℤ G Z) (z : G → Z →+ C),
    (∀ g h x, z (g * h) x = σ g (z h (ρ g⁻¹ x)) + z g x) →
    (∀ b : G → Z, (∀ g h, b (g * h) = b g + ρ g (b h)) →
      ∃ a : G → C, ∀ g h, σ g (z h (ρ g⁻¹ (b g))) = a g + σ g (a h) - a (g * h)) →
    ∃ f : Z →+ C, ∀ g x, z g x = σ g (f (ρ g⁻¹ x)) - f x

open private separate evaluation_eq from
  Langlands.Endoscopy.LocalDuality.FiniteTensorProof

set_option backward.isDefEq.respectTransparency false

variable (A D : Rep.{u} IntegralScalar.{u} G)

private theorem tensor_detect [Fintype G]
    [Module.Free IntegralScalar.{u} D] [Module.Finite IntegralScalar.{u} D]
    (α : H2 A) (hα : IsTateClass A α) (z : cocycles₁ (A ⊗ D))
    (h : ∀ b : G → D →ₗ[IntegralScalar.{u}] IntegralScalar.{u}, IsDualCocycle D b →
      evaluationCup A D b z.val ∈ coboundaries₂ A) : H1π _ z = 0 := by
  obtain ⟨e, he, _⟩ := (finiteTensor freeTensorCup normZeroCocycle G A D α hα).2
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective (H2π A)).mp inferInstance α
  obtain ⟨ξ, hξ⟩ := e.surjective (H1π _ z)
  obtain ⟨x, hx⟩ := Coinvariants.mk_surjective (integralAction D) ξ.val
  obtain ⟨hn, w, hw, hw'⟩ := he a ha ξ x hx
  suffices ξ = 0 by rw [← hξ, this, map_zero]
  apply Subtype.ext
  change ξ.val = 0
  rw [← hx, ← map_zero (Coinvariants.mk (integralAction D))]
  apply separate A D α hα x 0 hn (by simp)
  intro b hb
  obtain ⟨c, hc, hc'⟩ := (normZeroCocycle A D a x hn).2 b hb
  let c' : cocycles₂ A := ⟨_, coboundaries₂_le_cocycles₂ A (h b hb)⟩
  have eq := evaluation_eq A D b hb w z (hw'.trans hξ) c c'
    (by rw [hw, hc]) rfl
  rw [hc', ha, (H2π_eq_zero_iff c').mpr (h b hb)] at eq
  rw [show dualSum D b 0 = 0 by simp [dualSum], ULift.zero_down, zero_smul,
    ← Int.cast_smul_eq_zsmul IntegralScalar.{u}]
  exact eq

section Linear

variable {R : Type u} [CommRing R] (B V : Rep.{u} R G)
  [Module.Free R V] [Module.Finite R V]

private abbrev dualRep := Rep.of V.ρ.dual

private def asMaps : (B ⊗[R] dualRep V) ≃ₗ[R] (V →ₗ[R] B) :=
  (TensorProduct.comm R B (Module.Dual R V)).trans (dualTensorHomEquiv R V B)

private theorem asMaps_action (g : G) (v : B ⊗[R] dualRep V) (x : V) :
    asMaps B V ((B ⊗ dualRep V).ρ g v) x = B.ρ g (asMaps B V v (V.ρ g⁻¹ x)) := by
  induction v using TensorProduct.inductionOn with
  | tmul a f =>
    change f (V.ρ g⁻¹ x) • B.ρ g a = B.ρ g (f (V.ρ g⁻¹ x) • a)
    rw [map_smul]
  | add v w hv hw => simp only [map_add, LinearMap.add_apply, hv, hw]

private theorem asMaps_contract (v : B ⊗[R] dualRep V) (x : V) :
    contractRight B (dualRep V) (Module.evalEquiv R V x) v = asMaps B V v x := by
  induction v using TensorProduct.inductionOn with
  | tmul a f => rfl
  | add v w hv hw => simp only [map_add, LinearMap.add_apply, hv, hw]

private theorem dual_crossed (b : G → dualRep V →ₗ[R] R) (hb : IsDualCocycle (dualRep V) b)
    (g h : G) :
    (Module.evalEquiv R V).symm (b (g * h)) =
      (Module.evalEquiv R V).symm (b g) + V.ρ g ((Module.evalEquiv R V).symm (b h)) := by
  apply (Module.evalEquiv R V).injective
  ext f
  rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    LinearMap.add_apply, hb]
  congr 1
  change b h (f.comp (V.ρ (g⁻¹)⁻¹)) = f (V.ρ g ((Module.evalEquiv R V).symm (b h)))
  rw [inv_inv, ← Module.apply_evalEquiv_symm_apply R V (f.comp (V.ρ g))]
  rfl

end Linear

private def integralMap {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module IntegralScalar.{u} X] [Module IntegralScalar.{u} Y] (f : X →+ Y) :
    X →ₗ[IntegralScalar.{u}] Y where
  toAddHom := f.toAddHom
  map_smul' r x := map_intCast_smul f IntegralScalar.{u} IntegralScalar.{u} r.down x

private def liftAction {Z : Type u} [AddCommGroup Z] (ρ : Representation ℤ G Z) :
    Representation IntegralScalar.{u} G Z where
  toFun g := integralMap (ρ g).toAddMonoidHom
  map_one' := by ext x; exact LinearMap.congr_fun (map_one ρ) x
  map_mul' g h := by ext x; exact LinearMap.congr_fun (map_mul ρ g h) x

private theorem lift_free (Z : Type u) [AddCommGroup Z] [Module.Free ℤ Z] :
    Module.Free IntegralScalar.{u} Z := by
  let _ := RingHomInvPair.of_ringEquiv integralScalarEquiv.{u}
  let _ := RingHomInvPair.of_ringEquiv_symm integralScalarEquiv.{u}
  let e : Z ≃ₛₗ[(↑integralScalarEquiv.{u}.symm : ℤ →+* IntegralScalar.{u})] Z :=
    { AddEquiv.refl Z with map_smul' := by intro n x; rfl }
  exact Module.Free.of_equiv e

/-- For a class formation, evaluation detects degree one with coefficients in
maps from any integral lattice. -/
theorem IsTateClass.detectsLatticeCocycles [Fintype G] {A : Rep.{u} IntegralScalar.{u} G}
    {α : H2 A} (hα : IsTateClass A α) : DetectsLatticeCocycles (integralAction A) := by
  intro Z _ _ _ ρ z hz h
  let V := Rep.of (liftAction ρ)
  let _ : Module.Free IntegralScalar.{u} V := lift_free Z
  let _ : Module.Finite IntegralScalar.{u} V :=
    Module.Finite.of_restrictScalars_finite ℤ IntegralScalar.{u} Z
  let D := dualRep V
  let _ : Module.Free IntegralScalar.{u} D :=
    inferInstanceAs (Module.Free IntegralScalar.{u} (Module.Dual IntegralScalar.{u} V))
  let _ : Module.Finite IntegralScalar.{u} D :=
    inferInstanceAs (Module.Finite IntegralScalar.{u} (Module.Dual IntegralScalar.{u} V))
  let t : G → (A ⊗[IntegralScalar.{u}] D) := fun g => (asMaps A V).symm (integralMap (z g))
  have ht (g : G) (x : V) : asMaps A V (t g) x = z g x :=
    LinearMap.congr_fun ((asMaps A V).apply_symm_apply _) x
  have ht' : t ∈ cocycles₁ (A ⊗ D) := by
    apply (mem_cocycles₁_iff _).mpr
    intro g k
    apply (asMaps A V).injective
    ext x
    rw [map_add, LinearMap.add_apply, asMaps_action, ht, ht, ht]
    exact hz g k x
  have ht0 : H1π (A ⊗ D) ⟨t, ht'⟩ = 0 := by
    apply tensor_detect A D α hα
    intro b hb
    let c (g : G) : Z := (Module.evalEquiv IntegralScalar.{u} V).symm (b g)
    obtain ⟨a, ha⟩ := h c (dual_crossed V b hb)
    refine ⟨a, ?_⟩
    funext ⟨g,k⟩
    change A.ρ g (a k) - a (g * k) + a g = contractRight A D (b g) ((A ⊗ D).ρ g (t k))
    have he : contractRight A D (b g) ((A ⊗ D).ρ g (t k)) =
        asMaps A V ((A ⊗ D).ρ g (t k)) (c g) := by
      rw [← asMaps_contract]
      dsimp only [c]
      rw [LinearEquiv.apply_symm_apply]
    rw [he, asMaps_action, ht, add_comm, ← add_sub_assoc]
    exact (ha g k).symm
  obtain ⟨v, hv⟩ := (H1π_eq_zero_iff _).mp ht0
  refine ⟨(asMaps A V v).toAddMonoidHom, ?_⟩
  intro g x
  have he : (A ⊗ D).ρ g v - v = t g := congrFun hv g
  rw [← ht, ← he, map_sub, LinearMap.sub_apply, asMaps_action]
  rfl

end Langlands.Tate
