import Langlands.Stabilization.Geometric.Descent.ParameterBoundary

/-! # Local fixed lifts and the twist subgroup -/

noncomputable section

open CategoryTheory Langlands.Galois Langlands.ProfiniteCohomology Langlands.GaloisCohomology
open NumberField IsDedekindDomain
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open Elliptic.KerOneFiniteLevel

variable {F : Type} [Field F]
  {A B : Rep.{0} ℤ Gal(AlgebraicClosure F/F)} [IsSmoothRep A] [IsSmoothRep B] (f : A ⟶ B)

local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- A class in the geometric quotient has a representative fixed along `d`. -/
def HasFixedLift {H : Type} [Group H] (d : H →* Γ) (q : B ⧸ ambient f) : Prop :=
  ∃ t : B, quotient f t = q ∧ ∀ g, B.ρ (d g) t = t

/-- For an injection, a fixed quotient class produces an actual continuous cocycle. -/
theorem exists_push_boundary (hf : Function.Injective f.hom) (b : B)
    (h : ∀ g : Γ, quotient f (B.ρ g b) = quotient f b) :
    ∃ z : cocycles A 1, push f z = boundary B b := by
  let u := Function.invFun f.hom
  let v := fun g => B.ρ g b - b
  have hu (g : Γ) : f.hom (u (v g)) = v g :=
    Function.invFun_eq (QuotientAddGroup.eq_iff_sub_mem.mp (h g) : v g ∈ ambient f)
  have hm (g k : Γ) : u (v (g * k)) = u (v g) + A.ρ g (u (v k)) := by
    apply hf
    rw [map_add, Rep.hom_comm_apply, hu, hu, hu]
    dsimp only [v]
    rw [map_mul, Module.End.mul_apply, map_sub]
    abel
  have hv : IsLocallyConstant v := (isLocallyConstant_apply B b).comp (fun x => x - b)
  refine ⟨toCocycle A _ (hv.comp u) hm, ?_⟩
  apply Elliptic.KerOneFiniteLevel.cocycles_ext
  intro g
  rw [val_push, val_toCocycle, val_boundary]
  exact hu g

/-- A local coboundary is exactly the correction that fixes a lift. -/
theorem hasFixedLift_iff (hf : Function.Injective f.hom) (b : B) (z : cocycles A 1)
    (hz : push f z = boundary B b) {H : Type} [Group H] (d : H →* Γ) :
    HasFixedLift f d (quotient f b) ↔ ∃ a : A, ∀ g, val A z (d g) = A.ρ (d g) a - a := by
  have eqn (g : H) : f.hom (val A z (d g)) = B.ρ (d g) b - b := by
    rw [← val_push, hz, val_boundary]
  constructor
  · rintro ⟨t, ht, ht'⟩
    obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_iff_sub_mem.mp ht.symm : b - t ∈ ambient f)
    change f.hom a = b - t at ha
    refine ⟨a, fun g => hf ?_⟩
    rw [eqn, map_sub, Rep.hom_comm_apply, ha, map_sub, ht' g]
    abel
  · rintro ⟨a, ha⟩
    refine ⟨b - f.hom a, Eq.symm (QuotientAddGroup.eq_iff_sub_mem.mpr ⟨a, ?_⟩), fun g => ?_⟩
    · change f.hom a = b - (b - f.hom a)
      abel
    · have he := eqn g
      rw [ha, map_sub, Rep.hom_comm_apply] at he
      rw [map_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mpr he.symm

variable [NumberField F]

theorem hasFixedLift_local_iff (hf : Function.Injective f.hom) (b : B) (z : cocycles A 1)
    (hz : push f z = boundary B b) {Kv : Type} [Field Kv] [Algebra F Kv]
    (ι : AlgebraicClosure F →ₐ[F] AlgebraicClosure Kv) :
    HasFixedLift f (decompositionMonoidHom Kv ι) (quotient f b) ↔
      (localCohomologyMap Kv ι A 1).hom (cohomologyπ A 1 z) = 0 := by
  rw [hasFixedLift_iff f hf b z hz, localCohomologyMap_eq_map, map_cohomologyπ_eq_zero_iff]
  rfl

/-- Fixed representatives at every finite and real place. -/
def HasLocalLifts (q : B ⧸ ambient f) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 F), HasFixedLift f
    (decompositionMonoidHom (v.adicCompletion F) ((PlaceEmbeddings.standard F).finite v)) q) ∧
  (∀ w : {w : InfinitePlace F // w.IsReal}, HasFixedLift f
    (decompositionMonoidHom w.1.Completion ((PlaceEmbeddings.standard F).infinite w.1)) q)

theorem hasLocalLifts_iff (hf : Function.Injective f.hom) (b : B) (z : cocycles A 1)
    (hz : push f z = boundary B b) :
    HasLocalLifts f (quotient f b) ↔ z ∈ localKernel A := by
  change _ ↔ cohomologyπ A 1 z ∈ absoluteSha (PlaceEmbeddings.standard F) A 1
  rw [mem_absoluteSha]
  constructor
  · rintro ⟨hv, hw⟩
    exact ⟨fun v => (hasFixedLift_local_iff f hf b z hz _).mp (hv v),
      fun w h => (hasFixedLift_local_iff f hf b z hz _).mp (hw ⟨w, h⟩)⟩
  · rintro ⟨hv, hw⟩
    exact ⟨fun v => (hasFixedLift_local_iff f hf b z hz _).mpr (hv v),
      fun w => (hasFixedLift_local_iff f hf b z hz _).mpr (hw w.val w.property)⟩

/-- Twists are the globally fixed classes which have local fixed lifts. -/
theorem mem_twists_iff_fixed_lifts (hf : Function.Injective f.hom) (b : B) :
    quotient f b ∈ twists f ↔
      (∀ g : Γ, quotient f (B.ρ g b) = quotient f b) ∧ HasLocalLifts f (quotient f b) := by
  constructor
  · intro h
    obtain ⟨z, hz, he⟩ := (mem_twists f b).mp h
    exact ⟨fixed_mod_ambient f h, (hasLocalLifts_iff f hf b z he).mpr hz⟩
  · rintro ⟨h, hl⟩
    obtain ⟨z, he⟩ := exists_push_boundary f hf b h
    exact (mem_twists f b).mpr ⟨z, (hasLocalLifts_iff f hf b z he).mp hl, he⟩

end Langlands.Stabilization.Geometric.Descent.Parameter
