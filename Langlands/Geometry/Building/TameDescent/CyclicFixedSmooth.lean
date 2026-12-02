import Langlands.Geometry.Building.TameDescent.WeilRestriction
import Langlands.GroupScheme.EndomorphismFixedSubgroup
import Langlands.GroupScheme.Lie.SubgroupEqualityProof
import Langlands.GroupScheme.Torus.FixedSubgroupSmoothAlgebraBridge
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! # Smooth affine fixed subgroups of finite cyclic actions of invertible order -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Geometry.Building

open Langlands.GroupScheme

private theorem exists_invariant_lift {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [Algebra.FormallySmooth R A] {Θ : Type u} [Group Θ] [Fintype Θ]
    (hn : IsUnit (Fintype.card Θ : R)) (σ : Θ → A →ₐ[R] A)
    (hσ : ∀ s t x, σ t (σ s x) = σ (s * t) x) (I : Ideal B) (hI : I ^ 2 = ⊥)
    (f : A →ₐ[R] B ⧸ I) (hf : ∀ t x, f (σ t x) = f x) :
    ∃ k : A →ₐ[R] B, (Ideal.Quotient.mkₐ R I).comp k = f ∧
      ∀ t x, k (σ t x) = k x := by
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective R A I hI f
  have hg' (x : A) : (Ideal.Quotient.mkₐ R I) (g x) = f x := DFunLike.congr_fun hg x
  let n : Bˣ := Units.map (algebraMap R B).toMonoidHom hn.unit
  have hnB : (n : B) = (Fintype.card Θ : B) := by
    change algebraMap R B (hn.unit : R) = _
    rw [hn.unit_spec, map_natCast]
  let invN : B := ↑n⁻¹
  have hinvN : invN * (Fintype.card Θ : B) = 1 := by
    rw [← hnB]
    exact n.inv_mul
  have hscale (v : B) : invN * (Fintype.card Θ • v) = v := by
    rw [nsmul_eq_mul, ← mul_assoc, hinvN, one_mul]
  let δ (t : Θ) (x : A) := g (σ t x) - g x
  have hδ (t : Θ) (x : A) : δ t x ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk R]
    change (Ideal.Quotient.mkₐ R I) (g (σ t x) - g x) = 0
    rw [map_sub, hg', hg', hf, sub_self]
  have hmul {x y : B} (hx : x ∈ I) (hy : y ∈ I) : x * y = 0 := by
    have h : x * y ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hx hy
    rw [hI] at h
    exact h
  have hδmul (t : Θ) (x y : A) : δ t (x * y) = g x * δ t y + δ t x * g y := by
    have h := hmul (hδ t x) (hδ t y)
    dsimp [δ] at h ⊢
    rw [map_mul, map_mul, map_mul]
    linear_combination h
  let d (x : A) := invN * ∑ t : Θ, δ t x
  have hd (x : A) : d x ∈ I :=
    I.mul_mem_left _ (I.sum_mem fun t _ => hδ t x)
  let k : A →ₐ[R] B :=
    { toFun := fun x => g x + d x
      map_one' := by simp [d, δ]
      map_zero' := by simp [d, δ]
      map_add' := by
        intro x y
        have hδadd (t : Θ) : δ t (x + y) = δ t x + δ t y := by
          simp only [δ, map_add]
          ring
        simp only [d, hδadd, Finset.sum_add_distrib, mul_add, map_add]
        ring
      map_mul' := by
        intro x y
        have h : d x * d y = 0 := hmul (hd x) (hd y)
        simp only [map_mul, add_mul, mul_add, h, add_zero]
        have hdmul : d (x * y) = g x * d y + d x * g y := by
          simp only [d, hδmul, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, mul_assoc, mul_add]
          ring
        rw [hdmul]
        ring
      commutes' := by
        intro r
        simp [d, δ] }
  have hk (x : A) : k x = invN * ∑ t : Θ, g (σ t x) := by
    change g x + invN * ∑ t : Θ, (g (σ t x) - g x) = _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, mul_sub, hscale]
    ring
  refine ⟨k, ?_, ?_⟩
  · apply AlgHom.ext
    intro x
    change (Ideal.Quotient.mkₐ R I) (g x + d x) = f x
    rw [map_add, ← AlgHom.comp_apply, hg, Ideal.Quotient.mkₐ_eq_mk R,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hd x), add_zero]
  · intro s x
    simp only [hk, hσ]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft s) (fun t => g (σ t x))

variable {S : Scheme.{u}} {Θ : Type u} [Group Θ] {H C : GroupScheme S}

private theorem fixed_generator_iff (θ : Θ →* Aut H) {s : Θ}
    (hs : ∀ t : Θ, t ∈ Subgroup.zpowers s) {T : Over S} (p : T ⟶ H.X) :
    p ≫ (θ s).asIso.hom.hom.hom = p ↔ ∀ t, p ≫ (θ t).asIso.hom.hom.hom = p := by
  refine ⟨?_, fun h => h s⟩
  intro hp
  let P : Subgroup Θ :=
    { carrier := {t | p ≫ (θ t).asIso.hom.hom.hom = p}
      one_mem' := by simp [Aut.one_asIso]
      mul_mem' := by
        intro t v ht hv
        change p ≫ (θ (t * v)).asIso.hom.hom.hom = p
        rw [map_mul, Aut.mul_asIso, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc]
        rw [show p ≫ (θ v).asIso.hom.hom.hom = p from hv]
        exact ht
      inv_mem' := by
        intro t ht
        change p ≫ (θ t).asIso.hom.hom.hom = p at ht
        change p ≫ (θ t⁻¹).asIso.hom.hom.hom = p
        rw [map_inv, Aut.inv_asIso, Iso.symm_hom]
        have hid := congrArg (fun j : H ⟶ H => j.hom.hom) (θ t).asIso.hom_inv_id
        rw [Grp.comp_hom_hom] at hid
        calc
          p ≫ (θ t).asIso.inv.hom.hom =
              (p ≫ (θ t).asIso.hom.hom.hom) ≫ (θ t).asIso.inv.hom.hom :=
            congrArg (fun q : T ⟶ H.X => q ≫ (θ t).asIso.inv.hom.hom) ht.symm
          _ = p := by simp [Category.assoc, hid] }
  intro t
  exact (Subgroup.zpowers_le.mpr (show s ∈ P from hp)) (hs t)

/-- The fixed-point representation of a cyclic action is the equalizer for a generator. -/
theorem isFixedPointRepresentation_iff_endomorphismFixed (θ : Θ →* Aut H) (i : C ⟶ H)
    {s : Θ} (hs : ∀ t : Θ, t ∈ Subgroup.zpowers s) :
    IsFixedPointRepresentation θ i ↔
      (endomorphismFixedSubgroup (θ s).asIso.hom).IsRepresentedBy i := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    ext T p
    exact SubgroupFunctor.mem_range.trans ((h.2 T p).trans (fixed_generator_iff θ hs p).symm)
  · intro h
    refine ⟨h.1, fun T p => ?_⟩
    rw [← SubgroupFunctor.mem_range, h.2, mem_endomorphismFixedSubgroup]
    exact fixed_generator_iff θ hs p

section Smooth

variable {R : CommRingCat.{u}} {Θ : Type u} [Group Θ] [Fintype Θ]
  {H C : GroupScheme (Spec R)} [IsAffineHom H.X.hom] [Smooth H.X.hom]

/-- A closed fixed subgroup of a smooth affine group is smooth if the order of the
acting finite group is a unit in the Noetherian base ring. -/
theorem smooth_of_isFixedPointRepresentation [IsNoetherianRing R]
    (θ : Θ →* Aut H) (hn : IsUnit (Fintype.card Θ : R)) (i : C ⟶ H)
    (hi : IsFixedPointRepresentation θ i) (hcl : IsClosedSubgroup i) : Smooth C.X.hom := by
  let : IsClosedImmersion i.hom.hom.left := hcl
  let : IsAffineHom C.X.hom := by
    have h : IsAffineHom (i.hom.hom.left ≫ H.X.hom) := inferInstance
    simpa only [Over.w] using h
  let : LocallyOfFiniteType C.X.hom := by
    have h : LocallyOfFiniteType (i.hom.hom.left ≫ H.X.hom) := inferInstance
    simpa only [Over.w] using h
  let : Algebra.Smooth R (Lie.coordinateAlgebra H) :=
    Diagonalizable.FixedSubgroupSmoothAlgebraBridge.coordinateAlgebra_smooth H
  let σ : Θ → Lie.coordinateAlgebra H →ₐ[R] Lie.coordinateAlgebra H :=
    fun t => Lie.restrictionMap (θ t).asIso.hom
  have hσ (s t : Θ) (x : Lie.coordinateAlgebra H) : σ t (σ s x) = σ (s * t) x := by
    change _ = Lie.restrictionMap (θ (s * t)).asIso.hom x
    rw [map_mul, Aut.mul_asIso, Iso.trans_hom]
    unfold Lie.restrictionMap
    rw [Grp.comp_hom_hom, ← Category.assoc, Lie.pointCoordinates_comp_hom]
    rfl
  have := hi.1
  let : Algebra.FormallySmooth R (Lie.coordinateAlgebra C) :=
    Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f => by
      let x₀ : Lie.AffinePoints C (B ⧸ I) := (Lie.pointCoordinates C).symm f
      let y₀ : Lie.AffinePoints H (B ⧸ I) := x₀ ≫ i.hom.hom
      have hy₀ (t : Θ) : y₀ ≫ (θ t).asIso.hom.hom.hom = y₀ :=
        (hi.2 _ y₀).mp ⟨x₀, rfl⟩ t
      let g := Lie.pointCoordinates H y₀
      have hg (t : Θ) (a : Lie.coordinateAlgebra H) : g (σ t a) = g a := by
        have h := congrArg (Lie.pointCoordinates H) (hy₀ t)
        rw [Lie.pointCoordinates_comp_hom] at h
        exact DFunLike.congr_fun h a
      obtain ⟨k, hk, hkt⟩ := exists_invariant_lift (R := R) hn σ hσ I hI g hg
      let y : Lie.AffinePoints H B := (Lie.pointCoordinates H).symm k
      have hy (t : Θ) : y ≫ (θ t).asIso.hom.hom.hom = y := by
        apply (Lie.pointCoordinates H).injective
        rw [Lie.pointCoordinates_comp_hom]
        change ((Lie.pointCoordinates H) ((Lie.pointCoordinates H).symm k)).comp (σ t) = _
        rw [Equiv.apply_symm_apply]
        exact AlgHom.ext (hkt t)
      obtain ⟨x, hx⟩ := (hi.2 _ y).mpr hy
      refine ⟨Lie.pointCoordinates C x, ?_⟩
      have hx₀ : Lie.affineMap C (Ideal.Quotient.mkₐ R I) x = x₀ := by
        rw [← cancel_mono i.hom.hom]
        apply (Lie.pointCoordinates H).injective
        rw [Lie.affineMap_apply, Category.assoc, hx, ← Lie.affineMap_apply,
          Lie.pointCoordinates_naturality, Equiv.apply_symm_apply, hk]
      rw [← Lie.pointCoordinates_naturality, hx₀, Equiv.apply_symm_apply]
  let : Algebra.FinitePresentation R (Lie.coordinateAlgebra C) :=
    Algebra.FinitePresentation.of_finiteType.mp (Lie.coordinateAlgebraFiniteType C)
  let : Algebra.Smooth R (Lie.coordinateAlgebra C) := {}
  exact Diagonalizable.FixedSubgroupSmoothAlgebraBridge.smooth_of_coordinateAlgebra_smooth C

end Smooth

/-- Over a Noetherian base ring, a finite cyclic action of invertible order on a
smooth affine group scheme has a closed smooth fixed-point group scheme. -/
def CyclicFixedSubgroupSmoothStatement : Prop :=
  ∀ (R : CommRingCat.{u}) [IsNoetherianRing R] (H : GroupScheme (Spec R))
    [IsAffineHom H.X.hom] [Smooth H.X.hom]
    (Θ : Type u) [Group Θ] [Fintype Θ] [IsCyclic Θ],
    IsUnit (Fintype.card Θ : R) → ∀ θ : Θ →* Aut H,
      ∃ (C : GroupScheme (Spec R)) (i : C ⟶ H),
        IsFixedPointRepresentation θ i ∧ IsClosedSubgroup i ∧ Smooth C.X.hom

theorem cyclicFixedSubgroupSmooth : CyclicFixedSubgroupSmoothStatement.{u} := by
  intro R _ H _ _ Θ _ _ _ hn θ
  obtain ⟨s, hs⟩ := IsCyclic.exists_generator (α := Θ)
  obtain ⟨C, i, hi, hcl⟩ := endomorphismFixedSubgroup_isClosedRepresentable (θ s).asIso.hom
  have hfix := (isFixedPointRepresentation_iff_endomorphismFixed θ i hs).mpr hi
  exact ⟨C, i, hfix, hcl, smooth_of_isFixedPointRepresentation θ hn i hfix hcl⟩

end Langlands.Geometry.Building
