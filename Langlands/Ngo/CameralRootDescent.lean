import Langlands.Ngo.EtaleTwist
import Langlands.GroupScheme.SchemeActionRationalOrbit
import Langlands.GroupScheme.RelativeLevi.MultiplicationDescent
import Langlands.AlgebraicGeometry.SchemeFlatPropertyDescent
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-! # Étale descent of an affine open specified on geometric points -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme
universe u v
namespace Langlands.Ngo.Cameral.RootDescent

variable {M S : Scheme.{u}}

lemma geometric_point (x : M) :
    ∃ (L : Type u) (_ : Field L) (_ : IsAlgClosed L) (p : Spec (.of L) ⟶ M),
      p (IsLocalRing.closedPoint L) = x := by
  let L := AlgebraicClosure (M.residueField x)
  exact ⟨L, inferInstance, inferInstance, Spec.map (CommRingCat.ofHom
    (algebraMap (M.residueField x) L)) ≫ M.fromSpecResidueField x,
    M.fromSpecResidueField_apply x _⟩

/-- The geometric predicate cuts out an open subscheme with affine inclusion
if it does so on an étale cover. -/
theorem descend (G : ∀ (L : Type u) [Field L] [IsAlgClosed L], (Spec (.of L) ⟶ M) → Prop)
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) M)
    (h : ∀ i, ∃ (V : Scheme.{u}) (j : V ⟶ 𝒰.X i), IsOpenImmersion j ∧ IsAffineHom j ∧
      ∀ (L : Type u) [Field L] [IsAlgClosed L] (p : Spec (.of L) ⟶ 𝒰.X i),
        G L (p ≫ 𝒰.f i) ↔ p (IsLocalRing.closedPoint L) ∈ Set.range j) :
    ∃ U : M.Opens, IsAffineHom U.ι ∧ ∀ (L : Type u) [Field L] [IsAlgClosed L]
      (p : Spec (.of L) ⟶ M), G L p ↔ p (IsLocalRing.closedPoint L) ∈ U := by
  choose V j hj ha hG using h
  have he (i : 𝒰.I₀) : Etale (𝒰.f i) := 𝒰.map_prop i
  let U : M.Opens := ⟨⋃ i, Set.range (j i ≫ 𝒰.f i),
    isOpen_iUnion fun i => (j i ≫ 𝒰.f i).isOpenMap.isOpen_range⟩
  have hu (L : Type u) [Field L] [IsAlgClosed L] (p : Spec (.of L) ⟶ M) :
      G L p ↔ p (IsLocalRing.closedPoint L) ∈ U := by
    change _ ↔ _ ∈ ⋃ i, Set.range (j i ≫ 𝒰.f i)
    rw [Set.mem_iUnion]
    constructor
    · intro hp
      obtain ⟨i, x, hx⟩ := 𝒰.exists_eq (p (IsLocalRing.closedPoint L))
      obtain ⟨q, rfl⟩ := exists_rationalPoint_lift_of_mem_range (𝒰.f i) p ⟨x, hx⟩
      obtain ⟨y, hy⟩ := (hG i L q).mp hp
      exact ⟨i, y, congrArg (𝒰.f i) hy⟩
    · rintro ⟨i, hi⟩
      obtain ⟨q, rfl⟩ := exists_rationalPoint_lift_of_mem_range (j i ≫ 𝒰.f i) p hi
      rw [← Category.assoc]
      exact (hG i L (q ≫ j i)).mpr ⟨_, rfl⟩
  refine ⟨U, RelativeLevi.property_of_etaleCover @IsAffineHom 𝒰 U.ι fun i => ?_, hu⟩
  have hr : Set.range (pullback.snd U.ι (𝒰.f i)) = Set.range (j i) := by
    rw [Scheme.Pullback.range_snd, U.range_ι]
    ext x
    obtain ⟨L, _, _, p, rfl⟩ := geometric_point x
    exact (hu L (p ≫ 𝒰.f i)).symm.trans (hG i L p)
  rw [← IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr]
  infer_instance

/-- Refine the frame cover by affine charts. -/
lemma framed_cover {D : Type v} [Group D] (ρ : EtaleRightTorsor S D) (f : M ⟶ S) :
    ∃ 𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) M,
      ∀ i, IsAffine (𝒰.X i) ∧ Nonempty (ρ.F.obj (op (Over.mk (𝒰.f i ≫ f)))) := by
  obtain ⟨𝒱, hv⟩ := (ρ.pullback f).locally_nonempty
  let I := Σ i, (𝒱.X i).affineCover.I₀
  let Y (a : I) := (𝒱.X a.1).affineCover.X a.2
  let g (a : I) : Y a ⟶ M := (𝒱.X a.1).affineCover.f a.2 ≫ 𝒱.f a.1
  have hc (x : M) : ∃ (a : I) (y : Y a), g a y = x := by
    obtain ⟨i, z, rfl⟩ := 𝒱.exists_eq x
    obtain ⟨j, y, rfl⟩ := (𝒱.X i).affineCover.exists_eq z
    exact ⟨⟨i, j⟩, y, rfl⟩
  have he (a : I) : Etale (g a) := by
    have : Etale (𝒱.f a.1) := 𝒱.map_prop a.1
    unfold g
    infer_instance
  refine ⟨Scheme.Cover.mkOfCovers (P := @Etale) I Y g hc he, fun a => ?_⟩
  let b : Over.mk (g a ≫ f) ⟶ Over.mk (𝒱.f a.1 ≫ f) :=
    Over.homMk ((𝒱.X a.1).affineCover.f a.2) (Category.assoc _ _ _).symm
  exact ⟨inferInstanceAs (IsAffine ((𝒱.X a.1).affineCover.X a.2)),
    ⟨ρ.F.map b.op (hv a.1).some⟩⟩

end Langlands.Ngo.Cameral.RootDescent
