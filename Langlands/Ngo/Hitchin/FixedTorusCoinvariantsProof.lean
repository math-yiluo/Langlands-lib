import Langlands.Ngo.Hitchin.FixedTorusCoinvariants
import Langlands.GroupScheme.SmoothMultiplicationEtale
import Langlands.AbelianScheme.SplitSemiabelianMultiplication
import Langlands.AlgebraicGeometry.Morphisms.GenericFiniteness
import Mathlib.RepresentationTheory.Invariants

/-! # Finite cocharacter coinvariants and fixed subgroup schemes -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

universe u v w d
open CategoryTheory AlgebraicGeometry Representation
open Langlands.GroupScheme Langlands.AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin

namespace PowerCoordinates

variable {S : Scheme.{u}} {J T V : CommGroupScheme S}
  {I : Type v} [Fintype I] {N : Type w} [AddCommGroup N]
  {G : Type d} [Group G] [Fintype G]

omit [Fintype I] in
/-- A finite quotient cannot have a nonzero image in the lattice. -/
private theorem norm_vanishes (b : Module.Basis I ℤ N) (ρ : Representation ℤ G N)
    [Finite ρ.Coinvariants] (x : N) : ∑ g : G, ρ g x = 0 := by
  let f := Coinvariants.lift ρ ρ.norm (norm_comp_self ρ)
  have h := congrArg f (card_nsmul_eq_zero' (x := Coinvariants.mk ρ x))
  rw [map_nsmul, map_zero] at h
  have : Module.Free ℤ N := Module.Free.of_basis b
  have : HasUniqueDiv N := .of_isTorsionFree ℤ N
  have hn : ρ.norm x = 0 := (nsmul_eq_zero_iff_right Nat.card_pos.ne').mp h
  simpa only [Representation.norm, LinearMap.sum_apply] using hn

/-- The matrix norm vanishes as a homomorphism of group schemes. -/
theorem matrixAction_sum_zero (D : PowerCoordinates J T I) (b : Module.Basis I ℤ N)
    (ρ : Representation ℤ G N) [Finite ρ.Coinvariants] :
    (∑ g : G, (D.matrixAction b ρ 1 g).asHom) = 0 := by
  apply D.proj_ext
  intro j
  change (∑ g : G, D.matrix b (ρ g) (𝟙 J)) ≫ D.proj j = _
  rw [Preadditive.sum_comp, Limits.zero_comp]
  simp only [matrix_proj, Category.comp_id]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have h := congrArg (fun x => b.repr x j) (norm_vanishes b ρ (b i))
  simp only [map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.zero_apply] at h
  rw [← Finset.sum_smul, h, zero_smul]

theorem fixedGroup_killed (C : PowerCoordinates T V G) (a : G →* CategoryTheory.End T)
    (h : (∑ g : G, (a g).asHom) = 0) :
    Fintype.card G • 𝟙 (C.fixedGroup a) = 0 := by
  have hn : C.fixedNorm a = 0 := by
    apply CommGroupScheme.kernel_hom_ext (C.coboundary a)
    rw [C.fixedNorm_inclusion, h, Limits.zero_comp]
  rw [← C.inclusion_fixedNorm, hn, Limits.comp_zero]

end PowerCoordinates

private theorem finite_unramified_subgroup {k : Type u} [Field k]
    {H T : CommGroupScheme (Spec (.of k))} [Smooth T.X.hom] [IsAffineHom H.X.hom]
    (i : H ⟶ T) (hi : IsImmersion (CommGroupScheme.groupHom i).hom.hom.left)
    (n : ℕ) (hu : IsUnit (n : k)) (hn : n • 𝟙 H = 0) :
    IsFinite H.X.hom ∧ FormallyUnramified H.X.hom := by
  have hu' : IsUnit (n : Γ(Spec (.of k), ⊤)) := by
    simpa only [map_natCast] using hu.map (Scheme.ΓSpecIso (.of k)).inv.hom
  have he : Etale (CommGroupScheme.groupHom (n • 𝟙 T)).hom.hom.left := by
    rw [AbelianScheme.SplitSemiabelianMultiplication.groupHom_nsmul_id]
    exact multiplication_etale_of_smooth T.toGrp n hu'
  have hzero : i ≫ (n • 𝟙 T) = 0 := by
    rw [Preadditive.comp_nsmul, Category.comp_id]
    simpa only [Preadditive.nsmul_comp, Category.id_comp, Limits.zero_comp] using
      congrArg (fun f => f ≫ i) hn
  have hcomp : FormallyUnramified (H.X.hom ≫ η[T.X].left) := by
    change FormallyUnramified (CommGroupScheme.groupHom (0 : H ⟶ T)).hom.hom.left
    rw [← hzero]
    change FormallyUnramified ((CommGroupScheme.groupHom i).hom.hom.left ≫
      (CommGroupScheme.groupHom (n • 𝟙 T)).hom.hom.left)
    exact MorphismProperty.comp_mem @FormallyUnramified _ _ inferInstance inferInstance
  have hur := FormallyUnramified.of_comp H.X.hom η[T.X].left
  have hft : LocallyOfFiniteType H.X.hom := by
    rw [← (CommGroupScheme.groupHom i).hom.hom.w]
    infer_instance
  have hq := GenericFiniteness.locallyQuasiFinite_of_formallyUnramified H.X.hom
  exact ⟨IsFinite.of_locallyQuasiFinite _, hur⟩

open PowerCoordinates in
theorem fixedTorusCoinvariants : FixedTorusCoinvariantsStatement.{u,v,w,d} := by
  intro k _ I _ N _ b G _ _ ρ hfin
  have : Smooth (Gm (Spec (.of k))).X.hom := smooth_gm _
  let D := canonical (Gm (Spec (.of k))) I
  let C := canonical (power (Gm (Spec (.of k))) I) G
  let a := D.matrixAction b ρ 1
  have hk := C.fixedGroup_killed a (D.matrixAction_sum_zero b ρ)
  refine ⟨hk, fun hu => finite_unramified_subgroup (C.fixedInclusion a) ?_ _ hu hk⟩
  exact kernelι_isImmersion (CommGroupScheme.groupHom (C.coboundary a))

end Langlands.Ngo.Hitchin
