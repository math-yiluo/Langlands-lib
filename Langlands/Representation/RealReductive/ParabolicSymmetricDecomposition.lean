import Langlands.Representation.RealReductive.ParabolicDiscriminant
import Langlands.Representation.RealReductive.ZeroLeviMinimalPair

/-! # Symmetric directions in the parabolic decomposition -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Langlands.LinearLieGroup Module
namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "L" => P.leviGroup.lieAlgebra
local notation "M" => P.zeroLevi.lieAlgebra

/-- Addition of the norm-one Levi and the split part inside the Levi Lie algebra. -/
def zeroLeviSplitEquiv : (M × P.splitPart) ≃ₗ[ℝ] L := by
  let i : M →ₗ[ℝ] L := Submodule.inclusion fun _ h => P.mem_leviGroup_lieAlgebra.mpr
    (P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp h).1
  let j : P.splitPart →ₗ[ℝ] L := Submodule.inclusion fun _ h =>
    P.mem_leviGroup_lieAlgebra.mpr (P.splitPart_le_leviLie h)
  refine LinearEquiv.ofBijective (i.coprod j) ⟨?_, ?_⟩
  · rintro ⟨x,a⟩ ⟨y,b⟩ he
    have h : (x : A) + a = (y : A) + b := congrArg Subtype.val he
    have hs := congrArg P.splitProj h
    rw [map_add, map_add, (P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp x.property).2,
      (P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp y.property).2,
      P.splitProj_of_mem a.property, P.splitProj_of_mem b.property, zero_add, zero_add] at hs
    obtain rfl : a = b := Subtype.ext hs
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  · intro x
    have hx := P.mem_leviGroup_lieAlgebra.mp x.property
    refine ⟨(⟨_, P.mem_zeroLevi_lieAlgebra.mpr (P.sub_splitProj_mem_zeroLeviLieAlgebra hx)⟩,
      ⟨_, P.splitProj_mem x⟩), ?_⟩
    exact Subtype.ext (sub_add_cancel (x : A) (P.splitProj x))

@[simp] theorem coe_zeroLeviSplitEquiv (x : M) (a : P.splitPart) :
    (P.zeroLeviSplitEquiv (x,a) : A) = (x : A) + a := rfl

local notation "D" => P.leviNilradicalDecomposition
local notation "E" => P.zeroLeviSplitEquiv

private theorem dagger_decomposition (x y : P.nilradical) (m : M) (a : P.splitPart) :
    R.daggerLie (D (x, E (m,a), y)) = D (y, E (P.zeroLevi.daggerLie m,a), x) := by
  apply Subtype.ext
  change R.dagger ((x : A) + (((m : A) + a) + R.dagger (y : A))) =
    (y : A) + ((P.zeroLevi.dagger (m : A) + a) + R.dagger (x : A))
  rw [map_add, map_add, map_add, P.zeroLevi_dagger, P.dagger_eq _ a.property,
    R.dagger.apply_apply]
  abel

private def symmetricAssembly :
    (P.nilradical × P.zeroLevi.pSpace × P.splitPart) →ₗ[ℝ] R.pSpace where
  toFun z := ⟨D (z.1, E (z.2.1, z.2.2), z.1), by
    have hm : P.zeroLevi.daggerLie (z.2.1 : M) = z.2.1 :=
      Subtype.ext (P.zeroLevi.mem_pSpace.mp z.2.1.property)
    apply R.mem_pSpace.mpr
    exact congrArg Subtype.val ((P.dagger_decomposition _ _ _ _).trans (by rw [hm]))⟩
  map_add' z w := by
    apply Subtype.ext
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, ← map_add, Prod.mk_add_mk]
  map_smul' r z := by
    apply Subtype.ext
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, RingHom.id_apply,
      ← map_smul, Prod.smul_mk]

/-- In the symmetric subspace the two nilradical coordinates agree. -/
def symmetricParabolicEquiv : (P.nilradical × P.zeroLevi.pSpace × P.splitPart) ≃ₗ[ℝ] R.pSpace := by
  refine LinearEquiv.ofBijective P.symmetricAssembly ⟨?_, ?_⟩
  · rintro ⟨x,m,a⟩ ⟨y,n,b⟩ h
    have hd := congrArg (fun z : R.pSpace => z.val) h
    change D (x, E (m,a), x) = D (y, E (n,b), y) at hd
    obtain ⟨rfl,he⟩ := Prod.mk.inj ((D).injective hd)
    obtain ⟨hm,rfl⟩ := Prod.mk.inj ((E).injective (Prod.mk.inj he).1)
    obtain rfl : m = n := Subtype.ext hm
    rfl
  · rintro ⟨X,hX⟩
    obtain ⟨⟨x,l,y⟩,rfl⟩ := (D).surjective X
    obtain ⟨⟨m,a⟩,rfl⟩ := (E).surjective l
    have hf : R.daggerLie (D (x, E (m,a), y)) = D (x, E (m,a), y) :=
      Subtype.ext (R.mem_pSpace.mp hX)
    rw [P.dagger_decomposition] at hf
    have he := (D).injective hf
    obtain rfl : y = x := congrArg Prod.fst he
    have hm : P.zeroLevi.daggerLie m = m := congrArg Prod.fst
      ((E).injective (congrArg (fun z => z.2.1) he))
    exact ⟨(y, ⟨m, P.zeroLevi.mem_pSpace.mpr (congrArg Subtype.val hm)⟩, a), rfl⟩

theorem finrank_parabolic_lieAlgebra :
    finrank ℝ R.lieAlgebra = 2 * finrank ℝ P.nilradical + finrank ℝ M + finrank ℝ P.splitPart := by
  rw [← (D).finrank_eq, finrank_prod, finrank_prod, ← (E).finrank_eq, finrank_prod]
  omega

theorem finrank_parabolic_pSpace :
    finrank ℝ R.pSpace = finrank ℝ P.nilradical + finrank ℝ P.zeroLevi.pSpace +
      finrank ℝ P.splitPart := by
  rw [← P.symmetricParabolicEquiv.finrank_eq, finrank_prod, finrank_prod, add_assoc]

end Langlands.RealReductive.ParabolicPair
