import Langlands.ClassFieldTheory.Global.Artin.ClassField
import Langlands.ClassFieldTheory.Global.Artin.IdeleNormComparison
import Langlands.Global.AdelicFunctoriality.IdeleClassNormTowerProof
import Langlands.Global.Arithmetic.IdeleClassPowerQuotientProfiniteProof

/-! # Small norms of idèle classes modulo powers -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.GeometricAdeles

open Langlands.ClassFieldTheory.Global.Artin Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped Topology

universe u

private theorem small_subgroup {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (n : ℕ) (P : Subgroup G) (hp : P = (powMonoidHom (α := G) n).range)
    [T2Space (G ⧸ P)] [CompactSpace (G ⧸ P)] [TotallyDisconnectedSpace (G ⧸ P)]
    {U : Set G} (hu : U ∈ 𝓝 (1 : G)) :
    ∃ H : OpenSubgroup G, ∀ x ∈ H, ∃ a : G, x / a ^ n ∈ U := by
  let q := QuotientGroup.mk' P
  have hq : IsOpenMap q := QuotientGroup.isOpenMap_coe
  have hv : q '' U ∈ 𝓝 (1 : G ⧸ P) := by
    rw [← map_one q]
    exact hq.image_mem_nhds hu
  obtain ⟨V, hV, h1, hVU⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp hv
  obtain ⟨W, hW⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hV h1
  let H : OpenSubgroup G := ⟨W.toSubgroup.comap q, W.isOpen.preimage QuotientGroup.continuous_mk⟩
  refine ⟨H, fun x hx => ?_⟩
  obtain ⟨y, hy, he⟩ := hVU (hW (show q x ∈ W from hx))
  have hd : x / y ∈ P := (QuotientGroup.eq_one_iff _).mp (show q (x / y) = 1 by
    rw [map_div, he, div_self'])
  rw [hp] at hd
  obtain ⟨a, ha⟩ := hd
  change a ^ n = x / y at ha
  exact ⟨a, by rw [ha, div_div_cancel]; exact hy⟩

variable {F : Type u} [Field F] [NumberField F]
  (E : IntermediateField F (AlgebraicClosure F)) [NumberField E]

private theorem norm_subgroup_aux (H : OpenSubgroup (IdeleClasses E))
    (K : Type u) [Field K] [NumberField K] [Algebra E K] [FiniteDimensional E K]
    (hr : (AdelicFunctoriality.ideleClassNorm (K := E) (L := K)).toMonoidHom.range = H.toSubgroup) :
    ∃ (L : IntermediateField F (AlgebraicClosure F)) (_ : NumberField L) (_ : IsGalois F L)
      (_ : Algebra E L), IsScalarTower F E L ∧ IsScalarTower E L (AlgebraicClosure F) ∧
        ∀ x : IdeleClasses L, AdelicFunctoriality.ideleClassNorm (K := E) x ∈ H := by
  let : Algebra F K := ((algebraMap E K).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e : K →ₐ[E] AlgebraicClosure F := IsAlgClosed.lift
  let : Algebra K (AlgebraicClosure F) := e.toAlgebra
  have : IsScalarTower E K (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq fun x =>
    (e.commutes x).symm
  have : IsScalarTower F K (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply F E K, ← IsScalarTower.algebraMap_apply E K,
      ← IsScalarTower.algebraMap_apply F E]
  have : FiniteDimensional F K := Module.Finite.trans E K
  let L := IntermediateField.normalClosure F K (AlgebraicClosure F)
  let : NumberField L := NumberField.of_module_finite F L
  let : Algebra E L := ((algebraMap K L).comp (algebraMap E K)).toAlgebra
  have : IsScalarTower E K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨L, inferInstance, inferInstance, inferInstance, ?_, ?_, fun x => ?_⟩
  · apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply F K L, IsScalarTower.algebraMap_apply F E K,
      ← IsScalarTower.algebraMap_apply E K]
  · apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply E K L, ← IsScalarTower.algebraMap_apply K L,
      ← IsScalarTower.algebraMap_apply E K]
  · change AdelicFunctoriality.ideleClassNorm (K := E) x ∈ H.toSubgroup
    rw [← hr]
    exact ⟨_, (ideleClassNormTower E K L x).symm⟩

/-- A finite Galois overfield can force all relative norms to be small modulo powers. -/
def SmallClassNormStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (E : IntermediateField F (AlgebraicClosure F)) [NumberField E]
    (n : ℕ), 0 < n → ∀ U ∈ 𝓝 (1 : IdeleClasses E),
    ∃ (L : IntermediateField F (AlgebraicClosure F)) (_ : NumberField L) (_ : IsGalois F L)
      (_ : Algebra E L), IsScalarTower F E L ∧ IsScalarTower E L (AlgebraicClosure F) ∧
        ∀ x : IdeleClasses L, ∃ a : IdeleClasses E,
          AdelicFunctoriality.ideleClassNorm (K := E) x / a ^ n ∈ U

theorem smallClassNorm : SmallClassNormStatement.{u} := by
  intro F _ _ E _ n hn U hu
  obtain ⟨ht, hc, hd⟩ := ideleClassPowerQuotientProfinite_proof E n hn
  obtain ⟨H, hH⟩ := small_subgroup n _ rfl hu
  have : H.toSubgroup.FiniteIndex := openSubgroup_finiteIndex E H
  let : NumberField (classField E H) := NumberField.of_module_finite E (classField E H)
  obtain ⟨L, hL, hg, ha, h₁, h₂, h⟩ := norm_subgroup_aux E H (classField E H)
    (arithmeticFiniteArtin_ker_ideleClassNorm.symm.trans (arithmeticFiniteArtin_classField_ker E H))
  exact ⟨L, hL, hg, ha, h₁, h₂, fun x => hH _ (h x)⟩

end Langlands.Endoscopy.Rigid.Global.GeometricAdeles
