import Mathlib.RingTheory.Artinian.Module
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Projection
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Descent of one generator for a finite module -/

noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open Submodule

variable {R : Type*} [Ring R] {M : Type} [AddCommGroup M] [Module R M] [Finite M]
local instance finiteHom (S : Type) [AddCommGroup S] [Module R S] [Finite S] :
    Finite (M →ₗ[R] S) := Finite.of_injective (fun f => (f : M → S)) DFunLike.coe_injective


private theorem semisimple_generator [IsSemisimpleModule R M]
    (bound : ∀ (S : Type) [AddCommGroup S] [Module R S] [Finite S],
      Nat.card (M →ₗ[R] S) ≤ Nat.card S) : ∃ x : M, R ∙ x = ⊤ := by
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian R M) (Set.range fun x : M => R ∙ x)
      (Set.range_nonempty _)
  refine ⟨x, top_unique ?_⟩
  rw [← IsSemisimpleModule.sSup_simples_eq_top R M]
  refine sSup_le fun S (hs : IsSimpleModule R S) => ?_
  have hatom : IsAtom S := isSimpleModule_iff_isAtom.mp hs
  by_contra hn
  obtain ⟨C,hC,hSC⟩ := (hatom.not_le_iff_disjoint.mp hn).symm.exists_isCompl
  let ev : (M →ₗ[R] S) → S := fun f => f x
  have hns : ¬ Function.Surjective ev := by
    intro hev
    have hinj := (hev.bijective_of_nat_card_le (bound S)).1
    have heq : S.projectionOnto C hSC.symm = 0 := hinj
      ((S.projectionOnto_apply_eq_zero_iff hSC.symm).mpr (hC (mem_span_singleton_self x)))
    have := IsSimpleModule.nontrivial R S
    obtain ⟨y,hy⟩ := exists_ne (0 : S)
    exact hy ((S.projectionOnto_apply_left hSC.symm y).symm.trans (by rw [heq]; rfl))
  obtain ⟨y,hy⟩ := not_forall.mp hns
  have hle : S ≤ R ∙ (x - (y : M)) := by
    by_contra h
    obtain ⟨D,hD,hSD⟩ := (hatom.not_le_iff_disjoint.mp h).symm.exists_isCompl
    have he := (S.projectionOnto_apply_eq_zero_iff hSD.symm).mpr
      (hD (mem_span_singleton_self (x - (y : M))))
    rw [map_sub, S.projectionOnto_apply_left, sub_eq_zero] at he
    exact hy ⟨_,he⟩
  have hxy : R ∙ x ≤ R ∙ (x - (y : M)) := by
    apply (span_singleton_le_iff_mem _ _).mpr
    simpa using add_mem (mem_span_singleton_self (R := R) (x - (y : M))) (hle y.prop)
  exact hx _ (Set.mem_range_self (x - (y : M))) (lt_of_le_not_ge hxy (fun h => hn (hle.trans h)))

private theorem generator_of_bound
    (bound : ∀ (S : Type) [AddCommGroup S] [Module R S] [Finite S],
      Nat.card (M →ₗ[R] S) ≤ Nat.card S) : ∃ x : M, R ∙ x = ⊤ := by
  let N := Module.jacobson R M
  let : Finite (M ⧸ N) := Finite.of_surjective _ N.mkQ_surjective
  let : IsArtinian R (M ⧸ N) := isArtinian_of_finite
  let : IsSemisimpleModule R (M ⧸ N) := (IsArtinian.isSemisimpleModule_iff_jacobson R _).mpr
    (Module.jacobson_quotient_jacobson R M)
  have hb (S : Type) [AddCommGroup S] [Module R S] [Finite S] :
      Nat.card ((M ⧸ N) →ₗ[R] S) ≤ Nat.card S := by
    apply le_trans _ (bound S)
    apply Nat.card_le_card_of_injective (fun f => f.comp N.mkQ)
    intro f g h
    apply LinearMap.ext
    intro z
    obtain ⟨a,rfl⟩ := N.mkQ_surjective z
    exact DFunLike.congr_fun h a
  obtain ⟨z,hz⟩ := semisimple_generator hb
  obtain ⟨x,rfl⟩ := N.mkQ_surjective z
  refine ⟨x, ?_⟩
  by_contra hn
  obtain ⟨P,hP,hx⟩ := (eq_top_or_exists_le_coatom _).resolve_left hn
  have hNP : N ≤ P := sInf_le (Set.mem_ofPred.mpr hP)
  have htop : ⊤ ≤ P.map N.mkQ := by
    rw [← hz, span_singleton_le_iff_mem]
    exact ⟨x,hx (mem_span_singleton_self _),rfl⟩
  exact hP.1 (top_unique fun y _ => by
    obtain ⟨a,ha,he⟩ := htop (show N.mkQ y ∈ ⊤ from mem_top)
    have h : y - a ∈ LinearMap.ker N.mkQ := by rw [LinearMap.mem_ker, map_sub, he, sub_self]
    rw [ker_mkQ] at h
    simpa using P.add_mem (hNP h) ha)

variable {I : Type} [Fintype I] [Nonempty I]

/-- If a positive finite power of a finite module has at most one generator per
copy, the module itself has a generator. -/
theorem exists_finiteGenerator (a : I → I → M)
    (ha : ∀ x : I → M, ∃ r : I → R, ∀ j, ∑ i, r i • a i j = x j) :
    ∃ x : M, R ∙ x = ⊤ := by
  classical
  apply generator_of_bound
  intro S _ _ _
  let ev : (I → (M →ₗ[R] S)) → I → S := fun f i => ∑ j, f j (a i j)
  have he (f : I → (M →ₗ[R] S)) (x : I → M) (r : I → R)
      (hr : ∀ j, ∑ i, r i • a i j = x j) : ∑ j, f j (x j) = ∑ i, r i • ev f i := by
    simp only [← hr, map_sum, map_smul, ev, Finset.smul_sum]
    rw [Finset.sum_comm]
  have hi : Function.Injective ev := by
    intro f g h
    funext j
    ext x
    obtain ⟨r,hr⟩ := ha (Pi.single j x)
    have heq := (he f _ r hr).trans ((congrArg (fun u : I → S => ∑ i, r i • u i) h).trans
      (he g _ r hr).symm)
    simpa [Pi.single_apply, apply_ite] using heq
  have h := Nat.card_le_card_of_injective ev hi
  rw [Nat.card_fun, Nat.card_fun] at h
  exact le_of_pow_le_pow_left₀ (Nat.card_pos.ne') (by simp) h

/-- Choose a generator by descent from generators of a finite power. -/
def finiteGenerator (a : I → I → M)
    (ha : ∀ x : I → M, ∃ r : I → R, ∀ j, ∑ i, r i • a i j = x j) :
    {x : M // ∀ y : M, ∃ r : R, r • x = y} := by
  let x := (exists_finiteGenerator a ha).choose
  have hx : R ∙ x = ⊤ := (exists_finiteGenerator a ha).choose_spec
  exact ⟨x, fun y => mem_span_singleton.mp (show y ∈ R ∙ x by rw [hx]; exact mem_top)⟩

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
