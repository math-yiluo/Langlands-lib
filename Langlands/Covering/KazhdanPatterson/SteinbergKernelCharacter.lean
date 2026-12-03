import Langlands.Covering.BrylinskiDeligne.TypeARankOneSteinbergPresentationProof
import Langlands.Covering.KazhdanPatterson.SplitBruhatRankOne
import Langlands.Covering.KazhdanPatterson.SteinbergDefectTransport

/-! # Finite-exponent Steinberg kernel characters are determined by coroot defects -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open NormalizedTwoCocycle.Extension (inl inl_injective projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] {A : Type u} [CommGroup A] {r : ℕ}

private theorem typeATorusQuotientProjection_injective_of_lt_two (hr : r < 2) :
    Function.Injective (typeATorusQuotientProjection r F) := by
  have h : r = 0 ∨ r = 1 := by omega
  rcases h with rfl | rfl
  · intro x y _
    have hx (z : TorusDefectQuotient F (typeASteinbergData 0)) : z = 1 := by
      apply Subgroup.mem_bot.mp
      apply PresentedGroup.generated_by
      rintro ⟨α, t⟩
      exact (α.property (Fin.ext (by have hi := α.val.1.isLt; have hj := α.val.2.isLt; omega))).elim
    exact (hx x).trans (hx y).symm
  · exact (typeARankOneSteinbergPresentation F).1

/-- A character of the central type A Steinberg kernel with coefficients of
finite exponent invertible in the field is trivial if it is trivial on all
torus defects. The large-rank case uses the finite central pushout and the
Bruhat covering of its root-generated subgroup. -/
theorem steinbergKernelCharacter_eq_one_of_defects
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (θ : (typeASteinbergProjection r F).ker →* A) (e : ℕ) (he : (e : F) ≠ 0)
    (hA : ∀ a : A, a ^ e = 1)
    (hθ : ∀ α x y, θ (typeASteinbergDefect α x y) = 1)
    (z : (typeASteinbergProjection r F).ker) : θ z = 1 := by
  let C := steinbergPushoutCocycle hc θ
  let φ := steinbergPushoutHom hc θ
  let q := projection C
  have hφ : q.comp φ = typeASteinbergProjection r F := rfl
  have hφdef (α : TypeARoot (r + 1)) (x y : Fˣ) : φ (typeASteinbergDefect α x y).val = 1 := by
    change steinbergPushoutHom hc θ _ = _
    rw [steinbergPushoutHom_kernel, hθ, map_one]
  have hz : φ z.val = 1 := by
    by_cases hr : 2 ≤ r
    · have hq := projection_surjective C
      have hcent := C.ker_projection_le_center
      have hpow := C.ker_projection_pow e hA
      have hdef : HasTrivialCorootDefects e hq he hcent hpow := by
        intro i j hij x y
        let α : TypeARoot (r + 1) := ⟨(i, j), hij⟩
        apply Subtype.ext
        exact (typeASteinberg_map_defect_eq_rootCoroot e hq he hcent hpow φ hφ α x y).symm.trans
          (hφdef α x y)
      apply eq_one_of_mem_rootLiftClosure_of_projects_one e hq he hcent hpow hdef hr
      · let P := Subgroup.closure {a : C.Extension | ∃ (i j : Fin (r + 1)) (hij : i ≠ j) (t : F),
          a = transvectionPowerLift e hq hij t}
        change z.val ∈ P.comap φ
        apply PresentedGroup.generated_by
        rintro ⟨α, t⟩
        let s := φ.comp (typeASteinbergRootHom (F := F) α)
        have hs (a : F) : q (s (Multiplicative.ofAdd a)) = typeARootPoint α a := by
          change (q.comp φ) (SteinbergGroup.rootGenerator (typeASteinbergData r) α a) = _
          rw [hφ, typeASteinbergProjection_rootGenerator]
        exact Subgroup.subset_closure ⟨α.val.1, α.val.2, α.property, t,
          (transvectionPowerLift_eq_of_hom e hq hcent hpow he α.property s hs t).symm⟩
      · exact z.property
    · have hTor := typeATorusQuotientProjection_injective_of_lt_two (F := F) (lt_of_not_ge hr)
      have hker : (typeASteinbergProjection r F).ker ≤ φ.ker := by
        rw [typeASteinbergProjection_eq_comp, MonoidHom.ker_comp_of_injective _ _ hTor,
          SteinbergGroup.ker_toTorusDefectQuotient]
        apply Subgroup.normalClosure_le_normal
        intro t ht
        simp only [Set.mem_iUnion, Set.mem_singleton_iff] at ht
        obtain ⟨α, x, y, rfl⟩ := ht
        exact hφdef α x y
      exact hker z.property
  apply inl_injective C
  have hz' := steinbergPushoutHom_kernel hc θ z
  change φ z.val = inl C (θ z) at hz'
  exact hz'.symm.trans (hz.trans (map_one _).symm)

end Langlands.KazhdanPatterson
