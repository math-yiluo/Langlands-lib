import Langlands.Algebra.NumberFieldBrauerTwoTorsion
import Langlands.Global.Arithmetic.CubicCompletionNonsquares

/-! # Quadratic splitting of Brauer two-torsion over a cubic extension -/

noncomputable section

universe u

open Polynomial NumberField IsDedekindDomain IntermediateField
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Brauer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Langlands.BrauerComparison Langlands.CentralSimple Langlands.ReducedNorm
open Langlands.ClassFieldTheory.Global Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic

private theorem isSplit_baseChange_of_even_completion {B : Type u} [Field B] [NumberField B]
    (v : Global.FinitePlace B) (L : Type u) [Field L] [Algebra (v.adicCompletion B) L]
    [FiniteDimensional (v.adicCompletion B) L] (A : CSA.{u, u} (v.adicCompletion B))
    (hA : 2 • classOf A = 0) (hL : 2 ∣ Module.finrank (v.adicCompletion B) L) :
    IsSplit (baseChange L A) := by
  let K := v.adicCompletion B
  let D := baseChange L A
  let T := finiteGaloisSplittingField L D
  let : Algebra K T := Algebra.compHom T (algebraMap K L)
  let : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional K T := Module.Finite.trans L T
  let : CharZero K := Algebra.charZero_of_charZero B K
  obtain ⟨M, hfin, hgal, ⟨j⟩⟩ := Langlands.GroupScheme.exists_finite_galois_algHom K T
  let : Algebra T M := j.toRingHom.toAlgebra
  let : IsScalarTower K T M := IsScalarTower.of_algHom j
  let i : L →ₐ[K] M := j.comp (IsScalarTower.toAlgHom K L T)
  let : Algebra L M := i.toRingHom.toAlgebra
  let : IsScalarTower K L M := IsScalarTower.of_algHom i
  let : IsScalarTower L T M := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional L M := FiniteDimensional.right K L M
  let : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  let e := (baseChangeTowerEquiv L M A).symm.trans
    (extendSplittingChart (finiteGaloisSplittingChart L D) M)
  have hd : reducedDegree L D = reducedDegree K A := reducedDegree_baseChange K A L
  let f := e.trans (Matrix.reindexAlgEquiv M M (finCongr hd))
  exact isSplit_baseChange_of_even_local_degree (padicField v) L M A f hA hL

private theorem two_dvd_finrank_of_nonsquare_root {K M : Type u} [Field K] [Field M] [Algebra K M]
    (a : K) (ha : ∀ x : K, x ^ 2 ≠ a) (b : M) (hb : b ^ 2 = algebraMap K M a) :
    2 ∣ Module.finrank K M := by
  let p : K[X] := X ^ 2 - C a
  have hp : Irreducible p := X_pow_sub_C_irreducible_of_prime Nat.prime_two ha
  have hm : p.Monic := monic_X_pow_sub_C a two_ne_zero
  have hb0 : aeval b p = 0 := by simp [p, hb]
  have he := minpoly.eq_of_irreducible_of_monic hp hb0 hm
  let N := K⟮b⟯
  have hd : Module.finrank K N = 2 := by
    rw [IntermediateField.adjoin.finrank (show IsIntegral K b from ⟨p, hm, hb0⟩),
      ← he, natDegree_X_pow_sub_C]
  exact hd ▸ Module.finrank_dvd_finrank_right K N M

/-- A two-torsion Brauer class over a cubic field splits over its compositum
with a totally imaginary quadratic extension of the ground field. The quadratic
field can be chosen disjoint from any specified finite subextension. -/
theorem exists_totallyComplex_quadratic_disjoint_splitting_cubic
    (F : Type u) [Field F] [NumberField F]
    (B D : IntermediateField F (SeparableClosure F)) [FiniteDimensional F B] [FiniteDimensional F D]
    (hB : Module.finrank F B = 3) (A : CSA.{u, u} B) (hA : 2 • classOf A = 0) :
    ∃ Q : IntermediateField F (SeparableClosure F), FiniteDimensional F Q ∧ IsGalois F Q ∧
      Module.finrank F Q = 2 ∧ IsTotallyComplex Q ∧ Q.LinearDisjoint D ∧
      letI := (IntermediateField.inclusion (le_sup_left : B ≤ B ⊔ Q)).toRingHom.toAlgebra
      IsSplit (baseChange (B ⊔ Q : IntermediateField F (SeparableClosure F)) A) := by
  classical
  let : NumberField B := NumberField.of_module_finite F B
  let S := ((finite_nonsplitFinitePlaces A).image (placeBelow F)).toFinset
  choose U hU hUne hnsq using fun v => exists_cubicCompletion_nonsquare_open (B := B) v hB
  obtain ⟨a, ha, Q, r, hfin, hQ, hdegree, htc, hdisj, hr⟩ :=
    exists_totallyComplex_quadratic_disjoint_with_root D S U (fun v _ => hU v) (fun v _ => hUne v)
  refine ⟨Q, hfin, hQ, hdegree, htc, hdisj, ?_⟩
  let C := B ⊔ Q
  let iB : B →ₐ[F] C := IntermediateField.inclusion le_sup_left
  let iQ : Q →ₐ[F] C := IntermediateField.inclusion le_sup_right
  let : Algebra B C := iB.toRingHom.toAlgebra
  let : IsScalarTower F B C := IsScalarTower.of_algHom iB
  let : Algebra Q C := iQ.toRingHom.toAlgebra
  let : FiniteDimensional F Q := hfin
  let : NumberField Q := NumberField.of_module_finite F Q
  let : NumberField C := NumberField.of_module_finite F C
  let : IsTotallyComplex Q := htc
  let : IsTotallyComplex C := isTotallyComplex_of_algebra Q C
  let y : C := iQ r
  have hy : y ^ 2 = algebraMap F C a := by rw [show y = iQ r from rfl, ← map_pow, hr, iQ.commutes]
  change IsSplit (baseChange C A)
  apply numberFieldBrauerSplitting C (baseChange C A)
  · intro w
    let q := placeBelow B w
    let : w.asIdeal.LiesOver q.asIdeal := liesOver_placeBelow B w
    let v := placeBelow F q
    let : q.asIdeal.LiesOver v.asIdeal := liesOver_placeBelow F q
    let K := FiniteCompletion B q
    let M := FiniteCompletion C w
    let : FiniteDimensional K M := FiniteExtension.local_finite q w
    have hK : 2 • classOf (baseChange K A) = 0 := by
      rw [← scalarExtension_classOf, ← map_nsmul, hA, map_zero]
    have hM : IsSplit (baseChange M (baseChange K A)) := by
      by_cases hq : q ∈ nonsplitFinitePlaces A
      · have hv : v ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨q, hq, rfl⟩
        let q₀ : FinitePlacesAbove B v := ⟨q, ‹q.asIdeal.LiesOver v.asIdeal›⟩
        let b : K := FiniteExtension.completionMap v q (algebraMap F (FiniteCompletion F v) a)
        have hb : ∀ x : K, x ^ 2 ≠ b := hnsq v _ (ha v hv) q₀
        let z := algebraMap C M y
        have hz : z ^ 2 = algebraMap K M b := by
          change (algebraMap C M y) ^ 2 = algebraMap K M (FiniteExtension.completionMap v q
            (algebraMap F (FiniteCompletion F v) a))
          rw [← map_pow, hy, FiniteExtension.completionMap_coe,
            ← IsScalarTower.algebraMap_apply B K M, ← IsScalarTower.algebraMap_apply F C M,
            IsScalarTower.algebraMap_apply F B M]
        exact isSplit_baseChange_of_even_completion q M (baseChange K A) hK
          (two_dvd_finrank_of_nonsquare_root b hb z hz)
      · exact (Classical.not_not.mp hq).baseChange M
    obtain ⟨n, hn, ⟨e⟩⟩ := hM
    exact ⟨n, hn, ⟨(baseChangeTowerEquiv C M A).trans
      ((baseChangeTowerEquiv K M A).symm.trans e)⟩⟩
  · intro w
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
    let : IsAlgClosed w.Completion := ⟨fun f => Polynomial.Splits.of_splits_map
      e.toRingHom (IsAlgClosed.splits _) (fun x _ => e.surjective x)⟩
    exact isSplit_of_isAlgClosed (baseChange w.Completion (baseChange C A))

end Langlands.Brauer
