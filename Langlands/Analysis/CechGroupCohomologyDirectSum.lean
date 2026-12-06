import Langlands.Analysis.CechGroupCohomologyNaturality

/-! # Group cohomology and direct sums for a finite-orbit Čech cover -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analysis

open CategoryTheory groupCohomology
open scoped BigOperators

variable {k G : Type} [Field k] [Group G] {I : Type} (A : Rep k G)

local notation "B" => Rep.of (A.ρ.finsupp I)

/-- Inclusion of a summand of the pointwise direct sum of a representation. -/
def finsuppRepSingle (i : I) : A ⟶ B :=
  Rep.ofHom ((Finsupp.lsingle i).intertwiningMap_of_isIntertwiningMap _ _
    fun g a => (A.ρ.finsupp_single g i a).symm)

/-- Projection to a summand of the pointwise direct sum of a representation. -/
def finsuppRepEval (i : I) : B ⟶ A := by
  refine Rep.ofHom ⟨Finsupp.lapply i, fun g => ?_⟩
  classical
  apply Finsupp.lhom_ext
  intro j a
  change (A.ρ.finsupp I g (Finsupp.single j a)) i = A.ρ g (Finsupp.single j a i)
  rw [A.ρ.finsupp_single]
  by_cases h : j = i <;> simp [h]

/-- The group cohomology map induced by the direct sum of the coefficient inclusions. -/
def finsuppGroupCohomologyComparison (q : ℕ) :
    (I →₀ groupCohomology A q) →ₗ[k] groupCohomology B q :=
  Finsupp.lsum ℕ fun i => ((groupCohomology.functor k G q).map (finsuppRepSingle A i)).hom

theorem finsuppGroupCohomologyComparison_single (q : ℕ) (i : I) (x : groupCohomology A q) :
    finsuppGroupCohomologyComparison A q (Finsupp.single i x) =
      (groupCohomology.functor k G q).map (finsuppRepSingle A i) x :=
  Finsupp.lsum_single _ _ _ _

private theorem finsuppRepSingle_comp_eval (i j : I) [DecidableEq I] :
    finsuppRepSingle A i ≫ finsuppRepEval A j = if i = j then 𝟙 A else 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro a
  change Finsupp.single i a j = (if i = j then 𝟙 A else 0).hom a
  by_cases h : i = j <;> simp [h]

private theorem finsuppGroupCohomologyComparison_injective (q : ℕ) :
    Function.Injective (finsuppGroupCohomologyComparison (I := I) A q) := by
  classical
  let H := groupCohomology.functor k G q
  have hproj (j : I) :
      (H.map (finsuppRepEval A j)).hom ∘ₗ finsuppGroupCohomologyComparison A q =
        Finsupp.lapply j := by
    apply Finsupp.lhom_ext
    intro i x
    calc
      _ = (H.map (finsuppRepSingle A i) ≫ H.map (finsuppRepEval A j)) x :=
        congrArg (H.map (finsuppRepEval A j)).hom
          (finsuppGroupCohomologyComparison_single A q i x)
      _ = (Finsupp.single i x) j := by
        rw [← H.map_comp, finsuppRepSingle_comp_eval]
        by_cases h : i = j <;> simp [h]
  intro x y heq
  ext i
  exact (LinearMap.congr_fun (hproj i) x).symm.trans
    ((congrArg (H.map (finsuppRepEval A i)).hom heq).trans (LinearMap.congr_fun (hproj i) y))

variable {X : Type*} {U : G → Set X} (hU : IsCechTranslationInvariant U)

private theorem finite_normalizedCechSimplex
    (hfin : {g : G | (U 1 ∩ U g).Nonempty}.Finite) (q : ℕ) :
    Finite {σ : CechSimplex U q // σ.val 0 = 1} := by
  let T := {g : G | (U 1 ∩ U g).Nonempty}
  have : Finite T := hfin.to_subtype
  refine Finite.of_injective (fun σ i => (⟨σ.val.val i, ?_⟩ : T)) ?_
  · obtain ⟨x, hx⟩ := σ.val.property
    have hx₀ := Set.mem_iInter.mp hx 0
    rw [σ.property] at hx₀
    exact ⟨x, hx₀, Set.mem_iInter.mp hx i⟩
  · intro σ τ h
    exact Subtype.ext (Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i)))

include hU in
/-- If the augmented Čech complex is exact for a representation and its direct sum,
and only finitely many translates meet `U 1`, the direct sum comparison is bijective. -/
theorem finsuppGroupCohomologyComparison_bijective (hne : (U 1).Nonempty)
    (hfin : {g : G | (U 1 ∩ U g).Nonempty}.Finite) (hA : CechCoefficientsExact U A)
    (hB : CechCoefficientsExact U B) (q : ℕ) :
    Function.Bijective (finsuppGroupCohomologyComparison (I := I) A q) := by
  classical
  refine ⟨finsuppGroupCohomologyComparison_injective A q, ?_⟩
  intro x
  let H := groupCohomology.functor k G q
  let F := Rep.invariantsFunctor k G
  let C := (cechCocycleRep hU k (Rep.of (A.ρ.finsupp I)).ρ q).invariants
  let πA := cechCohomologyComparison hU hne A hA q
  let πB := cechCohomologyComparison hU hne B hB q
  obtain ⟨z', hz⟩ := (ModuleCat.epi_iff_surjective πB).mp
    (epi_cechCohomologyComparison hU hne B hB q) x
  let z : C := z'
  let N := {σ : CechSimplex U q // σ.val 0 = 1}
  let : Fintype N := @Fintype.ofFinite N (finite_normalizedCechSimplex hfin q)
  let s : Finset I := Finset.univ.biUnion (fun σ : N => (z.val.val σ.val).support)
  let zi (i : I) := F.map (cechCocycleMap hU (finsuppRepEval A i) q) z
  let zj (i : I) : C := F.map (cechCocycleMap hU (finsuppRepSingle A i) q) (zi i)
  have heval (i : I) (σ : CechSimplex U q) :
      (zj i).val.val σ = Finsupp.single i ((z.val.val σ) i) := rfl
  have hsum : ∑ i ∈ s, zj i = z := by
    let d := F.map (cechCocycleInclusion hU k (Rep.of (A.ρ.finsupp I)).ρ q)
      ((∑ i ∈ s, zj i) - z)
    have hd := eq_zero_of_mem_invariants hU k _ d.property fun σ hσ => by
      let e : C →ₗ[k] (I →₀ A) := LinearMap.proj σ ∘ₗ
        (cechCocycles U k (I →₀ A) q).subtype ∘ₗ C.subtype
      change e ((∑ i ∈ s, zj i) - z) = 0
      refine (map_sub e _ _).trans (sub_eq_zero.mpr ((map_sum e _ _).trans ?_))
      change (∑ i ∈ s, (zj i).val.val σ) = z.val.val σ
      simp_rw [heval]
      have hs : (z.val.val σ).support ⊆ s := fun i hi =>
        Finset.mem_biUnion.mpr ⟨⟨σ, hσ⟩, Finset.mem_univ _, hi⟩
      rw [← Finsupp.sum_of_support_subset _ hs _ (fun i _ => Finsupp.single_zero i),
        Finsupp.sum_single]
    apply sub_eq_zero.mp
    exact Subtype.ext (Subtype.ext hd)
  refine ⟨∑ i ∈ s, Finsupp.single i (πA (zi i)), ?_⟩
  have hn (i : I) : H.map (finsuppRepSingle A i) (πA (zi i)) = πB (zj i) :=
    congrArg (fun f => f (zi i))
      (cechCohomologyComparison_natural hU hne hA hB (finsuppRepSingle A i) q)
  calc
    _ = ∑ i ∈ s, finsuppGroupCohomologyComparison A q (Finsupp.single i (πA (zi i))) :=
      map_sum (finsuppGroupCohomologyComparison A q) _ _
    _ = ∑ i ∈ s, πB (zj i) := Finset.sum_congr rfl fun i _ =>
      (finsuppGroupCohomologyComparison_single A q i (πA (zi i))).trans (hn i)
    _ = πB (∑ i ∈ s, zj i) := (map_sum πB.hom _ _).symm
    _ = x := (congrArg (fun w : C => πB w) hsum).trans hz

end Langlands.Analysis
