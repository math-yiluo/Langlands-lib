import Langlands.BushnellKutzko.CoinductionAtFiniteIndex
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Clifford.Coinduction
import Langlands.Representation.Induction.CompactQuotientProof
import Langlands.Representation.Unitary.AdmissibleSemisimplicityProof
import Langlands.Weil.Representation.UnitaryInduction

/-! # Unitary occurrence through an open normal subgroup of finite index -/

noncomputable section

namespace Langlands

open Representation
open FiniteRepresentation.Induction (Cosets coset factor factor_mul_out coset_out_mul_bijective)

universe uG uV uW

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

section Coinduction

variable {G : Type uG} [Group G] (H : Subgroup G) [H.FiniteIndex]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ H V}

omit [H.FiniteIndex] in
private theorem coindV_apply_factor (f : coindV H.subtype ρ) (x : G) :
    f.val x = ρ (factor H x) (f.val (coset H x).out) := by
  conv_lhs => rw [← factor_mul_out H x]
  exact f.property (factor H x) (coset H x).out

/-- The sum of the inducing form on coset representatives gives an invariant positive form
on algebraic finite-index coinduction. -/
def finiteIndexCoinductionPositiveForm (b : InvariantPositiveForm ρ) :
    InvariantPositiveForm (ρ.coind H.subtype) where
  inner f h := ∑ q : Cosets H, b.inner (f.val q.out) (h.val q.out)
  conj_inner_symm f h := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => b.conj_inner_symm _ _
  re_inner_nonneg f := by
    rw [map_sum]
    exact Finset.sum_nonneg fun _ _ => b.re_inner_nonneg _
  add_left f h k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => b.add_left _ _ _
  smul_left f h c := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => b.smul_left _ _ _
  definite f hf := by
    have hs : ∑ q : Cosets H, RCLike.re (b.inner (f.val q.out) (f.val q.out)) = 0 := by
      rw [← map_sum]
      change RCLike.re (∑ q : Cosets H, b.inner (f.val q.out) (f.val q.out)) = 0
      rw [hf, map_zero]
    have hq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => b.re_inner_nonneg _).mp hs
    have hz (q : Cosets H) : f.val q.out = 0 := b.definite _ (by
      apply Complex.ext
      · simpa using hq q (Finset.mem_univ q)
      · exact Complex.conj_eq_iff_im.mp (b.conj_inner_symm _ _))
    apply Subtype.ext
    funext x
    rw [coindV_apply_factor H f x, hz, map_zero]
    rfl
  invariant g f h := by
    change ∑ q : Cosets H, b.inner (f.val (q.out * g)) (h.val (q.out * g)) =
      ∑ q : Cosets H, b.inner (f.val q.out) (h.val q.out)
    calc
      _ = ∑ q : Cosets H, b.inner (f.val (coset H (q.out * g)).out)
          (h.val (coset H (q.out * g)).out) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [coindV_apply_factor H f (q.out * g), coindV_apply_factor H h (q.out * g), b.invariant]
      _ = _ := (coset_out_mul_bijective H g).sum_comp fun q => b.inner (f.val q.out) (h.val q.out)

end Coinduction

section SmoothCoinduction

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : OpenSubgroup G) [H.toSubgroup.FiniteIndex]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H.toSubgroup V)

/-- Coinduction through an open subgroup of finite index preserves admissibility. -/
theorem isAdmissible_coind_of_finiteIndex (hρ : IsAdmissible ρ) :
    IsAdmissible (ρ.coind H.toSubgroup.subtype) := by
  let N := H.toSubgroup
  let : Finite (Induction.LeftQuotient N) := Finite.of_fintype (Cosets N)
  let : CompactSpace (Induction.LeftQuotient N) := Finite.compactSpace
  let e : (Induction.smoothInduced N ρ).Equiv (ρ.coind N.subtype) :=
    smoothEquiv (BushnellKutzko.isSmooth_coind_of_finiteIndex ρ H.isOpen hρ.1)
  exact isAdmissible_of_injective e.symm.toIntertwiningMap e.symm.toLinearEquiv.injective
    (Induction.smoothInduced_isAdmissible_of_compactSpace N ρ hρ)

end SmoothCoinduction

section Occurrence

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : OpenSubgroup G) [H.toSubgroup.Normal] [H.toSubgroup.FiniteIndex]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ H.toSubgroup V) (τ : Representation ℂ G W)

/-- Let `H` be an open normal subgroup of finite index whose compact open subgroups
are cofinal among its open subgroups. If an admissible unitarizable representation
of `H` maps nontrivially to the restriction of an irreducible representation of the
ambient group, the irreducible representation is admissible and unitarizable. -/
theorem admissible_and_isUnitarizable_of_finiteIndex_occurrence
    (hcofinal : ∀ K : OpenSubgroup H.toSubgroup, ∃ L : OpenSubgroup H.toSubgroup,
      IsCompact (L : Set H.toSubgroup) ∧ L ≤ K)
    (hρ : IsAdmissible ρ) (hu : IsUnitarizable ρ) (hi : τ.IsIrreducible)
    (f : ρ.IntertwiningMap (τ.comp H.toSubgroup.subtype)) (x : V) (hx : f x ≠ 0) :
    IsAdmissible τ ∧ IsUnitarizable τ := by
  let N := H.toSubgroup
  let τ₀ : Representation ℂ N W := τ.comp N.subtype
  let Y := f.range
  let i : Y.toRepresentation.IntertwiningMap τ₀ :=
    { toLinearMap := Y.toSubmodule.subtype
      isIntertwining' := fun _ => rfl }
  let q : ρ.IntertwiningMap Y.toRepresentation :=
    { toLinearMap := f.toLinearMap.codRestrict _ (fun v => ⟨v, rfl⟩)
      isIntertwining' := fun g => LinearMap.ext fun v =>
        Subtype.ext (f.isIntertwining _ _ g v) }
  have hq : Function.Surjective q := by
    rintro ⟨y, v, rfl⟩
    exact ⟨v, rfl⟩
  let : IsSemisimpleModule (MonoidAlgebra ℂ N) ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp
      (admissibleUnitarySemisimplicity N hcofinal V ρ hρ hu)
  let : IsSemisimpleModule (MonoidAlgebra ℂ N) τ₀.asModule :=
    FiniteIndexRestriction.isSemisimpleModule_asModule τ N hi
  let j := IntertwiningMap.equivLinearMapAsModule _ _ i
  let q₀ := IntertwiningMap.equivLinearMapAsModule _ _ q
  obtain ⟨p, hp⟩ := IsSemisimpleModule.extension_property j
    (show Function.Injective j from Subtype.val_injective)
    (LinearMap.id : Y.toRepresentation.asModule →ₗ[MonoidAlgebra ℂ N] _)
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property q₀ hq
    (LinearMap.id : Y.toRepresentation.asModule →ₗ[MonoidAlgebra ℂ N] _)
  let p' : τ₀.IntertwiningMap Y.toRepresentation := (IntertwiningMap.equivLinearMapAsModule _ _).symm p
  let s' : Y.toRepresentation.IntertwiningMap ρ := (IntertwiningMap.equivLinearMapAsModule _ _).symm s
  let P := s'.comp p'
  let y : Y.toSubmodule := q x
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  have hPy : q (P (i y)) = y := by
    have hpy := LinearMap.congr_fun hp y
    have hsy := LinearMap.congr_fun hs y
    change p' (i y) = y at hpy
    change q (s' y) = y at hsy
    change q (s' (p' (i y))) = y
    rw [hpy, hsy]
  have hP : P ≠ 0 := by
    intro h
    apply hy
    have hzero : P (i y) = 0 := by rw [h]; rfl
    rw [hzero, map_zero] at hPy
    exact hPy.symm
  let F := Clifford.coindLift N τ P
  have hF : F ≠ 0 := Clifford.coindLift_ne_zero N hP
  let : τ.IsIrreducible := hi
  have hinj : Function.Injective F := (IsIrreducible.injective_or_eq_zero F).resolve_right hF
  refine ⟨isAdmissible_of_injective F hinj (isAdmissible_coind_of_finiteIndex H ρ hρ), ?_⟩
  obtain ⟨b⟩ := hu
  exact ⟨(finiteIndexCoinductionPositiveForm N b).comap F hinj⟩

end Occurrence

end Langlands
