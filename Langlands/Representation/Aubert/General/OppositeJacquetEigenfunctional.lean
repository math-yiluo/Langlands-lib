import Langlands.Representation.Aubert.General.UnitaryOppositeJacquet
import Langlands.Representation.Filtration.CentralEigenspaceSplitting

/-! # Opposite Jacquet reflection at a scalar operator -/

noncomputable section

namespace Langlands.ObjectRepFiltration

universe uG uV

variable {H : Type uG} [Monoid H] {X : Rep.{uV} ℂ H} {n : ℕ}

/-- On a nonzero object with a finite scalar-action filtration, the tested operator
has an eigenvector at one of the graded scalars. -/
theorem exists_eigenvector_of_graded_scalars (s : ObjectRepFiltration X n)
    (z : H) (c : Fin n → ℂ) (hgrade : ∀ i w, (s.gradedRepresentation i).ρ z w = c i • w)
    [Nontrivial X] :
    ∃ (i : Fin n) (x : X), x ≠ 0 ∧ X.ρ z x = c i • x := by
  have hex (j : Fin (n + 1)) : ∀ w ∈ s.subrepresentation j, w ≠ (0 : X) →
      ∃ (i : Fin n) (x : X), x ≠ 0 ∧ X.ρ z x = c i • x := by
    induction j using Fin.induction with
    | zero =>
      intro w hw hne
      rw [s.subrepresentation_zero] at hw
      exact (hne (CentralEigenspaceSplitting.mem_bot_iff.mp hw)).elim
    | succ i ih =>
      intro w hw hne
      by_cases h : X.ρ z w = c i • w
      · exact ⟨i, w, hne, h⟩
      · exact ih _ (CentralEigenspaceSplitting.sub_smul_mem_of_graded s z c hgrade i hw)
          (sub_ne_zero.mpr h)
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact hex (Fin.last n) x (by rw [s.subrepresentation_last]; exact Submodule.mem_top) hx

/-- An eigenfunctional detects its scalar on at least one grade of a filtration
on which the operator acts by scalars. -/
theorem exists_graded_scalar_of_eigenfunctional (s : ObjectRepFiltration X n)
    (z : H) (c : Fin n → ℂ) (hgrade : ∀ i w, (s.gradedRepresentation i).ρ z w = c i • w)
    (f : X →ₗ[ℂ] ℂ) (hf : f ≠ 0) (a : ℂ)
    (ha : ∀ w, f (X.ρ z w) = a * f w) :
    ∃ i, c i = a := by
  by_contra! h
  have hzero (i : Fin (n + 1)) : ∀ w ∈ s.subrepresentation i, f w = 0 := by
    induction i using Fin.induction with
    | zero =>
      intro w hw
      rw [s.subrepresentation_zero] at hw
      rw [CentralEigenspaceSplitting.mem_bot_iff.mp hw, map_zero]
    | succ i ih =>
      intro w hw
      have hstep := CentralEigenspaceSplitting.sub_smul_mem_of_graded s z c hgrade i hw
      have hprod := ih _ hstep
      rw [map_sub, map_smul, ha, smul_eq_mul, ← sub_mul] at hprod
      exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (h i).symm)
  apply hf
  ext w
  exact hzero (Fin.last n) w (by rw [s.subrepresentation_last]; exact Submodule.mem_top)

end Langlands.ObjectRepFiltration

namespace Langlands.Aubert.General

universe uG uV uH

variable {G : Type uG} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  (U M O : Subgroup G) (hU : IsClosed (U : Set G)) (hO : IsClosed (O : Set G))
  (hMU : M ≤ Subgroup.normalizer U) (hMO : M ≤ Subgroup.normalizer O)
  (g : G) (hc : ∀ m ∈ M, m * g = g * m)
  (hBasis : Jacquet.HasOppositeIwahoriContractionBasis U M O g)
  (hδ : ∀ m : M,
    HaarModulus.closedRestrictCharacter U hU M hMU m *
      HaarModulus.closedRestrictCharacter O hO M hMO m = 1)

set_option quotPrecheck false

local notation "rU" => normalizedJacquetFunctor U M hU hMU
local notation "rO" => normalizedJacquetFunctor O M hO hMO

/-- The conjugate-linear opposite Jacquet equivalence intertwines
the normalized Levi actions. -/
theorem unitaryOppositeJacquetDualConjugateEquiv_apply_action
    (A : SmoothRep.{0, uG, uV} ℂ G) (hA : A.IsAdmissible)
    (b : InvariantPositiveForm A.representation) (m : M) (x : (rU).obj A) :
    let e := unitaryOppositeJacquetDualConjugateEquiv U M O hU hO hMU hMO g hc hBasis hδ A hA b
    e (((rU).obj A).representation m x) =
      ((rO).obj A).contragredient.representation m (e x) := by
  let eU := unitaryJacquetConjugateEquiv U M hU hMU
    (Jacquet.compactOpenCofinal_of_oppositeIwahoriContractionBasis hBasis) A hA b
  let E := SmoothRep.equivOfIso
    ((naturalNormalizedJacquetDualityOfIwahoriContractionsOfReciprocalModulus
      U M O hU hO hMU hMO g hc hBasis hδ).iso A hA)
  change E (eU (((rU).obj A).representation m x)) =
    ((rO).obj A).contragredient.representation m (E (eU x))
  rw [unitaryJacquetConjugateEquiv_apply_action]
  exact E.toIntertwiningMap.isIntertwining _ _ m (eU x)

/-- The linear functional on the opposite normalized Jacquet module attached to a
vector `x` of the normalized Jacquet module of a unitary admissible representation:
the image of `x` under the conjugate-linear opposite Jacquet equivalence
`unitaryOppositeJacquetDualConjugateEquiv`. -/
def oppositeJacquetFunctional
    (A : SmoothRep.{0, uG, uV} ℂ G) (hA : A.IsAdmissible)
    (b : InvariantPositiveForm A.representation) (x : (rU).obj A) :
    (rO).obj A →ₗ[ℂ] ℂ :=
  (unitaryOppositeJacquetDualConjugateEquiv U M O hU hO hMU hMO g hc hBasis hδ A hA b x).val

/-- The opposite Jacquet functional of a nonzero vector is nonzero. -/
theorem oppositeJacquetFunctional_ne_zero
    (A : SmoothRep.{0, uG, uV} ℂ G) (hA : A.IsAdmissible)
    (b : InvariantPositiveForm A.representation) (x : (rU).obj A) (hx : x ≠ 0) :
    oppositeJacquetFunctional U M O hU hO hMU hMO g hc hBasis hδ A hA b x ≠ 0 := by
  let e := unitaryOppositeJacquetDualConjugateEquiv U M O hU hO hMU hMO g hc hBasis hδ A hA b
  intro h
  apply hx (e.injective ?_)
  rw [map_zero]
  exact Subtype.ext h

/-- If `x` is an eigenvector of `m` with eigenvalue `a`, its opposite Jacquet
functional is an eigenfunctional of `m` with the inverse conjugate scalar. -/
theorem oppositeJacquetFunctional_apply_action
    (A : SmoothRep.{0, uG, uV} ℂ G) (hA : A.IsAdmissible)
    (b : InvariantPositiveForm A.representation) (m : M) (a : ℂˣ)
    (x : (rU).obj A) (ha : ((rU).obj A).representation m x = (a : ℂ) • x)
    (y : (rO).obj A) :
    oppositeJacquetFunctional U M O hU hO hMU hMO g hc hBasis hδ A hA b x
        (((rO).obj A).representation m y) =
      (starRingEnd ℂ (a : ℂ))⁻¹ *
        oppositeJacquetFunctional U M O hU hO hMU hMO g hc hBasis hδ A hA b x y := by
  let e := unitaryOppositeJacquetDualConjugateEquiv U M O hU hO hMU hMO g hc hBasis hδ A hA b
  let f := oppositeJacquetFunctional U M O hU hO hMU hMO g hc hBasis hδ A hA b x
  have heq : ((rO).obj A).contragredient.representation m (e x) =
      (starRingEnd ℂ (a : ℂ)) • e x := by
    rw [← unitaryOppositeJacquetDualConjugateEquiv_apply_action
      U M O hU hO hMU hMO g hc hBasis hδ A hA b m x, ha, e.map_smulₛₗ]
  have h := congrArg (fun ℓ : ((rO).obj A).contragredient =>
    ℓ.val (((rO).obj A).representation m y)) heq
  change f (((rO).obj A).representation m⁻¹ (((rO).obj A).representation m y)) =
    starRingEnd ℂ (a : ℂ) * f (((rO).obj A).representation m y) at h
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h
  have hne : starRingEnd ℂ (a : ℂ) ≠ 0 := by simp
  change f _ = _ * f y
  apply mul_left_cancel₀ hne
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, ← h]

include hc hBasis hδ in
/-- An eigenvector in one normalized Jacquet module of a unitary representation
gives an eigenfunctional with inverse conjugate scalar on the opposite module. -/
theorem exists_oppositeJacquet_eigenfunctional
    (A : SmoothRep.{0, uG, uV} ℂ G) (hA : A.IsAdmissible)
    (b : InvariantPositiveForm A.representation) (m : M) (a : ℂˣ)
    (x : (rU).obj A) (hx : x ≠ 0) (ha : ((rU).obj A).representation m x = (a : ℂ) • x) :
    ∃ f : (rO).obj A →ₗ[ℂ] ℂ, f ≠ 0 ∧
      ∀ y, f (((rO).obj A).representation m y) = (starRingEnd ℂ (a : ℂ))⁻¹ * f y :=
  ⟨oppositeJacquetFunctional U M O hU hO hMU hMO g hc hBasis hδ A hA b x,
    oppositeJacquetFunctional_ne_zero U M O hU hO hMU hMO g hc hBasis hδ A hA b x hx,
    oppositeJacquetFunctional_apply_action U M O hU hO hMU hMO g hc hBasis hδ A hA b m a x ha⟩

include hc hBasis hδ in
/-- When the opposite module has a finite filtration with scalar actions
at `m`, one of its graded scalars is the inverse conjugate of the original eigenvalue. -/
theorem exists_oppositeJacquet_graded_scalar
    (A : SmoothRep.{0, uG, uV} ℂ G) (hA : A.IsAdmissible)
    (b : InvariantPositiveForm A.representation) (m : M) (a : ℂˣ)
    (x : (rU).obj A) (hx : x ≠ 0) (ha : ((rU).obj A).representation m x = (a : ℂ) • x)
    {n : ℕ} (s : ObjectRepFiltration ((rO).obj A).obj n)
    (c : Fin n → ℂ) (hgrade : ∀ i w, (s.gradedRepresentation i).ρ m w = c i • w) :
    ∃ i, c i = (starRingEnd ℂ (a : ℂ))⁻¹ := by
  obtain ⟨f, hf, he⟩ := exists_oppositeJacquet_eigenfunctional
    U M O hU hO hMU hMO g hc hBasis hδ A hA b m a x hx ha
  exact s.exists_graded_scalar_of_eigenfunctional m c hgrade f hf _ he

include hc hBasis hδ in
/-- A comparison of the opposite and upper Jacquet actions at two Levi elements
obstructs unitarity when the norms of the graded scalars exclude reciprocity. -/
theorem not_isUnitarizable_of_oppositeJacquet_graded_norms
    (A : SmoothRep.{0, uG, uV} ℂ G) (hA : A.IsAdmissible)
    (m : M) {H : Type uH} [Group H] [TopologicalSpace H]
    (X : SmoothRep.{0, uH, uV} ℂ H) (m' : H) (e : (rO).obj A ≃ₗ[ℂ] X)
    (he : ∀ y, e (((rO).obj A).representation m y) = X.representation m' (e y))
    [Nontrivial ((rU).obj A)] {n : ℕ} (s : ObjectRepFiltration ((rU).obj A).obj n)
    {n' : ℕ} (t : ObjectRepFiltration X.obj n') (c : Fin n → ℂ) (c' : Fin n' → ℂ)
    (hgrade : ∀ i w, (s.gradedRepresentation i).ρ m w = c i • w)
    (hgrade' : ∀ i w, (t.gradedRepresentation i).ρ m' w = c' i • w)
    (hgap : ∀ i j, ‖c i‖⁻¹ < ‖c' j‖) :
    ¬ IsUnitarizable A.representation := by
  rintro ⟨b⟩
  obtain ⟨i, x, hx, hix⟩ := s.exists_eigenvector_of_graded_scalars m c hgrade
  have hci : c i ≠ 0 := by
    intro h
    rw [h, zero_smul] at hix
    apply hx
    have h' := congrArg (fun y => ((rU).obj A).representation m⁻¹ y) hix
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
      map_zero] at h'
  obtain ⟨f, hf, hfm⟩ := exists_oppositeJacquet_eigenfunctional
    U M O hU hO hMU hMO g hc hBasis hδ A hA b m (Units.mk0 (c i) hci) x hx hix
  let F := f.comp e.symm.toLinearMap
  have hF : F ≠ 0 := by
    intro h
    apply hf
    ext y
    have hy := congrArg (fun l : X →ₗ[ℂ] ℂ => l (e y)) h
    simpa [F] using hy
  have hFm (y : X) :
      F (X.representation m' y) = (starRingEnd ℂ (c i))⁻¹ * F y := by
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [← he z]
    simpa [F] using hfm z
  obtain ⟨j, hj⟩ := t.exists_graded_scalar_of_eigenfunctional m' c' hgrade' F hF _ hFm
  have hg := hgap i j
  rw [hj, norm_inv, Complex.norm_conj] at hg
  exact (lt_irrefl _) hg

end Langlands.Aubert.General
