import Langlands.AbelianScheme.RegularModel.NumericalTypePicardGraphBoundStatement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The graph bound for torsion of a numerical Picard group -/

noncomputable section

open Function Matrix LinearMap Submodule
open scoped BigOperators

namespace Langlands.AbelianScheme

variable {ι : Type*} [Fintype ι]
variable (ℓ : ℕ) [Fact ℓ.Prime]

private abbrev Cokernel (A : Matrix ι ι ℤ) :=
  (ι → ℤ) ⧸ LinearMap.range A.mulVecLin

private abbrev reduceVector (ℓ : ℕ) {α : Type*} (z : α → ℤ) (i : α) : ZMod ℓ := z i

local notation "F" => ZMod ℓ
local notation "red" => reduceVector ℓ
local notation "Aₗ" A => Matrix.map A (Int.castRingHom F)

omit [Fact ℓ.Prime] in
private theorem mulVec_red (A : Matrix ι ι ℤ) (z : ι → ℤ) :
    (Aₗ A).mulVec (red z) = red (A.mulVec z) := by
  exact funext fun i ↦ (RingHom.map_mulVec (Int.castRingHom F) A z i).symm

private theorem lift_kernel (A : Matrix ι ι ℤ) (v : LinearMap.ker (Aₗ A).mulVecLin) :
    ∃ z y : ι → ℤ, red z = v.1 ∧ A.mulVec z = (ℓ : ℤ) • y := by
  choose z hz using fun i ↦ ZMod.intCast_surjective (v.1 i)
  have hred : red z = v.1 := funext hz
  have hzero : red (A.mulVec z) = 0 := by
    rw [← mulVec_red ℓ A z, hred]
    exact v.2
  have hdiv (i : ι) : (ℓ : ℤ) ∣ A.mulVec z i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hzero i)
  choose y hy using hdiv
  exact ⟨z, y, hred, funext hy⟩

omit [Fact ℓ.Prime] in
private theorem coker_class_of_division (A : Matrix ι ι ℤ)
    {z y : ι → ℤ} (h : A.mulVec z = (ℓ : ℤ) • y) :
    (Submodule.Quotient.mk y : Cokernel A) ∈ AddSubgroup.torsionBy (Cokernel A) (ℓ : ℤ) := by
  rw [AddSubgroup.torsionBy.nsmul_iff, ← Nat.cast_smul_eq_nsmul ℤ]
  change (ℓ : ℤ) • (LinearMap.range A.mulVecLin).mkQ y = 0
  rw [← map_smul]
  change (Submodule.Quotient.mk ((ℓ : ℤ) • y) : Cokernel A) = 0
  rw [← h, Submodule.Quotient.mk_eq_zero]
  exact ⟨z, rfl⟩

private theorem coker_division_unique (A : Matrix ι ι ℤ)
    {z z' y y' : ι → ℤ} (hred : red z = red z') (h : A.mulVec z = (ℓ : ℤ) • y)
    (h' : A.mulVec z' = (ℓ : ℤ) • y') :
    (Submodule.Quotient.mk y : Cokernel A) = Submodule.Quotient.mk y' := by
  have hdvd (i : ι) : (ℓ : ℤ) ∣ (z - z') i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [congrFun hred i]
  choose w hw using hdvd
  have hd : z - z' = (ℓ : ℤ) • w := funext hw
  have heq : A.mulVec w = y - y' := by
    have hc : (ℓ : ℤ) • A.mulVec w = (ℓ : ℤ) • (y - y') := by
      rw [← mulVec_smul, ← hd, mulVec_sub, h, h', smul_sub]
    ext i
    have hi := congrFun hc i
    change (ℓ : ℤ) * (A.mulVec w i) = (ℓ : ℤ) * ((y - y') i) at hi
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero) hi
  apply sub_eq_zero.mp
  change (LinearMap.range A.mulVecLin).mkQ y - (LinearMap.range A.mulVecLin).mkQ y' = 0
  rw [← map_sub]
  change (Submodule.Quotient.mk (y - y') : Cokernel A) = 0
  rw [← heq, Submodule.Quotient.mk_eq_zero]
  exact ⟨w, rfl⟩

/-- The lift-and-divide map from the kernel modulo `ℓ` to the `ℓ`-torsion of the
integral cokernel. -/
private def cokerConnecting (A : Matrix ι ι ℤ) :
    letI : Module F (AddSubgroup.torsionBy (Cokernel A) (ℓ : ℤ)) :=
      AddSubgroup.torsionBy.zmodModule
    LinearMap.ker (Aₗ A).mulVecLin →ₗ[F] AddSubgroup.torsionBy (Cokernel A) (ℓ : ℤ) := by
  letI : Module F (AddSubgroup.torsionBy (Cokernel A) (ℓ : ℤ)) :=
    AddSubgroup.torsionBy.zmodModule
  let K := LinearMap.ker (Aₗ A).mulVecLin
  let z (v : K) := (lift_kernel ℓ A v).choose
  let y (v : K) := (lift_kernel ℓ A v).choose_spec.choose
  have hz (v : K) : red (z v) = v.1 := (lift_kernel ℓ A v).choose_spec.choose_spec.1
  have hy (v : K) : A.mulVec (z v) = (ℓ : ℤ) • y v :=
    (lift_kernel ℓ A v).choose_spec.choose_spec.2
  exact AddMonoidHom.toZModLinearMap ℓ {
    toFun := fun v ↦ ⟨Submodule.Quotient.mk (y v), coker_class_of_division ℓ A (hy v)⟩
    map_zero' := by
      apply Subtype.ext
      exact coker_division_unique ℓ A (z' := 0)
        ((hz 0).trans (show red (0 : ι → ℤ) = 0 by ext i; simp [reduceVector]).symm)
        (hy 0) (by simp)
    map_add' u v := by
      apply Subtype.ext
      change Submodule.Quotient.mk (y (u + v)) =
        (LinearMap.range A.mulVecLin).mkQ (y u) + (LinearMap.range A.mulVecLin).mkQ (y v)
      rw [← map_add]
      refine coker_division_unique ℓ A (z' := z u + z v) ?_ (hy (u + v)) ?_
      · rw [hz (u + v), show red (z u + z v) = red (z u) + red (z v) by ext i; simp [reduceVector],
          hz u, hz v]
        rfl
      · rw [mulVec_add, hy u, hy v, smul_add] }

private theorem cokerConnecting_spec (A : Matrix ι ι ℤ)
    (v : LinearMap.ker (Aₗ A).mulVecLin) {z y : ι → ℤ}
    (hz : red z = v.1) (hy : A.mulVec z = (ℓ : ℤ) • y) :
    (cokerConnecting ℓ A v).1 = Submodule.Quotient.mk y := by
  have h := (lift_kernel ℓ A v).choose_spec.choose_spec
  exact coker_division_unique ℓ A (h.1.trans hz.symm) h.2 hy

private theorem red_mem_ker_of_mulVec (A : Matrix ι ι ℤ) {z y : ι → ℤ}
    (hy : A.mulVec z = (ℓ : ℤ) • y) :
    red z ∈ LinearMap.ker (Aₗ A).mulVecLin := by
  change (Aₗ A).mulVec (red z) = 0
  rw [mulVec_red, hy]
  ext i
  change (((ℓ : ℤ) * y i : ℤ) : F) = 0
  simp

private theorem cokerConnecting_surjective (A : Matrix ι ι ℤ) :
    Surjective (cokerConnecting ℓ A) := by
  intro t
  obtain ⟨y, hy⟩ := (LinearMap.range A.mulVecLin).mkQ_surjective t.1
  have hzero : (LinearMap.range A.mulVecLin).mkQ ((ℓ : ℤ) • y) = 0 := by
    rw [map_smul, hy, Nat.cast_smul_eq_nsmul]
    exact AddSubgroup.torsionBy.nsmul_iff.mp t.2
  change (Submodule.Quotient.mk ((ℓ : ℤ) • y) : Cokernel A) = 0 at hzero
  obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp hzero
  change A.mulVec z = (ℓ : ℤ) • y at hz
  let v : LinearMap.ker (Aₗ A).mulVecLin := ⟨red z, red_mem_ker_of_mulVec ℓ A hz⟩
  refine ⟨v, Subtype.ext ?_⟩
  exact (cokerConnecting_spec ℓ A v rfl hz).trans hy

private theorem coker_torsion_finrank (A : Matrix ι ι ℤ) (m : ι → ℤ)
    (hm : A.mulVec m = 0) (hnonzero : ∃ i, (m i : F) ≠ 0) :
    let T := AddSubgroup.torsionBy (Cokernel A) (ℓ : ℤ)
    letI : Module F T := AddSubgroup.torsionBy.zmodModule
    Module.Finite F T ∧
      Module.finrank F T + 1 ≤ Module.finrank F (LinearMap.ker (Aₗ A).mulVecLin) := by
  let T := AddSubgroup.torsionBy (Cokernel A) (ℓ : ℤ)
  let : Module F T := AddSubgroup.torsionBy.zmodModule
  let g := cokerConnecting ℓ A
  let v : LinearMap.ker (Aₗ A).mulVecLin :=
    ⟨red m, red_mem_ker_of_mulVec ℓ A (z := m) (y := 0) (by simpa using hm)⟩
  have hgv : g v = 0 := by
    apply Subtype.ext
    simpa using cokerConnecting_spec ℓ A v (y := 0) rfl (by simpa using hm)
  let w : LinearMap.ker g := ⟨v, hgv⟩
  have hw : w ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := hnonzero
    exact hi (congrArg (fun z : LinearMap.ker g ↦ z.1.1 i) h)
  let : Nontrivial (LinearMap.ker g) := ⟨⟨w, 0, hw⟩⟩
  have hpos : 0 < Module.finrank F (LinearMap.ker g) :=
    Module.finrank_pos (R := F) (M := LinearMap.ker g)
  have hsurj := cokerConnecting_surjective ℓ A
  have hdim := LinearMap.finrank_range_add_finrank_ker g
  have hrange : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top] at hdim
  change Module.finrank F T + Module.finrank F (LinearMap.ker g) = _ at hdim
  refine ⟨Module.Finite.of_surjective g hsurj, ?_⟩
  change Module.finrank F T + 1 ≤ _
  omega

namespace NumericalType

variable (T : NumericalType)

private def incidence : Matrix (↥T.edges) (Fin T.n) F :=
  fun e i ↦ (if i = e.1.1 then 1 else 0) - (if i = e.1.2 then 1 else 0)

private theorem incidence_mulVec (v : Fin T.n → F) (e : ↥T.edges) :
    (incidence ℓ T).mulVec v e = v e.1.1 - v e.1.2 := by
  simp [incidence, Matrix.mulVec, dotProduct, sub_mul, ite_mul, Finset.sum_sub_distrib]

private theorem inc_eq_of_adj {v : Fin T.n → F}
    (hv : (incidence ℓ T).mulVec v = 0) {i j : Fin T.n}
    (hij : (intersectionGraph T.intersection T.symmetric).Adj i j) : v i = v j := by
  change i ≠ j ∧ 0 < T.intersection i j at hij
  rcases lt_or_gt_of_ne hij.1 with hlt | hlt
  · let e : ↥T.edges := ⟨(i, j), by simp [NumericalType.edges, hlt, hij.2]⟩
    have h := congrFun hv e
    rw [incidence_mulVec] at h
    exact sub_eq_zero.mp h
  · have hpos : 0 < T.intersection j i := by
      rw [T.symmetric.apply i j]
      exact hij.2
    let e : ↥T.edges := ⟨(j, i), by simp [NumericalType.edges, hlt, hpos]⟩
    have h := congrFun hv e
    rw [incidence_mulVec] at h
    exact (sub_eq_zero.mp h).symm

private theorem incidence_ker_eq_range_const :
    LinearMap.ker (incidence ℓ T).mulVecLin =
      LinearMap.range (LinearMap.const (R := F) (ι := Fin T.n) : F →ₗ[F] (Fin T.n → F)) := by
  ext v
  constructor
  · intro hv
    change (incidence ℓ T).mulVec v = 0 at hv
    have hwalk {i j : Fin T.n}
        (w : (intersectionGraph T.intersection T.symmetric).Walk i j) : v i = v j := by
      induction w with
      | nil => rfl
      | cons h _ ih => exact (inc_eq_of_adj ℓ T hv h).trans ih
    let i := T.connected.nonempty.some
    refine ⟨v i, funext fun j ↦ ?_⟩
    obtain ⟨w⟩ := T.connected i j
    exact hwalk w
  · rintro ⟨r, rfl⟩
    change (incidence ℓ T).mulVec (fun _ ↦ r) = 0
    ext e
    rw [incidence_mulVec, sub_self]
    rfl

private theorem incidence_rank : (incidence ℓ T).rank + 1 = T.n := by
  classical
  let c : F →ₗ[F] (Fin T.n → F) := LinearMap.const
  have hc : Injective c := by
    intro r s h
    exact congrFun h T.connected.nonempty.some
  have hdim := (incidence ℓ T).mulVecLin.finrank_range_add_finrank_ker
  change (incidence ℓ T).rank + Module.finrank F (LinearMap.ker (incidence ℓ T).mulVecLin) =
    Module.finrank F (Fin T.n → F) at hdim
  have hker : LinearMap.ker (incidence ℓ T).mulVecLin = LinearMap.range c :=
    incidence_ker_eq_range_const ℓ T
  rw [hker, ← (LinearEquiv.ofInjective c hc).finrank_eq, Module.finrank_self,
    Module.finrank_pi, Fintype.card_fin] at hdim
  exact hdim

private theorem mem_edges_iff {e : Fin T.n × Fin T.n} :
    e ∈ T.edges ↔ e.1 < e.2 ∧ 0 < T.intersection e.1 e.2 := by
  simp [NumericalType.edges]

private theorem endpoint_of_incidence_ne_zero (e : ↥T.edges) {i : Fin T.n}
    (hi : incidence ℓ T e i ≠ 0) : i = e.1.1 ∨ i = e.1.2 := by
  by_contra! h
  exact hi (by simp [incidence, h.1, h.2])

private theorem incidence_prod_eq_zero (e : ↥T.edges) {i j : Fin T.n}
    (hij : i < j) (he : e.1 ≠ (i, j)) :
    incidence ℓ T e i * incidence ℓ T e j = 0 := by
  by_contra h
  have hi := endpoint_of_incidence_ne_zero ℓ T e (left_ne_zero_of_mul h)
  have hj := endpoint_of_incidence_ne_zero ℓ T e (right_ne_zero_of_mul h)
  obtain hi | hi := hi <;> obtain hj | hj := hj
  · exact hij.ne (hi.trans hj.symm)
  · exact he (Prod.ext hi.symm hj.symm)
  · have hlt := ((mem_edges_iff T).mp e.2).1
    rw [← hj, ← hi] at hlt
    exact (not_lt_of_ge hij.le) hlt
  · exact hij.ne (hi.trans hj.symm)

private def multiplicityDiagonal : Matrix (Fin T.n) (Fin T.n) F :=
  diagonal (red T.multiplicity)

private def scaledIntersection : Matrix (Fin T.n) (Fin T.n) F :=
  multiplicityDiagonal ℓ T * (Aₗ T.intersection) * multiplicityDiagonal ℓ T

private theorem scaledIntersection_apply (i j : Fin T.n) :
    scaledIntersection ℓ T i j =
      (T.multiplicity i : F) * (T.intersection i j : F) * (T.multiplicity j : F) := by
  simp [scaledIntersection, multiplicityDiagonal]

private def edgeWeight (e : ↥T.edges) : F :=
  -scaledIntersection ℓ T e.1.1 e.1.2

private def laplacian : Matrix (Fin T.n) (Fin T.n) F :=
  (incidence ℓ T)ᵀ * diagonal (edgeWeight ℓ T) * incidence ℓ T

private theorem laplacian_apply (i j : Fin T.n) :
    laplacian ℓ T i j =
      ∑ e : ↥T.edges, incidence ℓ T e i * edgeWeight ℓ T e * incidence ℓ T e j := by
  rw [laplacian, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

private theorem laplacian_eq_scaled_of_lt {i j : Fin T.n} (hij : i < j) :
    laplacian ℓ T i j = scaledIntersection ℓ T i j := by
  rw [laplacian_apply]
  by_cases ha : 0 < T.intersection i j
  · let e₀ : ↥T.edges := ⟨(i, j), (mem_edges_iff T).mpr ⟨hij, ha⟩⟩
    rw [Finset.sum_eq_single e₀]
    · simp [edgeWeight, incidence, e₀, hij.ne, hij.ne']
    · intro e _ he
      rw [mul_right_comm,
        incidence_prod_eq_zero ℓ T e hij (fun h ↦ he (Subtype.ext h)), zero_mul]
    · simp
  · have hzero := le_antisymm (le_of_not_gt ha) (T.offDiagonal_nonneg i j hij.ne)
    rw [scaledIntersection_apply, hzero]
    simp only [Int.cast_zero, mul_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro e _
    have he : e.1 ≠ (i, j) := by
      intro heq
      have hpos := ((mem_edges_iff T).mp e.2).2
      rw [heq] at hpos
      exact ha hpos
    rw [mul_right_comm, incidence_prod_eq_zero ℓ T e hij he, zero_mul]

private theorem laplacian_eq_scaled :
    laplacian ℓ T = scaledIntersection ℓ T := by
  have hL : (laplacian ℓ T).IsSymm := by
    change (laplacian ℓ T)ᵀ = laplacian ℓ T
    simp [laplacian, transpose_mul, Matrix.mul_assoc]
  have hB : (scaledIntersection ℓ T).IsSymm := by
    ext i j
    change scaledIntersection ℓ T j i = scaledIntersection ℓ T i j
    rw [scaledIntersection_apply, scaledIntersection_apply, T.symmetric.apply i j]
    ring
  have hoff {i j : Fin T.n} (hij : i ≠ j) :
      laplacian ℓ T i j = scaledIntersection ℓ T i j := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact laplacian_eq_scaled_of_lt ℓ T h
    · rw [← hL.apply i j, ← hB.apply i j]
      exact laplacian_eq_scaled_of_lt ℓ T h
  ext i j
  by_cases hij : i = j
  · subst j
    have hinc : (incidence ℓ T).mulVec 1 = 0 := by
      ext e
      rw [incidence_mulVec]
      simp
    have hLzero : (laplacian ℓ T).mulVec 1 = 0 := by
      rw [laplacian, ← mulVec_mulVec, hinc, mulVec_zero]
    have hBzero : (scaledIntersection ℓ T).mulVec 1 = 0 := by
      have hmass : (multiplicityDiagonal ℓ T).mulVec 1 = red T.multiplicity := by
        ext e
        simp [multiplicityDiagonal, mulVec_diagonal]
      rw [scaledIntersection, ← mulVec_mulVec, hmass, ← mulVec_mulVec, mulVec_red,
        T.mulVec_multiplicity]
      rw [show (red (0 : Fin T.n → ℤ)) = 0 by ext u; simp [reduceVector], mulVec_zero]
    have hleft := congrFun hLzero i
    have hright := congrFun hBzero i
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at hleft hright
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hleft hright
    have hsum : ∑ j ∈ Finset.univ.erase i, laplacian ℓ T i j =
        ∑ j ∈ Finset.univ.erase i, scaledIntersection ℓ T i j :=
      Finset.sum_congr rfl fun j hj ↦ hoff (Finset.ne_of_mem_erase hj).symm
    rw [hsum] at hleft
    exact add_right_cancel (hleft.trans hright.symm)
  · exact hoff hij

private theorem modKernel_bound
    (hm : ∀ i, (T.multiplicity i : F) ≠ 0)
    (ha : ∀ i j, i ≠ j → 0 < T.intersection i j → (T.intersection i j : F) ≠ 0) :
    Module.finrank F (LinearMap.ker (Aₗ T.intersection).mulVecLin) ≤
      T.topologicalGenus + 1 := by
  let D := incidence ℓ T
  let W := diagonal (edgeWeight ℓ T)
  let M := multiplicityDiagonal ℓ T
  let A := Aₗ T.intersection
  have hM : M.det ≠ 0 := by
    rw [show M = diagonal (red T.multiplicity) from rfl, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hm i
  have hW : W.det ≠ 0 := by
    rw [show W = diagonal (edgeWeight ℓ T) from rfl, det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro e _
    have he := (mem_edges_iff T).mp e.2
    rw [edgeWeight, neg_ne_zero, scaledIntersection_apply]
    exact mul_ne_zero (mul_ne_zero (hm _) (ha _ _ he.1.ne he.2)) (hm _)
  have hrank : (Dᵀ * W * D).rank = A.rank := by
    change (laplacian ℓ T).rank = A.rank
    rw [laplacian_eq_scaled]
    change (M * A * M).rank = A.rank
    rw [Matrix.rank_mul_eq_left_of_det_ne_zero M (M * A) hM,
      Matrix.rank_mul_eq_right_of_det_ne_zero M A hM]
  have hsylvester := Matrix.rank_mul_ge (Dᵀ * W) D
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero W Dᵀ hW, Matrix.rank_transpose, hrank,
    Fintype.card_coe] at hsylvester
  have hr : D.rank + 1 = T.n := incidence_rank ℓ T
  have hdim := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank F (LinearMap.ker A.mulVecLin) =
    Module.finrank F (Fin T.n → F) at hdim
  rw [Module.finrank_pi, Fintype.card_fin] at hdim
  change Module.finrank F (LinearMap.ker A.mulVecLin) ≤ 1 + T.edges.card - T.n + 1
  omega

private theorem picard_injects_into_cokernel :
    ∃ f : T.Pic →ₗ[ℤ] Cokernel T.intersection, Injective f := by
  let M := diagonal T.constantDegree
  let μ := M.mulVecLin
  have hμ : Injective μ := by
    intro z z' h
    ext i
    have hi := congrFun h i
    change (diagonal T.constantDegree).mulVec z i =
      (diagonal T.constantDegree).mulVec z' i at hi
    rw [mulVec_diagonal, mulVec_diagonal] at hi
    exact mul_left_cancel₀ (T.constantDegree_pos i).ne' hi
  have hmat : M * T.degreeMatrix = T.intersection := by
    ext i j
    change (diagonal T.constantDegree * T.degreeMatrix) i j = _
    rw [diagonal_mul, NumericalType.degreeMatrix,
      Int.mul_ediv_cancel_of_dvd (T.constantDegree_dvd i j)]
  have hcomp (z : Fin T.n → ℤ) :
      μ (T.degreeMatrix.mulVecLin z) = T.intersection.mulVecLin z := by
    change M.mulVec (T.degreeMatrix.mulVec z) = T.intersection.mulVec z
    rw [mulVec_mulVec, hmat]
  let q := (LinearMap.range T.intersection.mulVecLin).mkQ
  have hker : LinearMap.range T.degreeMatrix.mulVecLin ≤ LinearMap.ker (q.comp μ) := by
    rintro z ⟨y, rfl⟩
    change q (μ (T.degreeMatrix.mulVecLin y)) = 0
    rw [hcomp]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩
  let f := (LinearMap.range T.degreeMatrix.mulVecLin).liftQ (q.comp μ) hker
  refine ⟨f, (injective_iff_map_eq_zero f).mpr ?_⟩
  intro t ht
  obtain ⟨z, rfl⟩ := (LinearMap.range T.degreeMatrix.mulVecLin).mkQ_surjective t
  change (Submodule.Quotient.mk (μ z) : Cokernel T.intersection) = 0 at ht
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp ht
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, hμ ((hcomp y).trans hy)⟩

end NumericalType

/-- The prime torsion in the numerical Picard group is bounded by the cycle rank of the
intersection graph once the multiplicities and edge entries survive reduction. -/
theorem numericalTypePicardGraphBound : NumericalTypePicardGraphBoundStatement := by
  intro T ℓ _ hm ha
  let V := AddSubgroup.torsionBy T.Pic (ℓ : ℤ)
  let W := AddSubgroup.torsionBy (Cokernel T.intersection) (ℓ : ℤ)
  let : Module (ZMod ℓ) V := AddSubgroup.torsionBy.zmodModule
  let : Module (ZMod ℓ) W := AddSubgroup.torsionBy.zmodModule
  obtain ⟨f, hf⟩ := T.picard_injects_into_cokernel
  let g : V →ₗ[ZMod ℓ] W := AddMonoidHom.toZModLinearMap ℓ {
    toFun := fun v ↦ ⟨f v, AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp v.2, map_zero])⟩
    map_zero' := Subtype.ext f.map_zero
    map_add' u v := Subtype.ext (f.map_add u v) }
  have hg : Injective g := fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))
  obtain ⟨hfin, hdim⟩ := coker_torsion_finrank ℓ T.intersection T.multiplicity
    T.mulVec_multiplicity ⟨T.connected.nonempty.some, hm _⟩
  let : Module.Finite (ZMod ℓ) W := hfin
  have hgraph := T.modKernel_bound ℓ hm ha
  have hVW := LinearMap.finrank_le_finrank_of_injective hg
  change Module.finrank (ZMod ℓ) W + 1 ≤ _ at hdim
  change Module.Finite (ZMod ℓ) V ∧ Module.finrank (ZMod ℓ) V ≤ T.topologicalGenus
  exact ⟨Module.Finite.of_injective g hg, by omega⟩

end Langlands.AbelianScheme
