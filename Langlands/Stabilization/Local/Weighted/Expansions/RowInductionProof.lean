import Langlands.Stabilization.Local.Weighted.Expansions.RowInduction
import Langlands.Stabilization.Local.Weighted.Expansions.LeviGermProof
import Langlands.Stabilization.Local.Weighted.Expansions.ClassInductionProof

/-! # Transport of the ordinary tensor coefficients under induction -/

noncomputable section
open Classical Filter Langlands.Endoscopy.Weighted.LogGerm
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z a b

variable {A B : Tests.{u,v}} {p : Filter A.Index} {q : Filter B.Index}
  {s : A.Index → A.Index →₀ ℂ} {t : B.Index → B.Index →₀ ℂ}
  {W : Type w} [Group W] [TopologicalSpace W]
  {F : Type y} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {N : ℕ}
  {E : Type a} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {I K : Type} [Fintype I] [Fintype K]

/-- For a positive denominator, the restrictions given by `leviGerm` for the
retained lower Levis satisfy `Restricts`. -/
lemma LeviRootRestriction.exists_restriction (D : LeviRootRestriction E I K) (hN : 0 < N) :
    ∃ R, D.Restricts (F := F) N R := by
  have h (l : D.levis) := leviGerm E I K D l l.prop F N hN
  choose Q R hQ hR hU using h
  refine ⟨R, fun l => ⟨hR l, fun J hJ => ?_⟩⟩
  rw [(hU l J hJ).2.1]
  exact (hU l J hJ).2.2.2

/-- A signed class sum only uses the weights of root bases. -/
private lemma sum_congr_weights {S : Finset (I → ℤ)} {n : ℕ} {b b' : Finset (I → ℤ) → ℝ}
    (h : ∀ C ∈ rootBases S n, b C = b' C) (J : Submodule ℤ (I → ℤ)) :
    rationalClassSum F N S n J b = rationalClassSum F N S n J b' := by
  unfold rationalClassSum
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [h C (Finset.mem_filter.mp hC).1]

namespace StableRow

variable (Y : StableRow.{u,v,w,x,y,z} q t F N I W)

/-- On an orbital generator the ordinary coefficient is the pure tensor of its
class sum germ and its class in the induction quotient. -/
lemma ordinary_basis (J : Submodule ℤ (I → ℤ)) (j : Y.κ) :
    Y.ordinary J (Y.D j) =
      (⟨_, Y.hb J j⟩ : rationalU F N Y.S Y.n J) ⊗ₜ[ℂ] ((orbitalAnn q Y.r).mkQ (Y.D j)) := by
  rw [ordinary, rationalRhoJ, Module.Basis.constr_basis]

/-- If all generators in the support of `v` have the class sum germ `g`, the
ordinary coefficient of `v` is `g` tensored with the class of `v`. -/
lemma ordinary_support (J : Submodule ℤ (I → ℤ)) (v : geometricAt B q)
    (g : Germ (atOne F I) ℂ) (h : ∀ j ∈ (Y.D.repr v).support,
      germ F I (rationalClassSum F N Y.S Y.n J (Y.b j)) = g) :
    includeGerm _ _ (Y.ordinary J v) = g ⊗ₜ[ℂ] ((orbitalAnn q Y.r).mkQ v) := by
  rw [← Y.D.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_sum, map_sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_smul, map_smul, map_smul, ordinary_basis, includeGerm, TensorProduct.map_tmul,
    LinearMap.id_apply, Submodule.subtype_apply, TensorProduct.tmul_smul, ← h j hj]

end StableRow

namespace OrbitRows

variable {D : LeviRootRestriction E I K} {Y : StableRow.{u,v,w,x,y,z} q t F N I W}
  {X : D.levis → StableRow.{u,v,w,x,y,z} p s F N K W} (O : OrbitRows.{u,v,w,x,y,z,a,b} D Y X)

/-- The common-denominator identity of `classInduction` as an equality of germs,
for an upper generator in the support of an induced lower generator. -/
private lemma scalar (hN : 0 < N) (i : O.ι) (j : Y.κ)
    (hj : j ∈ (Y.D.repr (induceAt p q O.r O.hr (O.basis i))).support)
    (J : Submodule ℤ (I → ℤ)) :
    germ F I (rationalClassSum F N Y.S Y.n J (Y.b j)) =
      ∑ l : D.levis, (descentD D.aG D.aR D.aM l : ℂ) •
        ∑ J' ∈ D.above l J, germ F I (rationalClassSum F N (D.lower l) D.n J'
          (basisWeight O.ψ (O.τ i)) ∘ torusMap D.M) := by
  rw [O.top.1, O.top.2, sum_congr_weights (O.weight j)]
  let d := fun L => (descentD D.aG D.aR D.aM L : ℂ)
  let f := fun L J' => rationalClassSum F N (D.lower L) D.n J' (basisWeight O.ψ (O.τ i)) ∘
    torusMap D.M
  have he : germ F I (rationalClassSum F N D.T D.n J (basisWeight O.χ (O.ρ j))) =
      germ F I (∑ L ∈ D.levis, d L • ∑ J' ∈ D.above L J, f L J') := by
    apply Germ.coe_eq.mpr
    apply mem_inf_of_left
    filter_upwards [(classInduction E I K D O.χ O.ψ O.c (O.ρ j) (O.τ i)
      (O.orbit i j hj) J F).2 N hN] with a ha
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, f, d,
      Function.comp_apply] using ha
  rw [he, ← Finset.sum_attach D.levis (fun L => d L • ∑ J' ∈ D.above L J, f L J')]
  simp only [map_sum, map_smul]
  rfl

/-- The transported ordinary coefficient of a lower generator. -/
private lemma lower_basis {R} (hR : D.Restricts (F := F) N R) (i : O.ι) (l : D.levis)
    (J' : Submodule ℤ (K → ℤ)) :
    O.transport R l J' ((X l).ordinary J' (O.basis i)) =
      germ F I (rationalClassSum F N (D.lower l) D.n J' (basisWeight O.ψ (O.τ i)) ∘
        torusMap D.M) ⊗ₜ[ℂ] ((orbitalAnn q Y.r).mkQ (induceAt p q O.r O.hr (O.basis i))) := by
  obtain ⟨k, hk, hw⟩ := O.weights i l
  rw [← hk, StableRow.ordinary_basis, transport, TensorProduct.map_tmul, LinearMap.comp_apply,
    Submodule.subtype_apply]
  dsimp only
  rw [(O.lower l).1, (O.lower l).2, sum_congr_weights hw, (hR l).1]
  rfl

/-- The formula of `RowInductionStatement` for one family of restrictions. -/
lemma ordinary_induction (hN : 0 < N) {R} (hR : D.Restricts (F := F) N R)
    (J : Submodule ℤ (I → ℤ)) (γ : geometricAt A p) :
    includeGerm _ _ (Y.ordinary J (induceAt p q O.r O.hr γ)) =
      ∑ l : D.levis, (descentD D.aG D.aR D.aM l : ℂ) •
        ∑ J' ∈ D.above l J, O.transport R l J' ((X l).ordinary J' γ) := by
  have hγ : γ ∈ Submodule.span ℂ (Set.range O.basis) := by rw [O.basis.span_eq]; trivial
  induction hγ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    rw [Y.ordinary_support J _ _ (fun j hj => O.scalar hN i j hj J)]
    simp only [TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', O.lower_basis hR]
  | zero => simp
  | add v w _ _ hv hw => simp only [map_add, hv, hw, Finset.sum_add_distrib, smul_add]
  | smul c v _ hv => simp only [map_smul, hv, Finset.smul_sum, smul_comm c]

end OrbitRows

/-- Induction of the ordinary germ coefficient before applying a test. -/
theorem rowInduction : RowInductionStatement.{u,v,w,x,y,z,a,b} := by
  intro A B p q s t W _ _ F _ _ _ _ _ N hN E _ _ _ I K _ _ D Y X O
  exact ⟨D.exists_restriction hN, fun _ hR => O.ordinary_induction hN hR⟩

end Langlands.Stabilization.Local.Weighted.Expansions
