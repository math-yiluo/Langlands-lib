import Langlands.Stabilization.Local.Weighted.Expansions.SigmaInduction
import Langlands.Stabilization.Local.Weighted.Expansions.RowInductionProof
import Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicLawsProof
import Langlands.Stabilization.Local.Weighted.IndividualDescentProof

/-! # Isolating the stable summand of ordinary induction

Proof of `SigmaInductionStatement`, after Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, II.3.11 (p. 299), whose proof follows
that of II.1.14(ii) (pp. 234–239). The ordinary row is the full weighted sum
of the identity entry and the projected smaller entries. Ordinary induction
for the rows and the regrouping of the descent diagram compare the two full
weighted sums; the nonidentity terms cancel by hypothesis. -/

open Classical Filter Langlands.Endoscopy.Weighted.LogGerm
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z a b h

variable {A B : Tests.{u,v}} {p : Filter A.Index} {q : Filter B.Index}
  {s : A.Index → A.Index →₀ ℂ} {t : B.Index → B.Index →₀ ℂ}
  {W : Type w} [Group W] [TopologicalSpace W]
  {F : Type y} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {N : ℕ}
  {E : Type a} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {I K : Type} [Fintype I] [Fintype K]

namespace StableRow

variable (Y : StableRow.{u,v,w,x,y,z} q t F N I W)

/-- The entries of a stable row, weighted by `1` at the identity and by the
endoscopic factor with relative Levi index one elsewhere, add up to the
ordinary row of the underlying geometric input. -/
lemma sum_entry (J : Submodule ℤ (I → ℤ)) (δ : stableFibre q t) :
    ∑ i, endoscopicFactor (Y.elliptic i) 1 (Y.index i) • Y.entry J δ i =
      Y.ordinary J (forgetStable q t δ) := by
  rw [Fintype.sum_option]
  change endoscopicFactor True 1 1 • Y.sigma J δ + _ = Y.rho J δ
  rw [← rhoIdentityJ_eq, rhoIdentityJ, LinearMap.add_apply, LinearMap.sum_apply]
  simp only [endoscopicFactor, ite_true, Nat.cast_one, div_one, one_smul, LinearMap.smul_apply,
    entry, elliptic, index]

end StableRow

namespace SigmaDiagram

variable {D : LeviRootRestriction E I K} {Y : StableRow.{u,v,w,x,y,z} q t F N I W}
  {X : D.levis → StableRow.{u,v,w,x,y,z} p s F N K W} {H : Type h} [CommGroup H]
  (C : SigmaDiagram D Y X H) (O : OrbitRows.{u,v,w,x,y,z,a,b} D Y X)

/-- In each lower row, the weighted sum over parameters of the transported
entries is the transported ordinary row. -/
lemma lower_entry (R : D.levis → Germ (atOne F K) ℂ →ₗ[ℂ] Germ (atOne F I) ℂ)
    (J : Submodule ℤ (I → ℤ)) (δ : stableFibre p s) (l : D.levis) :
    C.lower C.r l (fun i => ∑ J' ∈ D.above l J, O.transport R l J' ((X l).entry J' δ i)) =
      ∑ J' ∈ D.above l J, O.transport R l J' ((X l).ordinary J' (forgetStable p s δ)) := by
  simp only [LeviProjection.lower, C.identity.2.1, (C.matchesLower l _).1,
    (C.matchesLower l _).2, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J' _ => ?_
  rw [← StableRow.sum_entry, map_sum]
  simp only [map_smul]

/-- The weighted sum of the upper entries, in the full germ space, is the
included ordinary row. -/
lemma upper_entry (J : Submodule ℤ (I → ℤ)) (δ' : stableFibre q t) :
    ∑ i, endoscopicFactor (C.ambientElliptic i) C.m (C.ambientIndex i) •
      includeGerm _ _ (Y.entry J δ' i) =
        includeGerm _ _ (Y.ordinary J (forgetStable q t δ')) := by
  rw [← Y.sum_entry, map_sum]
  simp only [C.identity.1, (C.matchesTop _).1, (C.matchesTop _).2, map_smul]

end SigmaDiagram

/-- The ordinary identity and the smaller stable identities determine
stable induction for the identity parameter. -/
theorem sigmaInduction : SigmaInductionStatement.{u,v,w,x,y,z,a,b,h} := by
  intro A B p q s t W _ _ F _ _ _ _ _ N hN E _ _ _ I K _ _ D Y X O H _ C R hR J δ δ' he lower ih
  let upper := fun i => includeGerm _ _ (Y.entry J δ' i)
  have hn : C.ambientElliptic none := (C.matchesTop none).1.mpr trivial
  have hp : ∀ l, C.leviElliptic l (C.project l none) := by
    intro l
    rw [C.identity.2.2 l]
    exact (C.matchesLower l none).1.mpr trivial
  have hs : ∀ i, i ≠ none → C.ambientElliptic i → upper i = C.terms lower i := by
    rintro (_ | i) hi he'
    · exact (hi rfl).elim
    · exact ih i ((C.matchesTop (some i)).1.mp he')
  have eq := (C.identity_term lower upper none hn C.identity.1 (C.matchesTop none).2 hp hs).mp
  simp only [C.identity.2.2] at eq
  apply eq
  rw [C.sum_terms, C.upper_entry J δ', he,
    (rowInduction A B p q s t W F N hN E I K D Y X O).2 R hR J (forgetStable p s δ)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [C.spaces.1, C.spaces.2.1, C.spaces.2.2.1, C.spaces.2.2.2 l, C.lower_entry O R J δ l]

end Langlands.Stabilization.Local.Weighted.Expansions
