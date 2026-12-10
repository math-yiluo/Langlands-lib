import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive
import Langlands.Representation.Archimedean.CoverOppositeCoordinates

/-!
# The trace and determinant of the split component on the nilradical

For a parabolic pair `P` of a linear real reductive group, the restricted root spaces `𝔤_α`
are simultaneous eigenspaces of the commuting operators `ad H`, `H ∈ 𝔞`. They are therefore
independent (`iSupIndep_rootSpace`), only finitely many are nonzero, and the positive roots form
a finite set (`positiveRoots_finite`). The nilradical `𝔫` is the internal direct sum of the
positive root spaces (`isInternal_nilradical`). Since `ad X` acts on `𝔤_α` by `α(X)` and
conjugation by `exp X` by `e^{α(X)}`, this gives

* `trace_nilradicalAd`: `Tr(ad X | 𝔫) = 2 ρ(X)`;
* `det_unitConjugation_nilradical`: `det(Ad(exp X) | 𝔫) = e^{2 ρ(X)}`

for `X ∈ 𝔞`, with `ρ = ½ ∑_{α > 0} (dim 𝔤_α) α` (Knapp 1986, Ch. VII, printed p. 168).
-/

set_option autoImplicit false

noncomputable section

open Langlands.LinearLieGroup

universe u v

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- The operator `ad H = H · - · H` of `𝔸` for `H ∈ 𝔞`. -/
def splitBracket (H : P.splitPart) : Module.End ℝ 𝔸 :=
  LinearMap.mulLeft ℝ (H : 𝔸) - LinearMap.mulRight ℝ (H : 𝔸)

theorem splitBracket_apply (H : P.splitPart) (Y : 𝔸) : P.splitBracket H Y = (H : 𝔸) * Y - Y * H :=
  rfl

theorem commute_splitBracket (H H' : P.splitPart) : Commute (P.splitBracket H) (P.splitBracket H') := by
  have hc : (H : 𝔸) * H' = H' * H := P.commute _ H.2 _ H'.2
  refine LinearMap.ext fun Y => ?_
  have e1 : (H : 𝔸) * (H' * Y) = H' * (H * Y) := by rw [← mul_assoc, hc, mul_assoc]
  simp only [Module.End.mul_apply, splitBracket_apply, mul_sub, sub_mul, mul_assoc]
  rw [e1, ← hc]
  abel

/-- The positive root space `𝔤_α` as a subspace of `𝔫`. -/
def positiveRootSpace (α : P.positiveRoots) : Submodule ℝ P.nilradical :=
  (P.rootSpace α).comap P.nilradical.subtype

open Classical in
/-- **`𝔫` is the internal direct sum of the positive root spaces.** -/
theorem isInternal_nilradical : DirectSum.IsInternal P.positiveRootSpace :=
  DirectSum.isInternal_biSup_submodule_of_iSupIndep _
    ((iSupIndep_rootSpace P).comp Subtype.val_injective)

theorem rootSpace_le_nilradical {α : Module.Dual ℝ P.splitPart} (hα : α ∈ P.positiveRoots) :
    P.rootSpace α ≤ P.nilradical :=
  le_biSup P.rootSpace hα

theorem splitBracket_mem_nilradical (X : P.splitPart) {Y : 𝔸} (hY : Y ∈ P.nilradical) :
    P.splitBracket X Y ∈ P.nilradical := by
  have h : P.nilradical ≤ P.nilradical.comap (P.splitBracket X) := by
    refine iSup₂_le fun α hα Z hZ => ?_
    rw [Submodule.mem_comap, splitBracket_apply, (P.mem_rootSpace.mp hZ).2 X]
    exact P.nilradical.smul_mem _ (P.rootSpace_le_nilradical hα hZ)
  exact h hY

/-- `ad X` restricted to the nilradical, for `X ∈ 𝔞`. -/
def nilradicalSplitAd (X : P.splitPart) : Module.End ℝ P.nilradical :=
  (P.splitBracket X).restrict fun _ hY => P.splitBracket_mem_nilradical X hY

theorem coe_nilradicalSplitAd (X : P.splitPart) (Y : P.nilradical) :
    (P.nilradicalSplitAd X Y : 𝔸) = (X : 𝔸) * Y - Y * X :=
  rfl

/-! ### The collected root basis of `𝔫` -/

section Basis

open Classical in
/-- A basis of `𝔫` collected from bases of the positive root spaces. -/
def nilradicalRootBasis :
    Module.Basis (Σ α : P.positiveRoots, Fin (Module.finrank ℝ (P.positiveRootSpace α))) ℝ
      P.nilradical :=
  P.isInternal_nilradical.collectedBasis fun α => Module.finBasis ℝ (P.positiveRootSpace α)

open Classical in
theorem nilradicalRootBasis_mem
    (σ : Σ α : P.positiveRoots, Fin (Module.finrank ℝ (P.positiveRootSpace α))) :
    (P.nilradicalRootBasis σ : 𝔸) ∈ P.rootSpace σ.1 :=
  P.isInternal_nilradical.collectedBasis_mem _ σ

theorem finrank_rootSpace_comap (α : P.positiveRoots) :
    Module.finrank ℝ (P.positiveRootSpace α) = Module.finrank ℝ (P.rootSpace α) :=
  (Submodule.comapSubtypeEquivOfLe (P.rootSpace_le_nilradical α.2)).finrank_eq

theorem two_mul_rho_apply [Fintype P.positiveRoots] (X : P.splitPart) :
    2 * P.rho X = ∑ σ : Σ α : P.positiveRoots, Fin (Module.finrank ℝ (P.positiveRootSpace α)),
      (σ.1 : Module.Dual ℝ P.splitPart) X := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    finrank_rootSpace_comap]
  rw [rho, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  ring

private theorem toMatrix_eq_diagonal {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (f : Module.End ℝ V) (c : ι → ℝ)
    (hf : ∀ i, f (b i) = c i • b i) : LinearMap.toMatrix b b f = Matrix.diagonal c := by
  ext i k
  by_cases h : i = k
  · subst k
    simp [LinearMap.toMatrix_apply, hf]
  · simp [LinearMap.toMatrix_apply, hf, h]

end Basis

/-- **`Tr(ad X | 𝔫) = 2 ρ(X)`** for `X ∈ 𝔞`. -/
theorem trace_nilradicalAd (X : P.splitPart) :
    LinearMap.trace ℝ P.nilradical (P.nilradicalSplitAd X) = 2 * P.rho X := by
  classical
  let := P.positiveRoots_finite.fintype
  let b := P.nilradicalRootBasis
  have hb : ∀ σ, P.nilradicalSplitAd X (b σ) = (σ.1 : Module.Dual ℝ P.splitPart) X • b σ := by
    intro σ
    apply Subtype.ext
    rw [coe_nilradicalSplitAd]
    exact (P.mem_rootSpace.mp (P.nilradicalRootBasis_mem σ)).2 X
  rw [LinearMap.trace_eq_matrix_trace ℝ b, toMatrix_eq_diagonal b _ _ hb, Matrix.trace_diagonal,
    two_mul_rho_apply]

/-- **`det(Ad(exp X) | 𝔫) = e^{2 ρ(X)}`** for `X ∈ 𝔞`: an endomorphism `T` of a subspace `V = 𝔫`
of `𝔸` acting by conjugation by `exp X` has determinant `e^{2ρ(X)}`. -/
theorem det_unitConjugation_nilradical (X : P.splitPart) {V : Submodule ℝ 𝔸}
    (hV : V = P.nilradical) (T : Module.End ℝ V)
    (hT : ∀ Y : V, (T Y : 𝔸) = unitConjugation (expUnit 𝔸 (X : 𝔸)) Y) :
    LinearMap.det T = Real.exp (2 * P.rho X) := by
  classical
  subst hV
  let := P.positiveRoots_finite.fintype
  let b := P.nilradicalRootBasis
  have hb : ∀ σ, T (b σ) = Real.exp ((σ.1 : Module.Dual ℝ P.splitPart) X) • b σ := by
    intro σ
    apply Subtype.ext
    rw [hT, Submodule.coe_smul]
    have h := (P.mem_rootSpace.mp (P.nilradicalRootBasis_mem σ)).2 X
    simpa only [one_smul, one_mul] using unitConjugation_expUnit_of_commutator h 1
  rw [← LinearMap.det_toMatrix b, toMatrix_eq_diagonal b _ _ hb, Matrix.det_diagonal,
    ← Real.exp_sum, two_mul_rho_apply]

end Langlands.RealReductive.ParabolicPair
