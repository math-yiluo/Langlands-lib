import Langlands.Endoscopy.EllipticSL2.QuadraticDeterminantSums
import Langlands.Stabilization.Elliptic.SL2.OrbitalProof
import Langlands.Stabilization.Elliptic.SL2.MatchingProof
import Langlands.Stabilization.Elliptic.AdelicTorusDualityProof

/-! # Determinant sums on the adelic elliptic trace fibres of SL₂ -/

noncomputable section
open Langlands.Global Langlands.Stabilization.Elliptic Langlands.Stabilization.Elliptic.SL2
open scoped CategoryTheory.MonObj QuadraticAlgebra

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {p : ∀ E : Quadratics K, Presentation E}
  {T : TraceIndex p} {dg : AdelicVolume K (group K)}

local instance : _root_.AlgebraicGeometry.IsAffine (group K).X.left :=
  GroupScheme.SpecialLinear.isAffine_groupScheme (Fin 2) (CommRingCat.of K)

local instance (E : Quadratics K) : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩

/-- Transport the unique labelling to the trace fibre used by the orbital measures. -/
def fibre (T : TraceIndex p) (E : Quadratics K) (z : RegularPoints (p E).d) :
    AdelicClasses K (group K) (T.cl (T.tr ⟨E,z⟩)) ≃ IdeleLabels (p E).d :=
  (T.atPoint E z).trans (Classical.choice (labels_nonempty adelicTrace z.val z.property)).adelic

theorem fibre_eq (T : TraceIndex p) (E : Quadratics K) (z : RegularPoints (p E).d)
    (L : Labels z.val) : fibre T E z = (T.atPoint E z).trans L.adelic := by
  unfold fibre
  rw [(labels_subsingleton z.val).allEq (Classical.choice (labels_nonempty adelicTrace z.val z.property)) L]

variable (M : OrbitalData T dg) (f : AdelicGroupPoints K (group K) → ℂ)
  (h : TorusFunctions p)

def total (twist : Bool) (E : Quadratics K) (z : RegularPoints (p E).d) : ℂ :=
  ∑' a, weight twist (fibre T E z a) * M.value f (T.tr ⟨E,z⟩) a

theorem total_false (E : Quadratics K) (z : RegularPoints (p E).d) :
    total M f false E z = M.stable f (T.tr ⟨E,z⟩) := by
  simp [total, weight, OrbitalData.stable]

set_option maxHeartbeats 600000 in
theorem matchesTori_iff : M.MatchesTori f h ↔
    ∀ (E : Quadratics K) (z : RegularPoints (p E).d), torusValue h E z = total M f true E z := by
  constructor
  · intro hm E z
    exact hm E z (Classical.choice (labels_nonempty adelicTrace z.val z.property))
  · intro hm E z L
    refine (hm E z).trans (tsum_congr fun a => ?_)
    exact congrArg (fun q => Langlands.Stabilization.Elliptic.SL2.sign (p E).d q *
      M.value f (T.tr ⟨E,z⟩) a) (DFunLike.congr_fun (fibre_eq T E z L) a)

theorem matchesByObstruction_iff (r : Representatives T) (χ : Characters r)
    (hχ : IsObstructionFamily r χ) (f₀ : AdelicGroupPoints K (group K) → ℂ) :
    MatchesByObstruction r χ M f f₀ h ↔
      (∀ (E : Quadratics K) (z : RegularPoints (p E).d), total M f₀ false E z = total M f false E z) ∧
      ∀ (E : Quadratics K) (z : RegularPoints (p E).d), torusValue h E z = total M f true E z := by
  rw [((matching globalTorusTateNakayama K p T).2 r).2.2 χ hχ |>.2 dg M f f₀ h,
    matchesTori_iff]
  simp only [total_false]
  refine and_congr ?_ Iff.rfl
  constructor
  · exact fun hs E z => hs (T.tr ⟨E,z⟩)
  · intro hs t
    have ht := hs (T.above t).val.1 (T.above t).val.2
    rwa [show T.tr ⟨(T.above t).val.1, (T.above t).val.2⟩ = t from (T.above t).property] at ht

theorem value_finite (hf : HasCompactSupport f) (t : EllipticTrace K) :
    (Function.support (M.value f t)).Finite := by
  have hs := M.value_support_finite strongIndex regularOrbitFiniteness f hf
  exact hs.preimage (f := Sigma.mk t) sigma_mk_injective.injOn

variable (E : Quadratics K) (z : RegularPoints (p E).d) {A : Type*} [Fintype A]
  (P : Selection (p E).d A)

/-- Orbital integral in the complementary and two-class coordinates. -/
def entry (x : P.away) (b : A → Bool) : ℂ :=
  M.value f (T.tr ⟨E,z⟩) ((fibre T E z).symm (P.assemble (x,b)))

theorem total_expansion (hf : HasCompactSupport f) (twist : Bool)
    {J : P.away → Type*} [∀ x, Fintype (J x)] (c : ∀ x, J x → ℂ) (w : ∀ x, J x → A → Bool → ℂ)
    (hw : ∀ x b, entry M f E z P x b = ∑ j, c x j * ∏ i, w x j i (b i)) :
    total M f twist E z = ∑' x : P.away,
      weight twist x.val * ∑ j, c x j * ∏ i, pair twist (w x j i) :=
  P.tsum_expansion twist (fibre T E z) _ (value_finite M f hf _) c w hw

theorem total_tensor (hf : HasCompactSupport f) (twist : Bool)
    (c : P.away → ℂ) (w : A → Bool → ℂ)
    (hw : ∀ x b, entry M f E z P x b = c x * ∏ i, w i (b i)) :
    total M f twist E z = (∑' x : P.away, weight twist x.val * c x) * ∏ i, pair twist (w i) :=
  P.tsum_tensor twist (fibre T E z) _ (value_finite M f hf _) c w hw

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
