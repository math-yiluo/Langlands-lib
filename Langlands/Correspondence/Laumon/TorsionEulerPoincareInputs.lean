import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TorsionCompactCohomologyFinite

/-!
# The finite-coefficient Grothendieck–Ogg–Shafarevich formula from its local and global inputs

`TorsionEulerPoincareStatement` (Raynaud 1965, §3, Théorème 1) has four clauses: finiteness and
boundedness of the groups `H^i_c(U_k̄, F)`, the existence of completion choices at the closed
points outside `U` together with the independence of the torsion Swan conductor of the choice,
and the Euler characteristic formula. The first two clauses are proved in
`TorsionCompactCohomologyFinite`. This module states the other two as separate propositions,
not proved here:

* `TorsionCompletionSwanIndependenceStatement`: at every closed point of a smooth curve over a
  finite field there is a completion choice, and `torsionCompletionSwan` does not depend on it;
* `TorsionEulerPoincareFormulaStatement`: the formula
  `χ_c(U_k̄, F) = rank(F) · χ_c(U_k̄, Λ) - Σ_{z ∉ U} deg(z) · sw_z(F)`, the compact-support form
  over a finite field of Raynaud 1965, §3, Théorème 1, p. 133.

`torsionEulerPoincareStatement_of_inputs` derives `TorsionEulerPoincareStatement` from them.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

set_option synthInstance.maxHeartbeats 400000 in
/-- **Completion choices exist and do not change the torsion Swan conductor.** Let `X` be a
smooth curve over a finite field `k`. At every closed point `z` of `X` there is a
`PointCompletionChoice`: an affine open `W ∋ z`, a maximal ideal `Q` of the integral closure of
`Γ(X, W)` in `K(X)^sep` above `z`, and a completion datum at `Q`. For every nonempty open
`U ⊆ X`, every field `Λ` and every étale sheaf `F` of `Λ`-modules on `U`, the value
`torsionCompletionSwan Λ F c.datum` is the same for all such choices `c`.

That value is the integral over `v > 0` of `log_{|Λ|} (|M| / |M^{G^v}|)`, written with
`Nat.card` and `Real.logb`, where `M` is the local Galois module of `F` at `Q` and `G^v` is the
upper ramification group of the completion. `Nat.card` of an infinite type is `0` and
`Real.logb` is `0` when its base or argument is `0`, so the integrand vanishes when `Λ` or `M`
is infinite. When both are finite the integrand is `dim_Λ (M / M^{G^v})`; if moreover the
characteristic of `Λ` differs from that of `k`, the value is the Swan conductor of Raynaud 1965,
§1, p. 130 and §2, p. 131 (by Serre, *Local Fields*, VI §2 and IV §3). -/
def TorsionCompletionSwanIndependenceStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [QuasiCompact X.hom] [IsIntegral X.left] (z : X.left.finitePoints),
    Nonempty (PointCompletionChoice X.left z) ∧
      ∀ (U : X.left.Opens) [Nonempty U] (Λ : Type (u + 1)) [Field Λ]
        (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
        (c c' : PointCompletionChoice X.left z),
        torsionCompletionSwan Λ F c.datum = torsionCompletionSwan Λ F c'.datum

set_option synthInstance.maxHeartbeats 400000 in
/-- **The Grothendieck–Ogg–Shafarevich formula with finite coefficients, in compact-support
form over a finite field** (Raynaud 1965, §3, Théorème 1, p. 133, proved in §4,
pp. 133–137). Let `X` be a proper smooth integral curve over a finite field `k`, `U ⊆ X` a
nonempty open, `Λ` a finite field of characteristic different from that of `k`, and `F` a finite
locally constant étale sheaf of `Λ`-modules on `U`. Then
`χ_c(U_k̄, F) = rank(F) · χ_c(U_k̄, Λ) - Σ_{z ∉ U} deg(z) · sw_z(F)`, the sum over the closed
points of `X` outside `U`. Raynaud works over an algebraically closed field: this is his
formula (2) applied to the extension by zero of `F` on each connected component of `X_k̄`,
minus `rank(F)` times the same formula for the constant sheaf `Λ`, where a closed point `z`
counts `deg(z)` times because it splits into `deg(z)` geometric points with the same Swan
conductor. This is the last clause of `TorsionEulerPoincareStatement`. -/
def TorsionEulerPoincareFormulaStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [IsIntegral X.left]
    (U : X.left.Opens) [Nonempty U] (Λ : Type (u + 1)) [Field Λ] [Finite Λ],
    ringChar Λ ≠ ringChar k →
    ∀ (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
      [Scheme.IsFiniteLocallyConstantSheaf F],
      (torsionCompactEulerCharacteristic Λ (openOver X U).hom F : ℝ) =
        (torsionGenericRank Λ U F : ℝ) *
            torsionCompactEulerCharacteristic Λ (openOver X U).hom (constantTorsionSheaf Λ U) -
          ∑ᶠ (z : X.left.finitePoints) (_ : z.1 ∉ U),
            (X.hom.degreeOver z.1 : ℝ) * torsionPointSwan Λ U F z

/-- Under `TorsionCompletionSwanIndependenceStatement`, the Swan conductor `torsionPointSwan`
at a closed point `z` is the one computed with any completion choice at `z`. -/
theorem torsionPointSwan_eq_torsionCompletionSwan
    (h : TorsionCompletionSwanIndependenceStatement.{u})
    (k : Type u) [Field k] [Fintype k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [QuasiCompact X.hom] [IsIntegral X.left] (U : X.left.Opens) [Nonempty U]
    (Λ : Type (u + 1)) [Field Λ] (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (z : X.left.finitePoints) (c : PointCompletionChoice X.left z) :
    torsionPointSwan Λ U F z = torsionCompletionSwan Λ F c.datum := by
  obtain ⟨hne, hind⟩ := h k X z
  unfold torsionPointSwan
  split
  · exact hind U Λ F _ c
  · exact absurd hne ‹_›

set_option synthInstance.maxHeartbeats 400000 in
/-- `TorsionEulerPoincareStatement` from `TorsionCompletionSwanIndependenceStatement` and
`TorsionEulerPoincareFormulaStatement`. The finiteness clauses are
`finiteDimensional_torsionCompactCohomology` and
`finite_support_finrank_torsionCompactCohomology`. -/
theorem torsionEulerPoincareStatement_of_inputs
    (hswan : TorsionCompletionSwanIndependenceStatement.{u})
    (hformula : TorsionEulerPoincareFormulaStatement.{u}) :
    TorsionEulerPoincareStatement.{u} := by
  intro k _ _ X _ _ _ U _ Λ _ _ hΛ F _
  have : Scheme.IsConstructibleSheaf F :=
    Scheme.IsFiniteLocallyConstantSheaf.isConstructibleSheaf ‹_›
  refine ⟨finiteDimensional_torsionCompactCohomology Λ _ hΛ F,
    finite_support_finrank_torsionCompactCohomology Λ _ hΛ F, fun z _ ↦ ?_,
    hformula k X U Λ hΛ F⟩
  exact ⟨(hswan k X z).1, torsionPointSwan_eq_torsionCompletionSwan hswan k X U Λ F z⟩

/-- The two inputs of `torsionEulerPoincareStatement_of_inputs` together:
`TorsionCompletionSwanIndependenceStatement` and `TorsionEulerPoincareFormulaStatement`. -/
def TorsionEulerPoincareInputStatement : Prop :=
  TorsionCompletionSwanIndependenceStatement.{u} ∧ TorsionEulerPoincareFormulaStatement.{u}

/-- `TorsionEulerPoincareStatement` from `TorsionEulerPoincareInputStatement`. -/
theorem torsionEulerPoincareStatement_of_inputStatement
    (h : TorsionEulerPoincareInputStatement.{u}) : TorsionEulerPoincareStatement.{u} :=
  torsionEulerPoincareStatement_of_inputs h.1 h.2

end Langlands.Henniart.Laumon
