import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TorsionBoundaryConjugation
import Langlands.Correspondence.Laumon.TorsionCompletionSwanTransport
import Langlands.Correspondence.Laumon.CompletionChoiceConjugation

/-!
# Transport of the torsion Swan conductor between places above a point

This module proves `Langlands.Henniart.Laumon.TorsionCompletionSwanTransportStatement`: for two
completion choices `c` and `c'` at a closed point `z` of a smooth curve over a finite field,
there is a completion datum at the place of `c'` with the torsion Swan conductor of `c.datum`.

* `PointCompletionChoice.exists_conj` gives `τ ∈ Gal(K(X)^sep / K(X))` carrying the valuation
  ring of `c.datum` onto that of `c'.datum`; then `τ` carries the decomposition field at the
  place of `c` onto that at the place of `c'` (`placeDecompositionField_iff_of_valuation`), and
  the transport `c.datum.transport τ` along `τ` is a completion datum at the place of `c'`
  (`integral_of_valuation_le_one_iff`).
* `PlaceCompletionDatum.torsionCompletionSwan_transport`: the transported datum has the same
  torsion Swan conductor, by `torsionBoundarySwan_conj`, since its Galois isomorphism is that of
  `c.datum` followed by conjugation by `τ`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

open Langlands.LocalGalois.SepClosed (closureValuation)

variable {C : Scheme.{u}} [IsIntegral C] {W : C.Opens} [Nonempty W]
  {Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))}
  {W' : C.Opens} [Nonempty W']
  {Q' : Ideal (integralClosure Γ(C, W') (SeparableClosure C.functionField))}

/-- **The torsion Swan conductor of a transported datum.** Transporting a completion datum `D`
at `Q` along `τ ∈ Gal(K(C)^sep / K(C))` to the place `Q'` does not change the value of
`torsionCompletionSwan Λ F` for any field `Λ` and any étale sheaf `F` of `Λ`-modules (a real
number in all cases, with integrand `0` for infinite `Λ` or stalk and integral `0` when not
integrable). For a finite field `Λ` of characteristic different from the residue
characteristic and a finite locally constant `F`, these values are Swan conductors. -/
theorem PlaceCompletionDatum.torsionCompletionSwan_transport {U : C.Opens} [Nonempty U]
    (Λ : Type (u + 1)) [Field Λ] (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (D : PlaceCompletionDatum C W Q) (τ : Gal(SeparableClosure C.functionField/C.functionField))
    (hτ : ∀ x, τ x ∈ placeDecompositionField C W' Q' ↔ x ∈ placeDecompositionField C W Q)
    (hint : ∀ b : integralClosure Γ(C, W') (SeparableClosure C.functionField),
      closureValuation (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ))
          (D.ι (τ.symm b)) ≤ 1 ∧
        (b ∈ Q' ↔ closureValuation (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ))
          (D.ι (τ.symm b)) < 1)) :
    torsionCompletionSwan Λ F (D.transport τ hτ hint) = torsionCompletionSwan Λ F D :=
  torsionBoundarySwan_conj Λ F D.κ D.φ (D.transport τ hτ hint).φ τ fun g x ↦ by
    change τ (D.φ g (τ.symm (τ x))) = τ (D.φ g x)
    rw [AlgEquiv.symm_apply_apply]

set_option synthInstance.maxHeartbeats 400000 in
/-- **Transport of the torsion Swan conductor between places above a point.** For completion
choices `c` and `c'` at a closed point `z` of a smooth curve over a finite field, the transport
of `c.datum` along an element of `Gal(K(X)^sep / K(X))` carrying the valuation ring of `c.datum`
onto that of `c'.datum` is a completion datum `D` at the place of `c'`, chosen before `U`, `Λ`
and `F`, with `torsionCompletionSwan Λ F D = torsionCompletionSwan Λ F c.datum` for every
nonempty open `U`, field `Λ` and étale sheaf `F` of `Λ`-modules on `U`. -/
theorem torsionCompletionSwanTransport : TorsionCompletionSwanTransportStatement.{u} := by
  intro k _ _ X _ _ _ _ _ z c c'
  have := isDedekindDomain_of_isAffineOpen_of_smooth X.hom c.isAffineOpen
  have hz : IsClosed {(z : X.left)} :=
    (Set.ext_iff.mp (X.hom.finitePoints_eq_closedPoints) z.1).mp z.2
  obtain ⟨τ, hτ⟩ := c.exists_conj c'
    (primeIdealOf_ne_bot_of_isClosed X.hom c.isAffineOpen ⟨z, c.mem⟩ hz)
  exact ⟨c.datum.transport τ (placeDecompositionField_iff_of_valuation c.datum c'.datum τ hτ)
      (integral_of_valuation_le_one_iff c.datum c'.datum τ hτ),
    fun U _ Λ _ F ↦ c.datum.torsionCompletionSwan_transport Λ F τ _ _⟩

end Langlands.Henniart.Laumon
