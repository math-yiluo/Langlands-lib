import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TorsionEulerPoincareInputs
import Langlands.Correspondence.Laumon.LocalTermsInputs
import Langlands.Correspondence.Laumon.PlaceCompletionDatumComparison
import WeilConjectures.AlgebraicGeometry.CurveCoverBase
import WeilConjectures.AlgebraicGeometry.Curve.ClosedPoint
import WeilConjectures.PointCount

/-!
# Independence of the torsion Swan conductor from the completion choice

`TorsionCompletionSwanIndependenceStatement` asks, at each closed point `z` of a smooth curve
over a finite field, for a `PointCompletionChoice` and for the equality of
`torsionCompletionSwan` for any two such choices `c` and `c'`. The choices may differ in the
affine neighbourhood `W`, in the place `Q` above `z` and in the completion datum at `Q`.

This module separates the comparison at a fixed place from the comparison across places.

* `TorsionCompletionSwanTransportStatement` (stated, not proved here): for two choices `c` and
  `c'` at `z` there is a completion datum at the place `(c'.W, c'.Q)` of `c'` with the same
  torsion Swan conductor as `c.datum`. Mathematically, this is the transport of the datum of `c`
  along an element of `Gal(K(X)^sep / K(X))` carrying the place of `c` to the place of `c'`,
  since the places above `z` are conjugate.
* At a fixed place, `torsionCompletionSwan_eq_of_datum` (in `PlaceCompletionDatumComparison`)
  shows that any two completion data give the same value. Its hypotheses hold at the place of a
  choice: `Γ(X, W)` is a Dedekind domain (`isDedekindDomain_of_isAffineOpen_of_smooth`) and the
  prime of `z` in `Γ(X, W)` is nonzero (`PointCompletionChoice.exists_ne_zero_mem`).

`torsionCompletionSwanIndependenceStatement_of_transport` combines the two with the existence of
completion choices. `torsionCompletionSwanIndependenceStatement_of_existence_of_transport` takes
that existence from `PointCompletionChoiceExistenceStatement` (in `LocalTermsInputs`), whose
auxiliary prime `ℓ ≠ char k` is chosen by `nonempty_pointCompletionChoice_of_existence`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

section Curve

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The ring of sections over a nonempty affine open of an integral scheme smooth of relative
dimension one over a field is a Dedekind domain. -/
theorem isDedekindDomain_of_isAffineOpen_of_smooth [SmoothOfRelativeDimension 1 f]
    [IsIntegral X] {W : X.Opens} (hW : IsAffineOpen W) [Nonempty W] :
    IsDedekindDomain Γ(X, W) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hdimX : topologicalKrullDim X ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension f 1
  refine isDedekindDomain_of_isAffineOpen_of_isIntegrallyClosed_stalk hW
    (isIntegrallyClosed_stalk_of_smooth f hdimX) ?_
  rw [← hW.topologicalKrullDim_eq]
  exact (topologicalKrullDim_subspace_le _ _).trans hdimX

/-- On an integral scheme smooth of relative dimension one over a field, the prime ideal of a
closed point `x` in the ring of sections of an affine open containing it is nonzero: its height
is the dimension `1` of the local ring at `x`. -/
theorem primeIdealOf_ne_bot_of_isClosed [SmoothOfRelativeDimension 1 f] [IsIntegral X]
    {W : X.Opens} (hW : IsAffineOpen W) [Nonempty W] (x : W) (hx : IsClosed {(x : X)}) :
    (hW.primeIdealOf x).asIdeal ≠ ⊥ := by
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  have := hW.isLocalization_stalk x
  have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height (hW.primeIdealOf x).asIdeal
    (X.presheaf.stalk x)
  rw [ringKrullDim_stalk_eq_one_of_smoothOfRelativeDimension_one f hx] at h1
  refine Ideal.ne_bot_of_height_eq_one ?_
  exact_mod_cast h1.symm

end Curve

set_option synthInstance.maxHeartbeats 400000 in
/-- At a closed point `z` of a smooth curve over a finite field, the place `c.Q` of a completion
choice `c` contains the image of a nonzero element of `Γ(X, c.W)`: the prime of `z` in
`Γ(X, c.W)` is nonzero, and `c.Q` lies above it. -/
theorem PointCompletionChoice.exists_ne_zero_mem {k : Type u} [Field k] [Finite k]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsIntegral X.left] (z : X.left.finitePoints) (c : PointCompletionChoice X.left z) :
    ∃ r : Γ(X.left, c.W), r ≠ 0 ∧
      algebraMap Γ(X.left, c.W)
        (integralClosure Γ(X.left, c.W) (SeparableClosure X.left.functionField)) r ∈ c.Q := by
  have hz : IsClosed {(z : X.left)} :=
    (Set.ext_iff.mp (X.hom.finitePoints_eq_closedPoints) z.1).mp z.2
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (primeIdealOf_ne_bot_of_isClosed X.hom c.isAffineOpen ⟨z, c.mem⟩ hz)
  refine ⟨r, hr0, ?_⟩
  rw [← Ideal.mem_comap, c.comap_eq]
  exact hr

set_option synthInstance.maxHeartbeats 400000 in
/-- **Transport of the torsion Swan conductor between places above a point.** Let `X` be a
smooth curve over a finite field `k` and `z` a closed point of `X`. For two completion choices
`c` and `c'` at `z`, there is a completion datum `D` at the place `c'.Q` (for the affine
neighbourhood `c'.W`) such that, for every nonempty open `U ⊆ X`, every field `Λ` and every étale
sheaf `F` of `Λ`-modules on `U`, `torsionCompletionSwan Λ F D = torsionCompletionSwan Λ F c.datum`.

The places above `z` of the integral closures of `Γ(X, c.W)` and `Γ(X, c'.W)` in `K(X)^sep` are
the centres of the valuations of `K(X)^sep` extending the valuation of `K(X)` at `z`, and these
valuations are permuted transitively by `Gal(K(X)^sep / K(X))` (Serre, *Local Fields*, I §7,
Proposition 19, p. 20, passing to the limit over finite Galois subextensions). Transporting
`c.datum` along an element `τ` that carries the place of `c` to the place of `c'` gives `D`. The
local Galois modules of `F` at the two places are identified by `τ`, compatibly with conjugation
by `τ` on the decomposition groups, so the fixed points of the images of the upper ramification
groups correspond and the two integrals agree. -/
def TorsionCompletionSwanTransportStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [QuasiCompact X.hom] [IsIntegral X.left] (z : X.left.finitePoints)
    (c c' : PointCompletionChoice X.left z),
    ∃ D : PlaceCompletionDatum X.left c'.W c'.Q,
      ∀ (U : X.left.Opens) [Nonempty U] (Λ : Type (u + 1)) [Field Λ]
        (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)),
        torsionCompletionSwan Λ F D = torsionCompletionSwan Λ F c.datum

set_option synthInstance.maxHeartbeats 400000 in
/-- At a closed point of a smooth curve over a finite field, two completion data at the place of
a completion choice give the same torsion Swan conductor: `torsionCompletionSwan_eq_of_datum`,
whose hypotheses `isDedekindDomain_of_isAffineOpen_of_smooth`,
`functionField_isFractionRing_of_isAffineOpen` and `PointCompletionChoice.exists_ne_zero_mem`
supply. -/
theorem PointCompletionChoice.torsionCompletionSwan_eq {k : Type u} [Field k] [Finite k]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsIntegral X.left] (z : X.left.finitePoints) (c : PointCompletionChoice X.left z)
    (D : PlaceCompletionDatum X.left c.W c.Q) {U : X.left.Opens} [Nonempty U]
    (Λ : Type (u + 1)) [Field Λ] (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)) :
    torsionCompletionSwan Λ F D = torsionCompletionSwan Λ F c.datum := by
  have := isDedekindDomain_of_isAffineOpen_of_smooth X.hom c.isAffineOpen
  have := functionField_isFractionRing_of_isAffineOpen X.left c.W c.isAffineOpen
  have : c.Q.IsPrime := c.isMaximal.isPrime
  obtain ⟨r, hr, hrQ⟩ := c.exists_ne_zero_mem X z
  exact torsionCompletionSwan_eq_of_datum Λ F D c.datum hr hrQ

set_option synthInstance.maxHeartbeats 400000 in
/-- `TorsionCompletionSwanIndependenceStatement` from the existence of completion choices at
the closed points of smooth curves over finite fields and
`TorsionCompletionSwanTransportStatement`: for choices `c` and `c'`, the datum at the place of
`c'` given by the transport has the Swan conductor of `c.datum`, and by
`PointCompletionChoice.torsionCompletionSwan_eq` also that of `c'.datum`. -/
theorem torsionCompletionSwanIndependenceStatement_of_transport
    (hex : ∀ (k : Type u) [Field k] [Fintype k] (X : Over (Spec (.of k)))
      [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
      [QuasiCompact X.hom] [IsIntegral X.left] (z : X.left.finitePoints),
      Nonempty (PointCompletionChoice X.left z))
    (htr : TorsionCompletionSwanTransportStatement.{u}) :
    TorsionCompletionSwanIndependenceStatement.{u} := by
  intro k _ _ X _ _ _ _ _ z
  refine ⟨hex k X z, fun U _ Λ _ F c c' ↦ ?_⟩
  obtain ⟨D, hD⟩ := htr k X z c c'
  rw [← hD U Λ F]
  exact c'.torsionCompletionSwan_eq X z D Λ F

set_option synthInstance.maxHeartbeats 400000 in
/-- `PointCompletionChoiceExistenceStatement` gives a completion choice at every closed point of
a smooth curve over a finite field. That statement carries an auxiliary prime `ℓ` different from
the characteristic of `k`, which plays no role in completion choices; take `ℓ = 3` if the
characteristic is `2`, and `ℓ = 2` otherwise. -/
theorem nonempty_pointCompletionChoice_of_existence
    (hex : PointCompletionChoiceExistenceStatement.{u}) (k : Type u) [Field k] [Fintype k]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [IsIntegral X.left] (z : X.left.finitePoints) :
    Nonempty (PointCompletionChoice X.left z) := by
  by_cases hk : ringChar k = 2
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fact (ringChar k ≠ 3) := ⟨by rw [hk]; decide⟩
    exact hex k 3 X z.1 z.2
  · have : Fact (ringChar k ≠ 2) := ⟨hk⟩
    exact hex k 2 X z.1 z.2

set_option synthInstance.maxHeartbeats 400000 in
/-- `TorsionCompletionSwanIndependenceStatement` from `PointCompletionChoiceExistenceStatement`
and `TorsionCompletionSwanTransportStatement`, by
`torsionCompletionSwanIndependenceStatement_of_transport` and
`nonempty_pointCompletionChoice_of_existence`. -/
theorem torsionCompletionSwanIndependenceStatement_of_existence_of_transport
    (hex : PointCompletionChoiceExistenceStatement.{u})
    (htr : TorsionCompletionSwanTransportStatement.{u}) :
    TorsionCompletionSwanIndependenceStatement.{u} :=
  torsionCompletionSwanIndependenceStatement_of_transport
    (fun k _ _ X _ _ _ _ _ z ↦ nonempty_pointCompletionChoice_of_existence hex k X z) htr

end Langlands.Henniart.Laumon
