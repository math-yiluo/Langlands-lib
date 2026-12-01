import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierRankComparisons
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LineSmooth

/-!
# The inputs of the Grothendieck–Ogg–Shafarevich formula on the affine line

`Langlands.Henniart.Laumon.AffineLineEulerPoincareStatement` (Laumon 1987, (2.2.1.2), p. 156, as
used in the proof of (2.3.1.1), pp. 158–159) computes `χ_c(A_k̄, K)` for a complex `K` on the
affine line `A = fourierLine k` by the formula on the projective line
`P = fourierDualCompletion k`, applied to the extension by zero of `K` along the affine chart
`j = fourierDualChart k : A → P`. Besides the ℓ-adic formula `AdicEulerPoincareStatement` and the
local terms `LocalTermsStatement` of the module `EulerPoincare`, the computation compares Swan
conductors on `A`, on `P` and on the punctured end of `A` at `∞`. This module states those two
comparisons and the reduction of the formula on `A` to the four statements:

* `OpenImmersionSheafSwanStatement`: the Swan conductor of a sheaf at a closed point does not
  change under restriction to an open subscheme containing the point.
* `InfinitySheafSwanStatement`: the Swan conductor at the point `∞` of `P` of a cohomology sheaf
  of a complex on `P` is the Swan conductor of the local monodromy at `∞` of the corresponding
  cohomology sheaf of its restriction to `A`, the invariant `infinityMonodromy` of the module
  `FourierRanks`.
* `AffineLineEulerPoincareReductionStatement`: `AdicEulerPoincareStatement`,
  `LocalTermsStatement` and the two statements above imply `AffineLineEulerPoincareStatement`.

The module also records that `P` is integral and names its point `∞` (`fourierDualInfinity`).
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

section Infinity

variable (k : Type u) [Field k]

/-- The projective line `P = ℙ¹_k` is integral. -/
instance fourierDualCompletion_isIntegral : IsIntegral (fourierDualCompletion k).left :=
  inferInstanceAs (IsIntegral (ProjectiveLine (Spec (.of k))))

/-- The point `∞ = [1 : 0]` of the projective line `P = ℙ¹_k`: the value of the section
`ProjectiveLine.infinity` at the point of `Spec k`. It is the complement of the affine chart
`fourierDualChart k` (`ProjectiveLine.compl_opensRange_affineChart_eq_singleton`). -/
def fourierDualInfinity : (fourierDualCompletion k).left :=
  ProjectiveLine.infinity (Spec (.of k)) (IsLocalRing.closedPoint k)

end Infinity

set_option synthInstance.maxHeartbeats 400000 in
/-- **The Swan conductor at a closed point is local** (Laumon 1987, (2.2.1), p. 155: the
local terms at a point only depend on a neighbourhood of the point). Let `X` be a smooth integral
curve over a finite field `k`, `ℓ ≠ char k` a prime, `j : Y → X` an open immersion of an integral
scheme `Y` and `F` an `ℓ`-adic sheaf on `X`. Then at every closed point `y` of `Y`,
`sw_y(j^* F) = sw_{j(y)}(F)`.

The statement quantifies over all `ℓ`-adic sheaves `F`, and `sheafSwan` has two cases.

* If `F` is lisse on some nonempty open of `X`, both sides are computed from the local monodromy
  of `F` at a place of the function field above the point, on a nonempty open where `F` is
  lisse; `j` identifies the function fields of `Y` and `X`, the affine neighbourhoods of `y` in
  `Y` with affine neighbourhoods of `j(y)` in `X`, and the places above `y` with those above
  `j(y)`.
* Otherwise `j^*F` is lisse on no nonempty open of `Y` either (`F` would be lisse on the image
  under `j` of such an open), and both sides are `0` by the definition of `sheafSwan`.

Laumon's `ℓ`-adic sheaves are constructible (convention (0.5), p. 134), hence lisse on a dense
open, so only the first case occurs in the source; the second case extends the statement to all
`ℓ`-adic sheaves on the pro-étale site. -/
def OpenImmersionSheafSwanStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [IsIntegral X.left]
    (Y : Scheme.{u}) [IsIntegral Y] (j : Y ⟶ X.left) [IsOpenImmersion j]
    (F : ProEtale.AdicSheaf ℓ X.left) (y : Y), y ∈ Y.finitePoints →
      sheafSwan Y ℓ ((j)^*ᵃ[ℓ].obj F) y = sheafSwan X.left ℓ F (j y)

set_option synthInstance.maxHeartbeats 400000 in
/-- **The Swan conductor at `∞` of the projective line** (Laumon 1987, (2.2.1), p. 155,
with the local monodromy at `∞` of (2.1.1), p. 151, and Laumon's Swan conductor `s(V)` of
(2.1.2.5), p. 152). Let `k` be a finite field, `ℓ ≠ char k` a prime, `K` a constructible
complex on the projective line `P = ℙ¹_k` and `j : A → P` the affine chart. Then for every `n`,
the Swan conductor `sw_∞(𝓗ⁿK)` at the point `∞` of `P` is the Swan conductor
`s((𝓗ⁿ j^*K)_{η_∞})` of the local monodromy at `∞` of `𝓗ⁿ(j^*K)`, the representation
`infinityMonodromy k ℓ (j^*K) n` of the absolute Galois group of `k((1/x))`.

The left side is computed at a place of `k(x)^sep` above `∞` with a completion datum, the right
side on the punctured henselian trait at `∞` through the bridge `completionRestriction k`; both
are `s(V)` of the same local monodromy, read through two identifications of the decomposition
group at `∞` with the absolute Galois group of a field of Laurent series over a finite field. -/
def InfinitySheafSwanStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (K : Dᵇc((fourierDualCompletion k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ),
    sheafSwan (fourierDualCompletion k).left ℓ
        (curveCohomologySheaf ℓ (fourierDualCompletion k).left K n) (fourierDualInfinity k) =
      ladicSwan (MonoidHom.id _) (infinityMonodromy k ℓ
        ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
          (fourierDualChart k)).obj K) n)

/-- **The reduction of the Grothendieck–Ogg–Shafarevich formula on the affine line** (Laumon 1987,
(2.2.1.2), p. 156, for the extension by zero `j_!K` of a complex `K` on `A` to `P`, as in the proof
of (2.3.1.1), pp. 158–159). The ℓ-adic formula `AdicEulerPoincareStatement`, the local terms
`LocalTermsStatement`, the locality of Swan conductors `OpenImmersionSheafSwanStatement` and the
Swan conductor at `∞` `InfinitySheafSwanStatement` imply `AffineLineEulerPoincareStatement`. -/
def AffineLineEulerPoincareReductionStatement : Prop :=
  AdicEulerPoincareStatement.{u} → LocalTermsStatement.{u} →
    OpenImmersionSheafSwanStatement.{u} → InfinitySheafSwanStatement.{u} →
    AffineLineEulerPoincareStatement.{u}

end Langlands.Henniart.Laumon
