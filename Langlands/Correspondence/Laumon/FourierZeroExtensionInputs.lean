import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierRanks

/-!
# The inputs of the ranks of the transform of an extension by zero

`Langlands.Henniart.Laumon.FourierZeroExtensionRanksStatement` (Laumon 1987, Corollaire
(2.3.1.3), p. 159) computes the lissity and the ranks of `M = FTψ(j_!F[1])[-1]` for a lisse sheaf
`F` on `𝔾_m`. Laumon derives it from Proposition (2.3.1.1) and Corollaire (2.3.1.2). Besides
these and the local terms of `EulerPoincare`, the derivation uses the following facts, stated
here as separate propositions:

* `ZeroExtensionPerverseStatement`: `j_!F[1]` has perverse Weil realization, for a lisse sheaf
  `F` on an open `U` of a smooth curve.
* `PerverseLisseOpenStatement`: a complex with perverse Weil realization that is lisse at every
  closed point of an open `U` has lisse cohomology sheaves on `U`, zero outside degree `-1`.
* `ZeroExtensionPullbackStatement`: the restriction of `j_!F` to `U` is `F`, in degree `0`, also
  after any further pullback `T → U`.
* `LisseMonodromyRankStatement`: the monodromy of a lisse sheaf at a geometric point over a
  field-valued point has dimension the rank of the sheaf.
* `FourierZeroExtensionInfinitySlopeBaseChangeStatement`: the slope decomposition at `∞` of a complex on `A` does not
  change under a finite extension of the finite base field.
* `TameZeroSwanStatement`: a lisse sheaf on `𝔾_m` tame at `0` has Swan conductor `0` there.
* `FourierLineFinitePointsStatement`: the closed points of `A`: the origin is a rational point,
  the only point outside `𝔾_m`, and every closed point of `𝔾_m` lies under a nonzero rational
  point over its residue field.

`FourierZeroExtensionRanksReductionStatement` states that these, with `LocalTermsStatement`,
`ZeroExtensionLocalTermsStatement`, `FourierLocalRankStatement` and
`FourierLissityAtFinitePointsStatement`, imply `FourierZeroExtensionRanksStatement`.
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

/-- **`j_!F[1]` is perverse** (the description of perverse sheaves on a curve used in the proof
of Laumon 1987, Lemme (2.2.1.1), p. 155, after [BBD] (4.0): `𝓗⁰` of punctual support, `𝓗⁻¹`
without sections of punctual support, the other `𝓗ⁱ` zero). Let `F` be a lisse sheaf on an open
`U` of a smooth curve `X` over a finite field and `j : U → X` the inclusion. The Weil
realization of `j_!F[1]` is perverse: its only cohomology sheaf is `𝓗⁻¹ = j_!F`, which has no
nonzero section of punctual support. -/
def ZeroExtensionPerverseStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [IsIntegral X.left] (U : X.left.Opens)
    (F : ProEtale.LisseSheaf ℓ U),
    letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
    WeilComplex.IsCurvePerverse ((weilRealization k ℓ X).obj
      ((shiftFunctor _ (1 : ℤ)).obj (zeroExtendedLisse k ℓ X U F)))

/-- **A perverse complex lisse at the closed points of an open** (Laumon 1987, Lemme (2.2.1.1),
p. 155, and the open of lissity of a perverse sheaf in (2.3.1), p. 157, used in Corollaire
(2.3.1.2), p. 159). Let `K` be a complex on a smooth curve `X`
over a finite field whose Weil realization is perverse. If `K` is lisse at every closed point of
an open `U`, then every cohomology sheaf of `K` is lisse on `U` and vanishes on `U` outside
degree `-1`; if `K` is lisse at every closed point of `X`, the same holds on `X`. -/
def PerverseLisseOpenStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [IsIntegral X.left]
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧),
    (letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ X).obj K)) →
    (∀ U : X.left.Opens,
      (∀ z : X.left.finitePoints, z.1 ∈ U → IsLisseAtPoint ℓ X.left K z.1) →
      (∀ i : ℤ, ProEtale.IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i))) ∧
        ∀ i : ℤ, i ≠ -1 → IsZero ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i))) ∧
    ((∀ z : X.left.finitePoints, IsLisseAtPoint ℓ X.left K z.1) →
      (∀ i : ℤ, ProEtale.IsAdicLisseSheaf (curveCohomologySheaf ℓ X.left K i)) ∧
        ∀ i : ℤ, i ≠ -1 → IsZero (curveCohomologySheaf ℓ X.left K i))

/-- **The restriction of an extension by zero.** Let `F` be a lisse sheaf on an open `U` of `X`
and `j : U → X` the inclusion. Extension by zero is exact and `j^* j_! F ≅ F`, so `j_!F` is a
sheaf in degree `0` whose restriction to `U` is `F`; this is how Laumon 1987, (2.3.1), p. 157,
recovers `F = 𝓗⁻¹(K)|U` from `K = j_!F[1]`. Hence for every morphism `h : T → U` the pullback
along `h ≫ j` of the `n`-th cohomology sheaf of `j_!F` vanishes for `n ≠ 0` and is `h^* F` for
`n = 0`. -/
def ZeroExtensionPullbackStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (U : X.left.Opens) (F : ProEtale.LisseSheaf ℓ U) (T : Scheme.{u})
    (h : T ⟶ U),
    (∀ n : ℤ, n ≠ 0 → IsZero ((h ≫ U.ι)^*ᵃ[ℓ].obj
      (curveCohomologySheaf ℓ X.left (zeroExtendedLisse k ℓ X U F) n))) ∧
    Nonempty ((h ≫ U.ι)^*ᵃ[ℓ].obj
        (curveCohomologySheaf ℓ X.left (zeroExtendedLisse k ℓ X U F) 0) ≅
      (h)^*ᵃ[ℓ].obj F.obj)

/-- **The monodromy of a lisse sheaf has its rank.** This is the rank comparison for a lisse sheaf
on an integral scheme at an arbitrary point with values in a field. It is the form needed here
of the remark in Laumon 1987, (2.2.1), p. 155, that the local monodromy `F_{η̄_x}` of a sheaf `F`
on a curve at a closed point `x`, the stalk of `F` at the geometric generic point of the
henselian trait at `x`, has rank the generic rank `r(F)`.
Let `F` be a lisse sheaf on an integral scheme `Y`
and `g : Spec K → Y` a point with values in a field `K` with separable closure `Ω`. The
monodromy representation of `Gal(Ω/K)` on the stalk of `g^*F` at the geometric point
`Spec Ω̄ → Spec K` has dimension the rank of `F`, the dimension of its generic geometric
stalk: `Y` is connected, so the stalks of `F` at all geometric points have the same
dimension. -/
def LisseMonodromyRankStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (Y : Scheme.{u}) [IsIntegral Y] (K Ω : Type u) [Field K] [Field Ω]
    [Algebra K Ω] [IsSepClosure K Ω] (g : Spec (.of K) ⟶ Y) (F : ProEtale.LisseSheaf ℓ Y),
    Module.finrank (PadicAlgCl ℓ) (fieldMonodromyRepresentation ℓ K Ω (F.upperStar ℓ g)) =
      lisseRank ℓ Y F

/-- **The slopes at `∞` under a finite extension of the base field** (Laumon 1987, (2.1.1),
p. 151, and (2.1.2.3)–(2.1.2.5), p. 152: the slopes of a `G`-module and its slope decomposition
are those of its restriction to the inertia group `I`, with its upper ramification filtration).
Let `k ⊂ k₁` be a finite extension of finite fields and `K` a complex on `A`. The local
monodromy at `∞` of the `n`-th cohomology sheaf of the pullback `K_{k₁}` to `A_{k₁}` is the
restriction of that of `K` to the absolute Galois group of the unramified extension `k₁((1/x))`
of `k((1/x))`, which has the same inertia group and the same upper ramification groups of
index `≥ 0`. So the two have slope summands of the same dimensions. -/
def FourierZeroExtensionInfinitySlopeBaseChangeStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁] [Fact (ringChar k₁ ≠ ℓ)]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) (μ : ℝ),
    Module.finrank (PadicAlgCl ℓ) (slopeSummand (MonoidHom.id _)
        (infinityMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) n) μ) =
      Module.finrank (PadicAlgCl ℓ) (slopeSummand (MonoidHom.id _) (infinityMonodromy k ℓ K n) μ)

/-- **Tame at `0` means Swan conductor `0`** (Laumon 1987, (2.1.4), p. 154: a module is tame,
i.e. its wild inertia `P` acts trivially, if and only if it is purely of slope `0`, if and only
if its Swan conductor vanishes). Let `F` be a lisse sheaf on `𝔾_m` that is tame at the end `0`
(`IsTameLisseAt k ℓ .zero F`): the wild inertia `endWildInertia k` of the henselian end field
`endField k`, the separable closure of `k(x)` in `k((x))`, acts trivially on the monodromy of the
pullback of `F` along `puncturedEndToGm k .zero : Spec (endField k) → 𝔾_m`. Then the Swan
conductor `lissePointSwan` of `F` at the origin of `A` vanishes. The hypothesis concerns the
henselian field, the conclusion the conductor computed with a chosen place completion at the
origin; the statement compares the two. On the side of the henselian field, completion
identifies the two wild inertia groups: by clause 4 of `henselianCompletionRamification`,
`completionRestriction k` maps the wild inertia of the completion `k((x))` onto
`endWildInertia k`. -/
def TameZeroSwanStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (F : ProEtale.LisseSheaf ℓ (gmOpen k)), IsTameLisseAt k ℓ .zero F →
    lissePointSwan (affineLine k) ℓ (gmOpen k) F (fourierPoint k 0) = 0

/-- **The closed points of the affine line.** Over a finite field `k`: the origin of `A` has
finite residue field, of degree `1` over `k`; it is the only point of `A = Spec k[x]` outside
`𝔾_m = D(x)`, the prime `(x)` being the only prime containing `x`; and every point `z` of `𝔾_m`
with finite residue field `κ(z)` lies under the rational point `a₁` of `A_{κ(z)}` whose
coordinate `a₁ ≠ 0` is the image of `x` in `κ(z)`. -/
def FourierLineFinitePointsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k],
    fourierPoint k 0 ∈ (fourierLine k).left.finitePoints ∧
    (fourierLine k).hom.degreeOver (fourierPoint k 0) = 1 ∧
    (∀ z : (fourierLine k).left, z ∉ gmOpen k → z = fourierPoint k 0) ∧
    ∀ z : (fourierLine k).left, z ∈ (fourierLine k).left.finitePoints → z ∈ gmOpen k →
      ∃ (k₁ : Type u) (_ : Field k₁) (_ : Fintype k₁) (_ : Algebra k k₁) (a₁ : k₁),
        a₁ ≠ 0 ∧ z = fourierBaseChangePoint k k₁ a₁

/-- **Reduction of the transform of `j_!F[1]` to its inputs.** The local terms of curves and of
extensions by zero, the conductor formulas and the lissity criterion for the transform, and the
seven statements above imply `FourierZeroExtensionRanksStatement`. -/
def FourierZeroExtensionRanksReductionStatement : Prop :=
  LocalTermsStatement.{u} → ZeroExtensionLocalTermsStatement.{u} →
    FourierLocalRankStatement.{u} → FourierLissityAtFinitePointsStatement.{u} →
    ZeroExtensionPerverseStatement.{u} → PerverseLisseOpenStatement.{u} →
    ZeroExtensionPullbackStatement.{u} → LisseMonodromyRankStatement.{u} →
    FourierZeroExtensionInfinitySlopeBaseChangeStatement.{u} → TameZeroSwanStatement.{u} →
    FourierLineFinitePointsStatement.{u} → FourierZeroExtensionRanksStatement.{u}

end Langlands.Henniart.Laumon
