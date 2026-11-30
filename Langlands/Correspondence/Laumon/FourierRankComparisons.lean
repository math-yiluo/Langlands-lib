import Langlands.Correspondence.Laumon.FourierRanks

/-!
# Local invariants on the affine line: the comparisons behind the Fourier rank formulas

Laumon 1987, proof of Proposition (2.3.1.1), pp. 158–159, computes the stalk ranks of the
Fourier transform `K' = FTψ(K)` of a complex `K` on the affine line `A` over a finite field `k`
by the Grothendieck–Ogg–Shafarevich formula (2.2.1.2) on `A ⊂ ℙ¹`, applied to `K ⊗ Lψ(ax)`.
The computation uses several identifications of local invariants that Laumon leaves implicit.
This module states them for the invariants of the modules `EulerPoincare` and `FourierRanks`:

* the Grothendieck–Ogg–Shafarevich formula on `A`, with the boundary term at `∞` written with
  the local monodromy at `∞` (`AffineLineEulerPoincareStatement`);
* the rank of the local monodromy at `∞` of `𝓗ⁿK` is the generic rank of `𝓗ⁿK`
  (`InfinityMonodromyRankStatement`);
* tensoring with the kernel line `Lψ(ax)` keeps the generic rank and the local terms at the
  closed points of `A`, and tensors the local monodromy at `∞` with that of the kernel line
  (`FourierKernelTwistStatement`);
* a finite extension of the constant field does not change the compact-support Euler
  characteristic (`ConstantExtensionEulerCharacteristicStatement`);
* the reflection `x ↦ -x` followed by the Tate twist `(-1)` keeps the generic rank and moves the
  stalk ranks by the reflection (`ReflectionTwistRankStatement`);
* the points of `A` under rational points of `A_{k₁}` are closed, are moved by the reflection as
  expected, and lie under at most `deg(x)` rational points
  (`FourierBaseChangePointsStatement`).

The statements are not proved here.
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

/-- **The Grothendieck–Ogg–Shafarevich formula on the affine line** (Laumon (2.2.1.2), p. 156,
for the extension by zero of `K` to `ℙ¹`, as used in the proof of (2.3.1.1), pp. 158–159). For a
bounded constructible complex `K` on `A = 𝔸¹_k`,
`χ_c(A_k̄, K) = r(K) - Σ_x deg(x) a_x(K) - s_∞(K)`, the sum over the closed points of `A`, where
`s_∞(K) = infinitySwan k ℓ K` is the signed Swan conductor of the local monodromy at `∞`. -/
def AffineLineEulerPoincareStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧),
    (compactEulerCharacteristic k ℓ (fourierLine k) K : ℝ) =
      genericRank ℓ (fourierLine k).left K -
        ∑ᶠ x : (fourierLine k).left.finitePoints,
          ((fourierLine k).hom.degreeOver x.1 : ℝ) * totalConductor k ℓ (fourierLine k) K x -
        infinitySwan k ℓ K

/-- **The local monodromy at `∞` has the generic rank** (Laumon (2.1.1), p. 151, and (2.1.2.1),
p. 152).
The punctured henselian trait at `∞` maps to the generic point of `A`, so the stalk of `𝓗ⁿK` at
its geometric point is a generic geometric stalk of `𝓗ⁿK`: the dimension of the local monodromy
`(𝓗ⁿK)_{η_∞}` is the dimension of the generic stalk of `𝓗ⁿK`. -/
def InfinityMonodromyRankStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ),
    Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) =
      Module.finrank (PadicAlgCl ℓ)
        (genericStalk ℓ (fourierLine k).left (curveCohomologySheaf ℓ (fourierLine k).left K n))

/-- **Tensoring with a kernel line** (Laumon, proof of (2.3.1.1), pp. 158–159). For `a ∈ k`, the
kernel `Lψ(ax) = fourierFibreKernel k ℓ ψ a` is a lisse sheaf of rank one on `A`. Hence for every
complex `K` on `A`: `r(K ⊗ Lψ(ax)) = r(K)`; `a_x(K ⊗ Lψ(ax)) = a_x(K)` at every closed point `x` of
`A`, the kernel being lisse, so unramified, at `x`; and the local monodromy at `∞` of
`𝓗ⁿ(K ⊗ Lψ(ax)) = 𝓗ⁿK ⊗ Lψ(ax)` is the tensor product `infinityTwistedMonodromy k ℓ K n ψ a` of
those of `𝓗ⁿK` and of the kernel. -/
def FourierKernelTwistStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)) (a : k)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧),
    genericRank ℓ (fourierLine k).left (K ⊗ fourierFibreKernel k ℓ ψ a) =
      genericRank ℓ (fourierLine k).left K ∧
    (∀ x : (fourierLine k).left.finitePoints,
      totalConductor k ℓ (fourierLine k) (K ⊗ fourierFibreKernel k ℓ ψ a) x =
        totalConductor k ℓ (fourierLine k) K x) ∧
    ∀ n : ℤ, Nonempty (FiniteRepresentation.Equiv
      (infinityMonodromy k ℓ (K ⊗ fourierFibreKernel k ℓ ψ a) n)
      (infinityTwistedMonodromy k ℓ K n ψ a))

/-- **The compact-support Euler characteristic under a finite extension of the constant field**
(Laumon (2.3.1.1), proof, pp. 158–159, where the invariants at a closed point of degree `> 1`
are computed over its residue field). For a finite extension `k ⊂ k₁` and a complex `K` on `A`,
with `K_{k₁} = fourierBaseChange k ℓ k₁ K`: `χ_c(A_k̄, K_{k₁}) = χ_c(A_k̄, K)`. Both sides are
Euler characteristics of the cohomology with compact support of the same complex on the
geometric fibre `A_k̄`, computed over an algebraic closure of `k₁` and of `k` respectively. -/
def ConstantExtensionEulerCharacteristicStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁]
    (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar k₁ ≠ ℓ)]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧),
    compactEulerCharacteristic k₁ ℓ (fourierLine k₁) (fourierBaseChange k ℓ k₁ K) =
      compactEulerCharacteristic k ℓ (fourierLine k) K

/-- **Reflection and Tate twist** (Laumon (1.2.2.1), p. 141, and (2.3.1.1), pp. 158–159, where the
inverse formulas are deduced from the involutivity `FTψ(FTψ(K)) ≅ (-1)^*K(-1)` of (1.3.2.3)). For
a complex `K` on `A` let `T(K) = (-1)^*K ⊗ ℚ̄_ℓ(-1)`, with `-1 = fourierNegation k` the reflection
`x ↦ -x`, the functor of `ArithmeticFourierInversionStatement`. The Tate twist is lisse of rank
one, and the reflection is an automorphism of `A` over `k`. Hence `r(T(K)) = r(K)`, and
`r_x(T(K)) = r_y(K)` for closed points `x`, `y` of `A` with `y = -x`. -/
def ReflectionTwistRankStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧),
    let A := fourierLine k
    let T := (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
      (fourierNegation k)).obj K ⊗ boundedConstructibleTateTwist ℓ (fourierLine k) (-1) 0
    genericRank ℓ A.left T = genericRank ℓ A.left K ∧
    ∀ x y : A.left.finitePoints, y.1 = (fourierNegation k).left.base x.1 →
      stalkRank k ℓ A T x = stalkRank k ℓ A K y

/-- **Points of `A` under rational points of `A_{k₁}`** (Laumon (2.3.1.1), p. 158, where the
stalk of `K'` at a closed point of `A'` is computed at a rational point of `A'_{k₁}` above it).
Let `k ⊂ k₁` be a finite extension of finite fields and `a₁ ∈ k₁`. Then:

* the point `fourierBaseChangePoint k k₁ a₁` of `A` under `a₁` is a closed point, its residue
  field being a subfield of `k₁`;
* the reflection `x ↦ -x` maps the point under `a₁` to the point under `-a₁`, and fixes the
  origin `fourierPoint k 0`;
* at most `deg(x) = [κ(x) : k]` elements of `k₁` lie over a closed point `x` of `A`: each such
  `a₁` is the image of the coordinate under a `k`-embedding `κ(x) → k₁`, and there are at most
  `[κ(x) : k]` of these. -/
def FourierBaseChangePointsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k],
    (∀ (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁] (a₁ : k₁),
      fourierBaseChangePoint k k₁ a₁ ∈ (fourierLine k).left.finitePoints ∧
      (fourierNegation k).left.base (fourierBaseChangePoint k k₁ a₁) =
        fourierBaseChangePoint k k₁ (-a₁)) ∧
    (fourierNegation k).left.base (fourierPoint k 0) = fourierPoint k 0 ∧
    ∀ (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁]
      (x : (fourierLine k).left.finitePoints),
      Set.ncard {a₁ : k₁ | fourierBaseChangePoint k k₁ a₁ = x.1} ≤
        (fourierLine k).hom.degreeOver x.1

end Langlands.Henniart.Laumon
