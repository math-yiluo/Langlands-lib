import Langlands.Correspondence.Laumon.EulerPoincare
import Langlands.Correspondence.Laumon.TameFourier
import Langlands.Correspondence.Laumon.TameCovers
import Langlands.Correspondence.Laumon.SlopeCalculus
import Langlands.Weil.Representation.Restriction
import WeilConjectures.DeligneLaumon.AffineLine.Perverse

/-!
# Ranks, lissity and conductors of the arithmetic Fourier transform

Laumon 1987, (2.2.1.1) and (2.3.1.1)–(2.3.1.3), pp. 155, 158–159. For a bounded constructible
complex `K` on the affine line `A` over a finite field `k` and its arithmetic Fourier transform
`K' = FTψ(K)`, this module defines the local monodromy of `K` at the end `∞` of `A`, its signed
slope invariants, the signed Swan conductor of its slope-one part twisted by an Artin–Schreier
kernel, the points of `A` above rational points of finite extensions of `k`, and lissity of a
complex at a point. It states the Euler-characteristic formula for the stalk ranks of `K'`,
Laumon's lissity criterion for shifted perverse sheaves on a curve, the conductor formulas for
the generic and stalk ranks of `K'` and their inverse (primed) versions, the criterion for
lissity of `K'` at a closed point, and the ranks of the transform of `j_!F[1]` for a lisse sheaf
`F` on `𝔾_m`. The statements are not proved here.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale
open Langlands.Ramification.Local (localAbsoluteUpperRamificationGroup)

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

section Infinity

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The affine line `A = 𝔸¹_k` is integral. -/
instance fourierLine_isIntegral : IsIntegral (fourierLine k).left :=
  inferInstanceAs (IsIntegral (affineLine k))

/-- The pullback of the `n`-th cohomology sheaf `𝓗ⁿK` of a complex on `A` to the punctured
henselian trait `η_∞` at the end `∞` of `A` (coordinate `1/x`). -/
def infinityEndSheaf (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    ProEtale.AdicSheaf ℓ (puncturedEnd k .infinity) :=
  (puncturedEndToLine k .infinity)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ (fourierLine k).left K n)

open scoped Classical in
/-- The local monodromy `(𝓗ⁿK)_{η_∞}` at `∞` of the `n`-th cohomology sheaf of a complex `K` on
`A`, as a representation of the absolute Galois group of `k((1/x))`: the monodromy of the
pullback `infinityEndSheaf k ℓ K n` to the punctured henselian trait at `∞`, restricted along
`completionRestriction k` (the bridge of Katz (1.4.8)). It is defined as the zero
representation if that pullback is not lisse; `InfinityEndLisseStatement` states that it always
is. -/
def infinityMonodromy (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ)
      Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k) :=
  if h : IsAdicLisseSheaf (infinityEndSheaf k ℓ K n) then
    (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) ⟨_, h⟩).restrict
      (completionRestriction k)
  else FiniteRepresentation.of (1 : Representation (PadicAlgCl ℓ)
    Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k) PUnit.{u + 2})

variable [Finite k]

/-- The signed rank `r_I(K) = Σ_n (-1)ⁿ Σ_{μ ∈ I} dim ((𝓗ⁿK)_{η_∞})_μ` of the part of the local
monodromy at `∞` with slopes in `I` (Laumon (2.1.2.4)). For a shifted perverse sheaf `K` with
`𝓗⁻¹K = F` this is `-r((F_{η_∞})_I)`. -/
def infinitySlopeRank (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (I : Set ℝ) : ℤ :=
  ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * ∑ᶠ (μ : ℝ) (_ : μ ∈ I),
    (Module.finrank (PadicAlgCl ℓ)
      (slopeSummand (MonoidHom.id _) (infinityMonodromy k ℓ K n) μ) : ℤ)

/-- The signed Swan conductor `s_I(K) = Σ_n (-1)ⁿ Σ_{μ ∈ I} μ · dim ((𝓗ⁿK)_{η_∞})_μ` of the part
of the local monodromy at `∞` with slopes in `I` (Laumon (2.1.2.5)). For a shifted perverse
sheaf `K` with `𝓗⁻¹K = F` this is `-s((F_{η_∞})_I)`. -/
def infinitySlopeSwan (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (I : Set ℝ) : ℝ :=
  ∑ᶠ n : ℤ, (n.negOnePow : ℝ) * ∑ᶠ (μ : ℝ) (_ : μ ∈ I),
    μ * (Module.finrank (PadicAlgCl ℓ)
      (slopeSummand (MonoidHom.id _) (infinityMonodromy k ℓ K n) μ) : ℝ)

/-- The signed Swan conductor at `∞`, `s_∞(K) = Σ_n (-1)ⁿ s((𝓗ⁿK)_{η_∞})`. -/
def infinitySwan (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) : ℝ :=
  ∑ᶠ n : ℤ, (n.negOnePow : ℝ) * ladicSwan (MonoidHom.id _) (infinityMonodromy k ℓ K n)

end Infinity

section Twist

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The tensor product `(𝓗ⁿK)_{η_∞} ⊗ Lψ(a x)_{η_∞}` of the local monodromy at `∞` of `𝓗ⁿK` with
that of the kernel `Lψ(a x)` on the fibre `A × {a}` (the sheaf `fourierFibreKernel k ℓ ψ a`,
in degree `0`). -/
def infinityTwistedMonodromy (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (n : ℤ) (ψ : AddChar k (PadicAlgCl ℓ)) (a : k) :
    FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ)
      Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k) :=
  FiniteRepresentation.of ((infinityMonodromy k ℓ K n).representation.tprod
    (infinityMonodromy k ℓ (fourierFibreKernel k ℓ ψ a) 0).representation)

/-- The subspace `((𝓗ⁿK)_{η_∞})_1 ⊗ Lψ(a x)_{η_∞}` of `infinityTwistedMonodromy k ℓ K n ψ a`:
the image of the slope-one summand tensored with the kernel line. -/
def slopeOneTwistedSubspace (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (n : ℤ) (ψ : AddChar k (PadicAlgCl ℓ)) (a : k) :
    Submodule (PadicAlgCl ℓ) (infinityTwistedMonodromy k ℓ K n ψ a) :=
  LinearMap.range (TensorProduct.map
    (slopeSummand (MonoidHom.id _) (infinityMonodromy k ℓ K n) 1).subtype
    (LinearMap.id : infinityMonodromy k ℓ (fourierFibreKernel k ℓ ψ a) 0 →ₗ[PadicAlgCl ℓ] _))

/-- The signed Swan conductor `Σ_n (-1)ⁿ s(((𝓗ⁿK)_{η_∞})_1 ⊗ Lψ(a x)_{η_∞})` of the slope-one part
of the local monodromy at `∞` twisted by the kernel line, computed from the slope decomposition
of the twisted module: its slope-`μ` part is the intersection of `slopeOneTwistedSubspace` with
the slope-`μ` summand (as in `SwanOneTensorStatement`). For a shifted perverse sheaf `K` with
`𝓗⁻¹K = F` this is `-s((F_{η_∞})_1 ⊗ Lψ(a x)_{η_∞})`. -/
def slopeOneTwistedSwan (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (ψ : AddChar k (PadicAlgCl ℓ)) (a : k) : ℝ :=
  ∑ᶠ n : ℤ, (n.negOnePow : ℝ) * ∑ᶠ μ : ℝ, μ * (Module.finrank (PadicAlgCl ℓ)
    ↥(slopeSummand (MonoidHom.id _) (infinityTwistedMonodromy k ℓ K n ψ a) μ ⊓
      slopeOneTwistedSubspace k ℓ K n ψ a) : ℝ)

end Twist

section Points

variable (k : Type u) [Field k]

/-- The closed point `a` of `A` given by an element `a ∈ k`. -/
def fourierPoint (a : k) : (fourierLine k).left :=
  (rationalPointHom k a).base (IsLocalRing.closedPoint k)

/-- The point of `A` under the rational point `a₁` of `A_{k₁}` for a field extension `k ⊂ k₁`:
the image of `fourierPoint k₁ a₁` under the base change map `A_{k₁} → A`. It is a closed point
of `A` when `a₁` is algebraic over `k`, in particular when `k₁` is finite over `k`; for `a₁`
transcendental over `k` it is the generic point. Every closed point of `A` arises so, with `k₁`
its residue field. -/
def fourierBaseChangePoint (k₁ : Type u) [Field k₁] [Algebra k k₁] (a₁ : k₁) :
    (fourierLine k).left :=
  (fourierLineBaseChange k k₁).base (fourierPoint k₁ a₁)

/-- The character `ψ ∘ Tr_{k₁/k}` of a field extension `k₁` of `k`. -/
abbrev traceCharacter {E : Type*} [CommMonoid E] (ψ : AddChar k E) (k₁ : Type u) [Field k₁]
    [Algebra k k₁] : AddChar k₁ E :=
  ψ.compAddMonoidHom (Algebra.trace k k₁).toAddMonoidHom

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The pullback `K_{k₁}` of a complex on `A` to `A_{k₁}`. -/
abbrev fourierBaseChange (k₁ : Type u) [Field k₁] [Algebra k k₁]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    Dᵇc((fourierLine k₁).left)⟦Profinite.padicAlgClRingObj ℓ⟧ :=
  (schemeUpperStar ℓ (fourierLineBaseChange k k₁)).obj K

end Points

section Lisse

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})

/-- A complex `K` is lisse at a point `z` (Laumon's "lisse en z"): all its cohomology sheaves are
lisse on a common open neighbourhood of `z`. -/
def IsLisseAtPoint (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) (z : X) : Prop :=
  ∃ U : X.Opens, z ∈ U ∧
    ∀ i : ℤ, ProEtale.IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X K i))

end Lisse

section ZeroExtension

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The shifted extension by zero `j_!F[1]` on `A` of a lisse sheaf `F` on `𝔾_m = A - {0}`. -/
def zeroExtendedShift (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧ :=
  (shiftFunctor _ (1 : ℤ)).obj (zeroExtendedLisse k ℓ (fourierLine k) (gmOpen k) F)

end ZeroExtension

/-- **Lissity at the end `∞`.** For every bounded constructible complex `K` on `A`, the pullback
of each cohomology sheaf `𝓗ⁿK` to the punctured henselian trait at `∞` is lisse; so
`infinityMonodromy k ℓ K n` is its local monodromy. -/
def InfinityEndLisseStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ),
    IsAdicLisseSheaf (infinityEndSheaf k ℓ K n)

/-- **The stalk ranks of the transform are Euler characteristics** (Laumon (2.3.1.1), proof,
pp. 158–159). For a bounded constructible complex `K` on `A` and its transform `K' = FTψ(K)`:
at the closed point `a ∈ k` of `A'`, `r_a(K') = -χ_c(A_k̄, K ⊗ Lψ(a x))`; at the origin, where the
kernel is constant, `r_0'(K') = -χ_c(A_k̄, K)`; and at the closed point `z` under a rational
point `a₁` of `A'_{k₁}` for a finite extension `k₁` of `k`, the stalk rank is
`r_z(K') = -χ_c(A_k̄, K_{k₁} ⊗ Lψ∘Tr(a₁ x))`. -/
def FourierStalkEulerCharacteristicStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧),
    (∀ (a : k) (z : (fourierLine k).left.finitePoints), z.1 = fourierPoint k a →
      stalkRank k ℓ (fourierLine k) ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) z =
        -compactEulerCharacteristic k ℓ (fourierLine k) (K ⊗ fourierFibreKernel k ℓ ψ a)) ∧
    (∀ z : (fourierLine k).left.finitePoints, z.1 = fourierPoint k 0 →
      stalkRank k ℓ (fourierLine k) ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) z =
        -compactEulerCharacteristic k ℓ (fourierLine k) K) ∧
    ∀ (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁] [Fact (ringChar k₁ ≠ ℓ)] (a₁ : k₁)
      (z : (fourierLine k).left.finitePoints), z.1 = fourierBaseChangePoint k k₁ a₁ →
      stalkRank k ℓ (fourierLine k) ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) z =
        -compactEulerCharacteristic k₁ ℓ (fourierLine k₁)
          (fourierBaseChange k ℓ k₁ K ⊗ fourierFibreKernel k₁ ℓ (traceCharacter k ψ k₁) a₁)

/-- **Lissity of a shifted perverse sheaf on a curve** (Laumon, Lemme (2.2.1.1), p. 155). Let `K`
be a bounded constructible complex on a smooth curve `X` over a finite field whose Weil
realization is perverse, and `z` a closed point. Then `a_z(K) ≤ r(K) - r_z(K) ≤ 0`, and the
following are equivalent: (i) the stalk of `𝓗⁰K` at `z` vanishes and `𝓗⁻¹K` is lisse on a
neighbourhood of `z`; (ii) `a_z(K) = 0`; (iii) `r_z(K) = r(K)`; (iv) `K` is lisse at `z`. -/
def CurvePerverseLissityStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [IsIntegral X.left]
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧),
    (letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ X).obj K)) →
    ∀ z : X.left.finitePoints,
      totalConductor k ℓ X K z ≤ ((genericRank ℓ X.left K - stalkRank k ℓ X K z : ℤ) : ℝ) ∧
      genericRank ℓ X.left K - stalkRank k ℓ X K z ≤ 0 ∧
      ((stalkDimension k ℓ X K 0 z = 0 ∧ ∃ U : X.left.Opens, z.1 ∈ U ∧
          ProEtale.IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K (-1)))) ↔
        totalConductor k ℓ X K z = 0) ∧
      (totalConductor k ℓ X K z = 0 ↔ stalkRank k ℓ X K z = genericRank ℓ X.left K) ∧
      (IsLisseAtPoint ℓ X.left K z.1 ↔ totalConductor k ℓ X K z = 0)

/-- **The conductor formulas for the transform** (Laumon, Proposition (2.3.1.1) and its proof,
pp. 158–159), in signed form. Let `ψ ≠ 1`, let `K` be a complex on `A` whose Weil realization is
perverse, `K' = FTψ(K)` on `A'`, and `Σ deg(x) a_x(K)` the sum over the closed points of `A`.
Then, with the signed invariants of the local monodromy at `∞` (and at `∞'` for `K'`):

* for the closed point `z` under a rational point `a₁` of `A'_{k₁}`,
  `r_z(K') = -r(K) + Σ deg(x) a_x(K) + s_∞(K_{k₁} ⊗ Lψ∘Tr(a₁ x))`;
* (i) `r(K') = Σ deg(x) a_x(K) - r_{]1,∞[}(K) + s_{]1,∞[}(K)`;
* (ii) for `a₁ ≠ 0`, `r_z(K') = r(K') - r_{1}(K) + s((K_{k₁})_1 ⊗ Lψ∘Tr(a₁ x))`;
* (iii) `r_0'(K') = r(K') - r_{[0,1[}(K) + s_{[0,1[}(K)`;
* (i)' `r(K) = Σ deg(x') a_x'(K') - r_{]1,∞[}(K') + s_{]1,∞[}(K')`;
* (ii)' for `a₁ ≠ 0` and `z` under `a₁` in `A`, `r_z(K) = r(K) - r_{1}(K') +
  s((K'_{k₁})_1 ⊗ Lψ∘Tr(-a₁ x'))`;
* (iii)' `r_0(K) = r(K) - r_{[0,1[}(K') + s_{[0,1[}(K')`. -/
def FourierLocalRankStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∀ K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧,
    (letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) →
    let A := fourierLine k
    let K' := (boundedConstructibleArithmeticFourier k ℓ ψ).obj K
    let a : Dᵇc(A.left)⟦Profinite.padicAlgClRingObj ℓ⟧ → ℝ := fun L ↦
      ∑ᶠ x : A.left.finitePoints, (A.hom.degreeOver x.1 : ℝ) * totalConductor k ℓ A L x
    (∀ (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁] [Fact (ringChar k₁ ≠ ℓ)] (a₁ : k₁)
      (z : A.left.finitePoints), z.1 = fourierBaseChangePoint k k₁ a₁ →
      (stalkRank k ℓ A K' z : ℝ) = -(genericRank ℓ A.left K : ℝ) + a K +
        infinitySwan k₁ ℓ (fourierBaseChange k ℓ k₁ K ⊗
          fourierFibreKernel k₁ ℓ (traceCharacter k ψ k₁) a₁)) ∧
    (genericRank ℓ A.left K' : ℝ) =
      a K - infinitySlopeRank k ℓ K (Set.Ioi 1) + infinitySlopeSwan k ℓ K (Set.Ioi 1) ∧
    (∀ (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁] [Fact (ringChar k₁ ≠ ℓ)] (a₁ : k₁)
      (z : A.left.finitePoints), a₁ ≠ 0 → z.1 = fourierBaseChangePoint k k₁ a₁ →
      (stalkRank k ℓ A K' z : ℝ) = genericRank ℓ A.left K' - infinitySlopeRank k ℓ K {1} +
        slopeOneTwistedSwan k₁ ℓ (fourierBaseChange k ℓ k₁ K) (traceCharacter k ψ k₁) a₁) ∧
    (∀ z : A.left.finitePoints, z.1 = fourierPoint k 0 →
      (stalkRank k ℓ A K' z : ℝ) = genericRank ℓ A.left K' -
        infinitySlopeRank k ℓ K (Set.Ico 0 1) + infinitySlopeSwan k ℓ K (Set.Ico 0 1)) ∧
    (genericRank ℓ A.left K : ℝ) =
      a K' - infinitySlopeRank k ℓ K' (Set.Ioi 1) + infinitySlopeSwan k ℓ K' (Set.Ioi 1) ∧
    (∀ (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁] [Fact (ringChar k₁ ≠ ℓ)] (a₁ : k₁)
      (z : A.left.finitePoints), a₁ ≠ 0 → z.1 = fourierBaseChangePoint k k₁ a₁ →
      (stalkRank k ℓ A K z : ℝ) = genericRank ℓ A.left K - infinitySlopeRank k ℓ K' {1} +
        slopeOneTwistedSwan k₁ ℓ (fourierBaseChange k ℓ k₁ K') (traceCharacter k ψ k₁) (-a₁)) ∧
    (∀ z : A.left.finitePoints, z.1 = fourierPoint k 0 →
      (stalkRank k ℓ A K z : ℝ) = genericRank ℓ A.left K -
        infinitySlopeRank k ℓ K' (Set.Ico 0 1) + infinitySlopeSwan k ℓ K' (Set.Ico 0 1))

/-- **Where the transform is lisse** (Laumon, Corollaire (2.3.1.2), p. 159). Let `ψ ≠ 1`, `K` a
complex on `A` whose Weil realization is perverse, `K' = FTψ(K)`, and `V = (𝓗⁻¹K)_{η_∞}` the local
monodromy at `∞`. Then `K'` is lisse at the closed point `z` under a rational point `a₁ ≠ 0` of
`A'_{k₁}` if and only if `V_1 = 0` or `(V_1 ⊗ Lψ∘Tr(a₁ x))^{G^{1-ε}} = 0` for some
`ε ∈ [0, 1/r(V_1)[` (computed over `k₁((1/x))`); and `K'` is lisse at the origin `0'` if and
only if `V_{[0,1[} = 0`. -/
def FourierLissityAtFinitePointsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∀ K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧,
    (letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) →
    let K' := (boundedConstructibleArithmeticFourier k ℓ ψ).obj K
    (∀ (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁] [Fact (ringChar k₁ ≠ ℓ)] (a₁ : k₁),
      a₁ ≠ 0 →
      let K₁ := fourierBaseChange k ℓ k₁ K
      let ψ₁ := traceCharacter k ψ k₁
      let V₁ := slopeSummand (MonoidHom.id _) (infinityMonodromy k₁ ℓ K₁ (-1)) 1
      (IsLisseAtPoint ℓ (fourierLine k).left K' (fourierBaseChangePoint k k₁ a₁) ↔
        V₁ = ⊥ ∨ ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 / (Module.finrank (PadicAlgCl ℓ) V₁ : ℝ) ∧
          slopeOneTwistedSubspace k₁ ℓ K₁ (-1) ψ₁ a₁ ⊓
            fixedVectors (infinityTwistedMonodromy k₁ ℓ K₁ (-1) ψ₁ a₁).representation
              ((localAbsoluteUpperRamificationGroup (LaurentSeries k₁)
                (SeparableClosure (LaurentSeries k₁)) (1 - ε)).comap (MonoidHom.id _)) = ⊥)) ∧
    (IsLisseAtPoint ℓ (fourierLine k).left K' (fourierPoint k 0) ↔
      ∀ μ : ℝ, μ < 1 → slopeSummand (MonoidHom.id _) (infinityMonodromy k ℓ K (-1)) μ = ⊥)

/-- **The transform of `j_!F[1]`** (Laumon, Corollaire (2.3.1.3), p. 159, for `K = j_!F[1]`).
Let `ψ ≠ 1`, `F` a lisse sheaf on `𝔾_m = A - {0}`, `j : 𝔾_m → A` the inclusion,
`M = FTψ(j_!F[1])[-1]` the unshifted transform, `r(F)` the rank of `F`, `s_0(F)` its Swan
conductor at `0` and `s_∞(F)` that of its local monodromy `F_{η_∞}` at `∞`.

* If all slopes of `F_{η_∞}` are `< 1`, then `M` restricted to `A' - {0'}` is a lisse sheaf in
  degree `0`, `r(M) = r(F) + s_0(F)` and the signed stalk rank is `r_0'(M) = s_0(F) + s_∞(F)`.
* In particular, if `F` is tame at `∞`, `M` is lisse on `A' - {0'}` of rank `r(F) + s_0(F)` and
  `r_0'(M) = s_0(F)`; and if `F` is tame at `0` with all slopes at `∞` below `1`, then
  `r(M) = r(F)` and `r_0'(M) = s_∞(F)`.
* If all slopes of `F_{η_∞}` are `> 1`, then `M` is a lisse sheaf in degree `0` on all of `A'`
  of rank `r(M) = s_0(F) + s_∞(F)`; if moreover `F` is tame at `0`, `r(M) = s_∞(F)`.

The origin rank in the first case is (2.3.1.1)(iii), p. 158, `r_0'(K') = r(K') + r(F_∞) - s(F_∞)`.
Corollaire (2.3.1.3)(i), p. 159, prints `r(K)` for the first term `r(K')`; this is a misprint,
since the printed form would omit `s_0(F)`. -/
def FourierZeroExtensionRanksStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → ∀ F : ProEtale.LisseSheaf ℓ (gmOpen k),
    let A := fourierLine k
    let M := (shiftFunctor _ (-1 : ℤ)).obj
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F))
    let V := infinityMonodromy k ℓ (zeroExtendedShift k ℓ F) (-1)
    let s₀ : ℝ := lissePointSwan (affineLine k) ℓ (gmOpen k) F (fourierPoint k 0)
    let lisse : Prop := (∀ i : ℤ, ProEtale.IsAdicLisseSheaf
        (((gmOpen k).ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ A.left M i))) ∧
      ∀ i : ℤ, i ≠ 0 → IsZero (((gmOpen k).ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ A.left M i))
    ((∀ μ : ℝ, 1 ≤ μ → slopeSummand (MonoidHom.id _) V μ = ⊥) →
      lisse ∧ (genericRank ℓ A.left M : ℝ) = lisseRank ℓ (gmOpen k) F + s₀ ∧
        ∀ z : A.left.finitePoints, z.1 = fourierPoint k 0 →
          (stalkRank k ℓ A M z : ℝ) = s₀ + ladicSwan (MonoidHom.id _) V) ∧
    (IsTameLisseAt k ℓ .infinity F →
      lisse ∧ (genericRank ℓ A.left M : ℝ) = lisseRank ℓ (gmOpen k) F + s₀ ∧
        ∀ z : A.left.finitePoints, z.1 = fourierPoint k 0 → (stalkRank k ℓ A M z : ℝ) = s₀) ∧
    (IsTameLisseAt k ℓ .zero F → (∀ μ : ℝ, 1 ≤ μ → slopeSummand (MonoidHom.id _) V μ = ⊥) →
      lisse ∧ genericRank ℓ A.left M = lisseRank ℓ (gmOpen k) F ∧
        ∀ z : A.left.finitePoints, z.1 = fourierPoint k 0 →
          (stalkRank k ℓ A M z : ℝ) = ladicSwan (MonoidHom.id _) V) ∧
    ((∀ μ : ℝ, μ ≤ 1 → slopeSummand (MonoidHom.id _) V μ = ⊥) →
      ((∀ i : ℤ, ProEtale.IsAdicLisseSheaf (curveCohomologySheaf ℓ A.left M i)) ∧
        ∀ i : ℤ, i ≠ 0 → IsZero (curveCohomologySheaf ℓ A.left M i)) ∧
      (genericRank ℓ A.left M : ℝ) = s₀ + ladicSwan (MonoidHom.id _) V) ∧
    (IsTameLisseAt k ℓ .zero F → (∀ μ : ℝ, μ ≤ 1 → slopeSummand (MonoidHom.id _) V μ = ⊥) →
      (∀ i : ℤ, ProEtale.IsAdicLisseSheaf (curveCohomologySheaf ℓ A.left M i)) ∧
        (genericRank ℓ A.left M : ℝ) = ladicSwan (MonoidHom.id _) V)

end Langlands.Henniart.Laumon
