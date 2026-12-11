import Langlands.Global.AdelicIntertwiningInvertedRootStatement
import Langlands.Global.AdelicIntertwiningElementaryChainProof
import Langlands.GroupScheme.Rational.ParabolicStrictWeylDisplacement
import Langlands.Group.RelativeWeylReducedRankOneChain

/-! # Elementary chains whose step roots are inverted roots

A refinement of `IntertwiningElementaryChainStatement` (Bernstein–Lapid §8.6;
Mœglin–Waldspurger I.1.8, II.1.6) for an element `(n, c)` of `W(P_I, P_I')` given by a rational
point `n` normalizing the maximal split torus. It gives a chain of elementary steps from `I` that
ends at the target index `I'`, with composed Weyl data `(W m, C m, πs m)`. On regular parameters
and on functions left invariant under `U_I(𝔸) M_I(F)`, the normalized intertwining operator of
`(n, c, π)` agrees with the operator attached to the composed data `(W m, C m, πs m)`. The root
form of each step pulls back along the partial composite to the root form of a root of `A_I` in
`U_I` *inverted by `n`* (a member of `StandardParabolicFamily.invertedRoots I n`).

The statement does not compose operators. The composition of the operator of `(W m, C m)` from
the step operators is the multiplicativity of intertwining operators, a separate input
(`IntertwiningCocycleStatement`, as in `intertwiningRootFactorization_of_inputs`). Combined with
it, the chain gives the form in which Bernstein–Lapid §8.6 locate the singularities of
`M(w, λ)`: on hyperplanes `⟨λ, β^∨⟩ = c` with `β > 0` and `wβ < 0`.

The chain is the reduced chain of `hasReducedRankOneChain_of_right_minimal`. For the step `t`
with simple root `a_t`, partial composite `x_t` and the decomposition `[n] = x u` with `x` right
`W_I`-minimal and `u ∈ W_I`, the character `χ = (x_t u)⁻¹ a_t` of the maximal split torus is
positive, `[n] χ = (x x_t⁻¹) a_t` is not, and `χ` restricts to the split component of `M_I` as
`x_t⁻¹ a_t` does, since `u` fixes these restrictions.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Aubert.General.RationalPointFamily Langlands.Group.RelativeWeylIndexing

namespace StandardParabolicFamily

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) [Fintype (relativeWeylGroup fam.i)]
  [∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left]

/-- The root form of a character `β` of the split component of `M_J` depends only on its real
image `1 ⊗ β`. -/
theorem rootFunctional_eq_of_one_tmul_eq (J : StandardIndex F G fam.i fam.ν)
    {β₁ β₂ : characterLattice (fam.A J)} (h : (1 : ℝ) ⊗ₜ[ℤ] β₁ = (1 : ℝ) ⊗ₜ[ℤ] β₂) :
    (fam.rootPresentation J).rootFunctional
        (fam.isCompatible J).splitComponent.isCentralSplitTorus.1.1
        fam.maximalSplit.isSplitSubtorus.1 β₁ =
      (fam.rootPresentation J).rootFunctional
        (fam.isCompatible J).splitComponent.isCentralSplitTorus.1.1
        fam.maximalSplit.isSplitSubtorus.1 β₂ := by
  unfold ParabolicRootPresentation.rootFunctional ParabolicRootPresentation.realRootFunctional
  rw [h]

/-- **Transport of a simple root hyperplane to an inverted root.** Let `(W, C)` be a Weyl
conjugation from `P_I` to `P_K` with `W` normalizing the maximal split torus and carrying the
simple roots of `I` into `K`, let `α ∉ K` be simple, and let `u` be a relative Weyl element fixing
restrictions to the split component of `M_I`. If `χ = ([W] u)⁻¹ α` is positive and `[n] χ` is not,
then `χ ∘ f_I` is a root of `A_I` in `U_I` inverted by `n` whose kernel is carried by the Weyl
parameter map into the kernel of the root form of `α ∘ f_K`. -/
theorem exists_invertedRoot_weylParameter {I K : StandardIndex F G fam.i fam.ν}
    (n : normalizerPoints fam.i)
    {W : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} (hW : W ∈ normalizerPoints fam.i)
    {C : fam.M K ⟶ fam.M I}
    (hC : IsWeylConjugation (fam.p I) (fam.l I) (fam.p K) (fam.l K) W C)
    {π : fam.P K ⟶ fam.M K} (hπ : fam.l K ≫ π = 𝟙 (fam.M K))
    (hmaps : ∀ β ∈ I.val, relativeWeylLatticeAction fam.i (QuotientGroup.mk ⟨W, hW⟩) β ∈ K.val)
    {α : characterLattice fam.T} (hα : α ∈ simpleRelativeRoots fam.i fam.ν) (hαK : α ∉ K.val)
    {u : relativeWeylGroup fam.i} (hu : u ∈ relativeWeylRestrictionStabilizer fam.i (fam.f I))
    (hpos : schemeWeylCharacterAction fam.i (QuotientGroup.mk ⟨W, hW⟩ * u)⁻¹ α ∈
      positiveRelativeRoots fam.i fam.ν)
    (hinv : schemeWeylCharacterAction fam.i
        ((QuotientGroup.mk n : relativeWeylGroup fam.i) * (QuotientGroup.mk ⟨W, hW⟩ * u)⁻¹) α ∉
      positiveRelativeRoots fam.i fam.ν) :
    ∃ β ∈ fam.invertedRoots I n,
      ∀ ν : ComplexCharacterParameter F (fam.P I),
        (fam.rootPresentation I).rootFunctional
            (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
            fam.maximalSplit.isSplitSubtorus.1 β ν = 0 →
          (fam.rootPresentation K).rootFunctional
            (fam.isCompatible K).splitComponent.isCentralSplitTorus.1.1
            fam.maximalSplit.isSplitSubtorus.1 (fam.f K ≫ α)
            (weylParameter (fam.l I) C π ν) = 0 := by
  set w : relativeWeylGroup fam.i := QuotientGroup.mk ⟨W, hW⟩
  set g := relativeWeylLatticeAction fam.i w⁻¹ α
  set χ := schemeWeylCharacterAction fam.i (w * u)⁻¹ α
  have hwg : relativeWeylLatticeAction fam.i w g = α := by
    change relativeWeylLatticeAction fam.i w (relativeWeylLatticeAction fam.i w⁻¹ α) = α
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  -- `χ = u⁻¹ g` has the restriction of `g` to the split component of `M_I`.
  have hres : (1 : ℝ) ⊗ₜ[ℤ] (fam.f I ≫ χ) = (1 : ℝ) ⊗ₜ[ℤ] (fam.f I ≫ g) := by
    have e : χ = relativeWeylLatticeAction fam.i u⁻¹ g := by
      change relativeWeylLatticeAction fam.i (w * u)⁻¹ α = _
      rw [mul_inv_rev, map_mul, LinearEquiv.mul_apply]
    rw [e]
    exact (Subgroup.inv_mem _ hu) ((1 : ℝ) ⊗ₜ[ℤ] g)
  have hfun := fam.rootFunctional_eq_of_one_tmul_eq I hres
  -- `g` does not restrict to zero on the split component of `M_I`.
  have hg0 : (1 : ℝ) ⊗ₜ[ℤ] (fam.f I ≫ g) ≠ 0 := by
    intro h0
    have hmem : (1 : ℝ) ⊗ₜ[ℤ] g ∈
        Submodule.span ℝ ((fun χ : characterLattice fam.T => (1 : ℝ) ⊗ₜ[ℤ] χ) '' I.val) := by
      rw [← fam.ker_restrictReal_splitComponent I, LinearMap.mem_ker]
      exact h0
    have h1 : (relativeWeylRealCharacterAction fam.i w).toLinearMap ((1 : ℝ) ⊗ₜ[ℤ] g) =
        (1 : ℝ) ⊗ₜ[ℤ] α := by
      change relativeWeylRealCharacterAction fam.i w ((1 : ℝ) ⊗ₜ[ℤ] g) = _
      rw [relativeWeylRealCharacterAction_tmul]
      congr 1
    have hmem' := Submodule.mem_map_of_mem
      (f := (relativeWeylRealCharacterAction fam.i w).toLinearMap) hmem
    rw [Submodule.map_span, h1] at hmem'
    apply fam.one_tmul_notMem_span hα hαK
    refine Submodule.span_mono ?_ hmem'
    rintro _ ⟨_, ⟨χ, hχ, rfl⟩, rfl⟩
    exact ⟨_, hmaps χ hχ, (relativeWeylRealCharacterAction_tmul fam.i w 1 χ).symm⟩
  have hne : fam.f I ≫ χ ≠ 0 := by
    intro h0
    apply hg0
    rw [← hres, h0, TensorProduct.tmul_zero]
  have hinv' : schemeWeylCharacterAction fam.i (QuotientGroup.mk n) χ ∉
      positiveRelativeRoots fam.i fam.ν := by
    change schemeWeylCharacterAction fam.i (QuotientGroup.mk n)
      (schemeWeylCharacterAction fam.i (w * u)⁻¹ α) ∉ _
    rw [← LinearEquiv.mul_apply, ← map_mul]
    exact hinv
  refine ⟨fam.f I ≫ χ, ⟨⟨hne, χ, hpos, rfl⟩, χ, hpos, rfl, hinv'⟩, fun ν hν => ?_⟩
  rw [fam.rootFunctional_weylParameter hW hC hπ α ν]
  change (fam.rootPresentation I).rootFunctional _ _ (fam.f I ≫ g) ν = 0
  rw [← hfun]
  exact hν

end StandardParabolicFamily

/-- **Decomposition into elementary symmetries with inverted step roots** (derived from
Bernstein–Lapid §8.6 and Mœglin–Waldspurger I.1.8, II.1.6). In the setting of
`IntertwiningElementaryChainStatement`, let `(n, c)` be an element of `W(P_I, P_I')` given by a
rational point `n` normalizing the maximal split torus. Then the conclusion of
`IntertwiningElementaryChainStatement` holds for `w = n` with the root of `P_I` of each step
taken among the roots of `A_I` in `U_I` inverted by `n` (`StandardParabolicFamily.invertedRoots`):
there are a chain of standard indices `J' 0 = I, J' 1, …, J' m = I'` (written `Fin.cons I J`),
steps `(ws t, cs t)`, partial composites `(W t, C t)` and retractions `πs t` as there, such that
every step `t` has a root `α` of the split component of `P_{J' t}` in its unipotent radical under
whose kernel the step operator is invariant on the regular region, and a root `β` of `A_I` in
`U_I` inverted by `n` whose root form has its kernel carried into the kernel of the root form of
`α` by the Weyl parameter map of `(W t, C t)`; and on the regular region of `P_I` the operator of
`(n, c)` agrees with the operator of `(W m, C m)` on every function left invariant under
`U_I(𝔸) M_I(F)`. -/
def IntertwiningInvertedElementaryChainStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) [Fintype (relativeWeylGroup fam.i)]
    [∀ J, IsClosedImmersion (fam.p J).hom.hom.left]
    [∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left]
    (K : Subgroup (AdelicGroupPoints F G)) (hK : ∀ J, IsIwasawaCompact (fam.p J) K)
    (I I' : StandardIndex F G fam.i fam.ν)
    (n : normalizerPoints fam.i) (c : fam.M I' ⟶ fam.M I)
    (π : fam.P I' ⟶ fam.M I'),
    IsMaximalCompactSubgroup F G K →
    IsWeylConjugation (fam.p I) (fam.l I) (fam.p I') (fam.l I') n.val c →
    fam.l I' ≫ π = 𝟙 (fam.M I') →
    ∃ (m : ℕ) (J : Fin m → StandardIndex F G fam.i fam.ν)
      (ws : Fin m → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
      (cs : ∀ t : Fin m,
        fam.M ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.succ) ⟶
          fam.M ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.castSucc))
      (W : Fin (m + 1) → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
      (C : ∀ t : Fin (m + 1),
        fam.M ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t) ⟶ fam.M I)
      (πs : ∀ t : Fin (m + 1),
        fam.P ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t) ⟶
          fam.M ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t)),
      (Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) (Fin.last m) = I' ∧
      W 0 = 1 ∧ C 0 = 𝟙 (fam.M I) ∧
      (∀ t : Fin m, W t.succ = ws t * W t.castSucc ∧ C t.succ = cs t ≫ C t.castSucc) ∧
      (∀ t, fam.l ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t) ≫ πs t =
        𝟙 _) ∧
      (∀ t, IsIso (subgroupMultiplication
        (fam.l ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t))
        (fam.iU ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t)))) ∧
      (∀ t : Fin m, IsWeylConjugation
        (fam.p ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.castSucc))
        (fam.l ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.castSucc))
        (fam.p ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.succ))
        (fam.l ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.succ))
        (ws t) (cs t)) ∧
      (∀ t : Fin m,
        ∃ α ∈ (fam.rootPresentation
            ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν)
              t.castSucc)).unipotentRoots,
          (∃ R : ℝ, ∀ mu nu : ComplexCharacterParameter F
              (fam.P ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.castSucc)),
            (fam.rootPresentation _).IsRegularParameter
              (fam.isCompatible _).splitComponent.isCentralSplitTorus.1.1
              fam.maximalSplit.isSplitSubtorus.1 R mu →
            (fam.rootPresentation _).IsRegularParameter
              (fam.isCompatible _).splitComponent.isCentralSplitTorus.1.1
              fam.maximalSplit.isSplitSubtorus.1 R (mu + nu) →
            (fam.rootPresentation _).rootFunctional
              (fam.isCompatible _).splitComponent.isCentralSplitTorus.1.1
              fam.maximalSplit.isSplitSubtorus.1 α nu = 0 →
            ∀ (ψ : AdelicGroupPoints F G → ℂ) (g : AdelicGroupPoints F G),
              (hK _).intertwiningOperator (hK _) (fam.iU _) (fam.l _) (fam.iU _) (cs t)
                  (πs t.succ) (ws t) ψ (mu + nu) g =
                (hK _).intertwiningOperator (hK _) (fam.iU _) (fam.l _) (fam.iU _) (cs t)
                  (πs t.succ) (ws t) ψ mu g) ∧
          ∃ β ∈ fam.invertedRoots I n,
            ∀ nu : ComplexCharacterParameter F (fam.P I),
              (fam.rootPresentation I).rootFunctional
                (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
                fam.maximalSplit.isSplitSubtorus.1 β nu = 0 →
              (fam.rootPresentation _).rootFunctional
                (fam.isCompatible _).splitComponent.isCentralSplitTorus.1.1
                fam.maximalSplit.isSplitSubtorus.1 α
                (weylParameter (fam.l I) (C t.castSucc) (πs t.castSucc) nu) = 0) ∧
      ∃ R : ℝ, ∀ mu : ComplexCharacterParameter F (fam.P I),
        (fam.rootPresentation I).IsRegularParameter
          (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
          fam.maximalSplit.isSplitSubtorus.1 R mu →
        ∀ ψ : AdelicGroupPoints F G → ℂ,
          IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I))
            ψ →
          ∀ g : AdelicGroupPoints F G,
            (hK I).intertwiningOperator (hK I') (fam.iU I) (fam.l I) (fam.iU I') c π n.val ψ mu
                g =
              (hK I).intertwiningOperator (hK _) (fam.iU I) (fam.l I) (fam.iU _)
                (C (Fin.last m)) (πs (Fin.last m)) (W (Fin.last m)) ψ mu g

/-- The geometric data of an inverted elementary chain. Each step belongs to
the Levi obtained by adding one simple root to its source. Its root form pulls
back along the partial Weyl conjugation to the direction of a source root
inverted by `n`. The last partial representative is `n` times a rational
point of the original source Levi. -/
def IntertwiningInvertedElementaryChainGeometryStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) [Fintype (relativeWeylGroup fam.i)]
    [∀ J, IsClosedImmersion (fam.p J).hom.hom.left]
    [∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left]
    (I I' : StandardIndex F G fam.i fam.ν)
    (n : normalizerPoints fam.i) (c : fam.M I' ⟶ fam.M I),
    IsWeylConjugation (fam.p I) (fam.l I) (fam.p I') (fam.l I') n.val c →
    ∃ (m : ℕ) (J : Fin m → StandardIndex F G fam.i fam.ν)
      (ws : Fin m → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
      (cs : ∀ t : Fin m,
        fam.M ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.succ) ⟶
          fam.M ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.castSucc))
      (W : Fin (m + 1) → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
      (C : ∀ t : Fin (m + 1), fam.M ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t)
        ⟶ fam.M I)
      (proj : ∀ t : Fin (m + 1),
        fam.P ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t) ⟶
          fam.M ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t)),
      let L : Fin (m + 1) → StandardIndex F G fam.i fam.ν := Fin.cons I J
      L (Fin.last m) = I' ∧ W 0 = 1 ∧ C 0 = 𝟙 (fam.M I) ∧
      (∀ t : Fin m, W t.succ = ws t * W t.castSucc ∧ C t.succ = cs t ≫ C t.castSucc) ∧
      (∀ t, fam.l (L t) ≫ proj t = 𝟙 _) ∧
      (∀ t, IsIso (subgroupMultiplication (fam.l (L t)) (fam.iU (L t)))) ∧
      (∀ t : Fin m, IsWeylConjugation
        (fam.p (L t.castSucc)) (fam.l (L t.castSucc))
        (fam.p (L t.succ)) (fam.l (L t.succ)) (ws t) (cs t)) ∧
      (∀ t : Fin m,
        ∃ (a : characterLattice fam.T) (S : StandardIndex F G fam.i fam.ν),
        a ∈ simpleRelativeRoots fam.i fam.ν ∧ a ∉ (L t.castSucc).val ∧
        S.val = insert a (L t.castSucc).val ∧ (L t.succ).val ⊆ S.val ∧
        ws t ∈ standardLeviPoints fam.i fam.ν S.val ∧
        ∃ β ∈ fam.invertedRoots I n,
          ∀ nu : ComplexCharacterParameter F (fam.P I),
            (fam.rootPresentation I).rootFunctional
              (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
              fam.maximalSplit.isSplitSubtorus.1 β nu = 0 →
            (fam.rootPresentation (L t.castSucc)).rootFunctional
              (fam.isCompatible (L t.castSucc)).splitComponent.isCentralSplitTorus.1.1
              fam.maximalSplit.isSplitSubtorus.1 (fam.f (L t.castSucc) ≫ a)
              (weylParameter (fam.l I) (C t.castSucc) (proj t.castSucc) nu) = 0) ∧
      ∃ z : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ (fam.M I).X,
        W (Fin.last m) = n.val * (z ≫ (fam.l I ≫ fam.p I).hom.hom)

/-- **Geometric decomposition into elementary symmetries with inverted step
roots** (Bernstein–Lapid §8.6, Mœglin–Waldspurger I.1.8, II.1.6). -/
theorem intertwiningInvertedElementaryChainGeometry :
    IntertwiningInvertedElementaryChainGeometryStatement.{u} := by
  intro F _ _ G _ _ _ fam _ _ _ I I' n c hw
  classical
  -- The Coxeter system of the relative Weyl group.
  obtain ⟨-, hfinB, CM, cs, h⟩ := relativeWeylCoxeter F G fam.connectedReductive fam.T fam.i
    fam.maximalSplit fam.ν fam.generic
  have : Fintype (SimpleRoot fam.i fam.ν) := Fintype.ofFinite _
  have hWS : ∀ L : Finset (SimpleRoot fam.i fam.ν),
      standardSubgroup cs L = standardRelativeWeylGroup fam.i fam.ν (rootSet fam.i fam.ν L) :=
    h.2.2.2.2
  obtain ⟨IL, hIL⟩ := fam.exists_rootSet_eq I
  obtain ⟨IM, hIM⟩ := fam.exists_rootSet_eq I'
  have hc₀ : ∀ g, g ∈ standardSubgroup cs IM ↔
      (QuotientGroup.mk n : relativeWeylGroup fam.i)⁻¹ * g * QuotientGroup.mk n ∈
        standardSubgroup cs IL := by
    intro g
    rw [hWS, hWS, hIL, hIM]
    exact fam.mem_standardRelativeWeylGroup_iff_of_isWeylConjugation hw g
  -- The right `W_I`-minimal element `x` of the coset of `n`.
  obtain ⟨x, u, hu, hx₀, hxmin⟩ := exists_right_minimal_decomposition cs IL
    (QuotientGroup.mk n : relativeWeylGroup fam.i)
  have hcx : ∀ g, g ∈ standardSubgroup cs IM ↔ x⁻¹ * g * x ∈ standardSubgroup cs IL := by
    intro g
    rw [hc₀, hx₀]
    constructor
    · intro h'
      have h'' := (standardSubgroup cs IL).mul_mem ((standardSubgroup cs IL).mul_mem hu h')
        ((standardSubgroup cs IL).inv_mem hu)
      simpa [mul_assoc] using h''
    · intro h'
      have h'' := (standardSubgroup cs IL).mul_mem
        ((standardSubgroup cs IL).mul_mem ((standardSubgroup cs IL).inv_mem hu) h') hu
      simpa [mul_assoc] using h''
  have hu' : u ∈ standardRelativeWeylGroup fam.i fam.ν (rootSet fam.i fam.ν IL) := by
    rw [← hWS]
    exact hu
  have hustab : u ∈ relativeWeylRestrictionStabilizer fam.i (fam.f I) :=
    (fam.rootPresentation I).standardRelativeWeylGroup_le_restrictionStabilizer fam.coroots cs h
      (by change u ∈ standardRelativeWeylGroup fam.i fam.ν I.val; rw [← hIL]; exact hu')
  have hxu : cs.length (x * u) = cs.length x + cs.length u :=
    length_mul_of_right_minimal cs hxmin hu
  obtain ⟨m₀, hm₀, hm₀mk⟩ := (mem_standardRelativeWeylGroup_iff fam.i fam.ν).mp hu'
  let n' : normalizerPoints fam.i := n * m₀⁻¹
  have hn'mk : (QuotientGroup.mk n' : relativeWeylGroup fam.i) = x := by
    change QuotientGroup.mk (n * m₀⁻¹) = x
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hm₀mk, hx₀, mul_inv_cancel_right]
  -- The reduced chain of rank-one steps.
  obtain ⟨m, Ls, as, gs, xs, h0, hlast, hxs0, hxslast, hstep⟩ :=
    hasReducedRankOneChain_of_right_minimal cs (cs.length x) x IL IM rfl hxmin hcx
  let J : Fin m → StandardIndex F G fam.i fam.ν :=
    fun s => ⟨rootSet fam.i fam.ν (Ls s.succ), rootSet_subset fam.i fam.ν _⟩
  have hval : ∀ t : Fin (m + 1),
      ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t).val =
        rootSet fam.i fam.ν (Ls t) := by
    intro t
    refine Fin.cases ?_ (fun s => ?_) t
    · rw [Fin.cons_zero, h0, hIL]
    · rw [Fin.cons_succ]
  -- Lifts of the steps to normalizer points in the Levis of `L_t ∪ {a_t}`.
  have hlift : ∀ t : Fin m, ∃ nt : normalizerPoints fam.i,
      nt.val ∈ standardLeviPoints fam.i fam.ν
          (rootSet fam.i fam.ν (insert (as t) (Ls t.castSucc))) ∧
        (QuotientGroup.mk nt : relativeWeylGroup fam.i) = gs t := by
    intro t
    have hg := (hstep t).1.2.2.1
    rw [hWS] at hg
    exact (mem_standardRelativeWeylGroup_iff fam.i fam.ν).mp hg
  choose ns hns hnsmk using hlift
  have himage : ∀ t : Fin m,
      weylAction fam.i (ns t) ''
          ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.castSucc).val =
        ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.succ).val := by
    intro t
    rw [hval, hval]
    obtain ⟨-, -, -, hpos, hinto, honto⟩ := (hstep t).1
    exact weylAction_image_rootSet_of_simple_bijection h hpos hinto honto (ns t) (hnsmk t)
  have hcst : ∀ t : Fin m, ∃ c' : fam.M ((Fin.cons I J : Fin (m + 1) → _) t.succ) ⟶
      fam.M ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.castSucc),
      IsWeylConjugation (fam.p _) (fam.l _) (fam.p _) (fam.l _) (ns t).val c' :=
    fun t => fam.exists_isWeylConjugation_of_image (ns t) (himage t)
  choose cst hcst using hcst
  -- Retractions and Levi decompositions.
  have hret : ∀ Jx : StandardIndex F G fam.i fam.ν, ∃ πx : fam.P Jx ⟶ fam.M Jx,
      fam.l Jx ≫ πx = 𝟙 _ ∧ IsIso (subgroupMultiplication (fam.l Jx) (fam.iU Jx)) := by
    intro Jx
    have : IsIso (subgroupMultiplication (fam.l Jx) (fam.iU Jx)) :=
      Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication (fam.rootPresentation Jx)
        fam.connectedReductive (fam.isUnipotentRadical Jx)
    exact ⟨leviRetraction (fam.l Jx) (fam.iU Jx) (fam.isUnipotentRadical Jx).1.isNormal,
      levi_comp_leviRetraction _ _ _, this⟩
  choose πr hπr hmult using hret
  -- Partial composites.
  let Wn : Fin (m + 1) → normalizerPoints fam.i := Fin.induction 1 (fun t Wt => ns t * Wt)
  have hWnsucc : ∀ t : Fin m, Wn t.succ = ns t * Wn t.castSucc := fun t => rfl
  let C : ∀ t : Fin (m + 1),
      fam.M ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t) ⟶ fam.M I :=
    Fin.induction (𝟙 (fam.M I)) (fun t Ct => cst t ≫ Ct)
  have hWC : ∀ t : Fin (m + 1), IsWeylConjugation (fam.p I) (fam.l I)
      (fam.p ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t))
      (fam.l ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t))
      (Wn t).val (C t) := by
    intro t
    induction t using Fin.induction with
    | zero => exact isWeylConjugation_one_id
    | succ t ih => exact ih.comp (hcst t)
  have hmaps : ∀ t : Fin (m + 1), ∀ β ∈ I.val, weylAction fam.i (Wn t) β ∈
      ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t).val := by
    intro t
    induction t using Fin.induction with
    | zero =>
      intro β hβ
      change weylAction fam.i 1 β ∈ I.val
      rw [map_one]
      exact hβ
    | succ t ih =>
      intro β hβ
      rw [hWnsucc, map_mul, LinearEquiv.mul_apply, ← himage t]
      exact Set.mem_image_of_mem _ (ih β hβ)
  have hWnmk : ∀ t : Fin (m + 1), (QuotientGroup.mk (Wn t) : relativeWeylGroup fam.i) = xs t := by
    intro t
    induction t using Fin.induction with
    | zero => exact hxs0.symm
    | succ t ih => rw [hWnsucc, QuotientGroup.mk_mul, ih, hnsmk, (hstep t).2.1]
  -- The composite differs from `n` by a rational point of `M_I`.
  have hlastI : (Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) (Fin.last m) = I' :=
    Subtype.ext (by rw [hval, hlast, hIM])
  have hcent : (n'⁻¹ * Wn (Fin.last m)).val ∈ centralizerPoints fam.i := by
    have he : (QuotientGroup.mk n' : relativeWeylGroup fam.i) =
        QuotientGroup.mk (Wn (Fin.last m)) := by
      rw [hn'mk, hWnmk, hxslast]
    exact Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp he)
  have hy : n.val⁻¹ * (Wn (Fin.last m)).val ∈ standardLeviPoints fam.i fam.ν I.val := by
    have e : n.val⁻¹ * (Wn (Fin.last m)).val =
        (m₀.val)⁻¹ * (n'⁻¹ * Wn (Fin.last m)).val := by
      change n.val⁻¹ * (Wn (Fin.last m)).val =
        (m₀.val)⁻¹ * ((n.val * (m₀.val)⁻¹)⁻¹ * (Wn (Fin.last m)).val)
      group
    have h2 : m₀.val ∈ standardLeviPoints fam.i fam.ν I.val := hIL ▸ hm₀
    have h3 : (n'⁻¹ * Wn (Fin.last m)).val ∈ standardLeviPoints fam.i fam.ν I.val :=
      hIL ▸ centralizerPoints_le_levi fam.i fam.ν IL hcent
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ h2) h3
  obtain ⟨z, hz⟩ := (fam.mem_standardLeviPoints_iff I _).mp hy
  have hWz : (Wn (Fin.last m)).val = n.val * (z ≫ (fam.l I ≫ fam.p I).hom.hom) := by
    rw [hz, mul_inv_cancel_left]
  -- Assembly.
  refine ⟨m, J, fun t => (ns t).val, cst, fun t => (Wn t).val, C,
    fun t => πr ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t), hlastI, rfl,
    rfl, fun t => ⟨rfl, rfl⟩, fun t => hπr _, fun t => hmult _, hcst, fun t => ?_, ⟨z, hWz⟩⟩
  · have ha := (as t).property
    have haK : (as t).val ∉
        ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.castSucc).val := by
      rw [hval]
      exact fun hmem => (hstep t).1.1 ((val_mem_rootSet fam.i fam.ν _ _).mp hmem)
    let S : StandardIndex F G fam.i fam.ν :=
      ⟨rootSet fam.i fam.ν (insert (as t) (Ls t.castSucc)), rootSet_subset fam.i fam.ν _⟩
    have hS : S.val = insert (as t).val
        ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.castSucc).val := by
      rw [hval]
      exact rootSet_insert _ _
    have hL'S : ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.succ).val ⊆
        S.val := by
      rw [hval]
      exact (rootSet_subset_iff fam.i fam.ν _ _).mpr (hstep t).1.2.1
    refine ⟨(as t).val, S, ha, haK, hS, hL'S, hns t, ?_⟩
    -- The step root pulls back to a root inverted by `n`.
    have hmk : (QuotientGroup.mk ⟨(Wn t.castSucc).val, (Wn t.castSucc).property⟩ :
        relativeWeylGroup fam.i) = xs t.castSucc := hWnmk t.castSucc
    have hlt := length_lt_simple_mul_mul_of_reducedSteps cs hstep hxu t
    have hpos : schemeWeylCharacterAction fam.i
        (QuotientGroup.mk ⟨(Wn t.castSucc).val, (Wn t.castSucc).property⟩ * u)⁻¹ (as t).val ∈
          positiveRelativeRoots fam.i fam.ν := by
      rw [hmk]
      apply (h.2.2.1 _ _).mp
      rw [cs.length_inv, show (xs t.castSucc * u)⁻¹ * cs.simple (as t) =
        (cs.simple (as t) * (xs t.castSucc * u))⁻¹ by
          simp only [mul_inv_rev, cs.inv_simple, mul_assoc],
        cs.length_inv]
      exact hlt
    have hinv : schemeWeylCharacterAction fam.i
        ((QuotientGroup.mk n : relativeWeylGroup fam.i) *
          (QuotientGroup.mk ⟨(Wn t.castSucc).val, (Wn t.castSucc).property⟩ * u)⁻¹) (as t).val ∉
          positiveRelativeRoots fam.i fam.ν := by
      rw [hmk, hx₀, show x * u * (xs t.castSucc * u)⁻¹ = x * (xs t.castSucc)⁻¹ by group]
      intro hp
      have h1 := (h.2.2.1 _ _).mpr hp
      have h2 := (hstep t).2.2.2
      omega
    exact fam.exists_invertedRoot_weylParameter n (Wn t.castSucc).property (hWC t.castSucc)
      (hπr _) (hmaps t.castSucc) ha haK hustab hpos hinv

/-- **Decomposition into elementary symmetries with inverted step roots** (Bernstein–Lapid §8.6,
Mœglin–Waldspurger I.1.8, II.1.6). -/
theorem intertwiningInvertedElementaryChain : IntertwiningInvertedElementaryChainStatement.{u} := by
  intro F _ _ G _ _ _ fam _ _ _ K hK I I' n c proj _ hw hproj
  obtain ⟨m, J, ws, cs, W, C, projs, hlast, hW0, hC0, hrec, hret, hmuls, hws, hsteps, z, hz⟩ :=
    intertwiningInvertedElementaryChainGeometry F G fam I I' n c hw
  let L : Fin (m + 1) → StandardIndex F G fam.i fam.ν := Fin.cons I J
  have hWC (t : Fin (m + 1)) : IsWeylConjugation (fam.p I) (fam.l I)
      (fam.p (L t)) (fam.l (L t)) (W t) (C t) := by
    induction t using Fin.induction with
    | zero =>
      rw [hW0, hC0]
      exact isWeylConjugation_one_id
    | succ t ih =>
      rw [(hrec t).1, (hrec t).2]
      exact ih.comp (hws t)
  refine ⟨m, J, ws, cs, W, C, projs, hlast, hW0, hC0, hrec, hret, hmuls, hws, ?_, ?_⟩
  · intro t
    obtain ⟨a, S, ha, haL, hS, hL'S, hwS, hinv⟩ := hsteps t
    exact ⟨_, fam.restrict_simple_mem_unipotentRoots ha haL, ⟨0, fun mu nu _ _ hnu ψ g =>
      fam.intertwiningOperator_add_of_rootFunctional_eq_zero hK ha hS hL'S hwS (hws t)
        (hret _) ψ mu nu hnu g⟩, hinv⟩
  · exact ⟨0, fun mu _ ψ hψ g => fam.intertwiningOperator_eq_of_eq_mul_levi hK hlast.symm hw
      (hWC (Fin.last m)) hproj (hret _) z hz ψ hψ mu g⟩

end Langlands.Global
