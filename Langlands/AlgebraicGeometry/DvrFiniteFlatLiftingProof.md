# Proof: uniform lifting into a finite flat scheme with étale generic fibre

This module proves `Langlands.AlgebraicGeometry.DvrFiniteFlatLiftingStatement.{u}` at every
universe level `u`:

```lean
theorem Langlands.AlgebraicGeometry.dvrFiniteFlatLifting :
    DvrFiniteFlatLiftingStatement.{u}
```

It is `dvrFiniteFlatLifting_of_inputs` applied to the Library proofs
`Langlands.CommutativeAlgebra.dvrIntegralDiagonal` (module
`Langlands.CommutativeAlgebra.DvrIntegralDiagonalProof`) and
`Langlands.CommutativeAlgebra.adicAlgHomLifting` (module
`Langlands.CommutativeAlgebra.AdicAlgHomLiftingProof`). The auxiliary declarations live in
the namespace `Langlands.AlgebraicGeometry.DvrFiniteFlatLifting`; the main one takes the two
input statements as hypotheses:

```lean
theorem dvrFiniteFlatLifting_of_inputs (hDiag : DvrIntegralDiagonalStatement.{u, u, u})
    (hAdic : AdicAlgHomLiftingStatement.{u, u, u}) : DvrFiniteFlatLiftingStatement.{u}
```

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Statement proved

Let $R$ be a complete discrete valuation ring with maximal ideal $I$ and fraction field
$K$. Let $p:X\to\operatorname{Spec}R$ be finite and flat with étale base change to $K$.
For $j\in\mathbb N$ write $Y_j=\operatorname{Spec}(R/I^{j+1})\times_{\operatorname{Spec}R}Y$.
For each $m$ there are $m\le n<N$ with the following property. Let
$q:Y\to\operatorname{Spec}R$ be finite and flat, and let $F:Y_N\to X$ be an $R$-morphism.
Then there is a unique $R$-morphism $g:Y\to X$ that agrees with $F$ after every test
morphism $Z\to Y_N$ whose structure map factors through $\operatorname{Spec}(R/I^{n+1})$.
The constants are $n=m+d$ and $N=n+d+1$, where $d$ depends only on $X$ and a chosen
uniformizer.

The statement and its origin, Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.5,
printed pp. 43–44, Lemma 3.5.2 (`ngo-2010-fundamental-lemma-published`), are on the page of
`Langlands.AlgebraicGeometry.DvrFiniteFlatLifting`.

## Inputs

The proof combines two statements of the Library, taken as hypotheses of
`dvrFiniteFlatLifting_of_inputs` and discharged in `dvrFiniteFlatLifting` by their Library
proofs `dvrIntegralDiagonal` and `adicAlgHomLifting`, both instantiated at the single
universe `u`.

- `Langlands.CommutativeAlgebra.DvrIntegralDiagonalStatement`: a finite flat algebra $A$
  over a discrete valuation ring, formally unramified over the fraction field, has an
  integral diagonal for some exponent $d$ of any uniformizer $t$
  (`HasIntegralDiagonal R A t d`).
- `Langlands.CommutativeAlgebra.AdicAlgHomLiftingStatement`: if $A$ is projective over $R$
  with an integral diagonal of exponent $d$ at $t$, and $C$ is a $tC$-adically complete
  $R$-algebra on which $t$ acts injectively, then for $k>d$ every $R$-algebra map
  $A\to C/t^{k+d}C$ has a unique lift $A\to C$ with the same reduction modulo $t^k$.

## Proof

Steps 1–6 work with an arbitrary commutative ring $R$ and an ideal $J$ of $R$, writing
$Y_j=\operatorname{Spec}(R/J^{j+1})\times_{\operatorname{Spec}R}Y$; step 7 takes $J=I$.

1. **Thickenings.** `quotientTransition` is the closed immersion
   $\operatorname{Spec}(R/J^{n+1})\to\operatorname{Spec}(R/J^{N+1})$ for $n\le N$, and
   `thickeningInclusion` is the induced map $Y_n\to Y_N$ over $Y$. The instance
   `mono_quotientMap` records that $\operatorname{Spec}(R/J^{n+1})\to\operatorname{Spec}R$
   is a monomorphism.

2. **Agreement on the thickening.** `agreement_iff` shows that the universal test in the
   statement is equivalent to the single equation
   $g\circ\mathrm{pr}_Y\circ\iota=F\circ\iota$ on $Y_n$, where $\iota:Y_n\to Y_N$ and
   $\mathrm{pr}_Y:Y_N\to Y$ is the projection. One direction applies the test to $\iota$,
   whose structure map factors through level $n$ by construction. Conversely, a test map
   $z:Z\to Y_N$ with a factorization $b$ of its structure map through level $n$ lifts to
   $w:Z\to Y_n$ by the pullback property. Then $\iota\circ w=z$, because both have the
   same composite with $\mathrm{pr}_Y$, which is a monomorphism as a base change of the
   monomorphism $\operatorname{Spec}(R/J^{N+1})\to\operatorname{Spec}R$. The equation on
   $Y_n$ composed with $w$ gives the equation after $z$.

3. **Affine models.** A finite morphism is affine, so $X$ and $Y$ are affine.
   `exists_algebra_model` writes an affine $R$-scheme as $\operatorname{Spec}A$ for an
   $R$-algebra $A$ (the global sections with the algebra structure from the structure
   map), compatibly with the structure morphisms. Through such a model,
   `moduleFinite_of_isFinite` and `moduleFlat_of_flat` turn finiteness and flatness of the
   structure map into `Module.Finite R A` and `Module.Flat R A`, and
   `formallyUnramified_of_etale` turns étaleness of the base change to $K$ into
   `Algebra.FormallyUnramified K (K ⊗[R] A)`. The last uses the Mathlib isomorphism
   `pullbackSpecIso` between the fibre product of spectra and the spectrum of the tensor
   product.

4. **Thickenings of an affine model.** `exists_thickeningIso` identifies $Y_k$ with
   $\operatorname{Spec}(C/L)$ for $L=J^{k+1}C$, compatibly with the projection to
   $Y\cong\operatorname{Spec}C$. It composes the Library isomorphism
   `Langlands.AlgebraicGeometry.affineQuotientPullbackIso` with the change of the second
   factor along $Y\cong\operatorname{Spec}C$. For $J=(t)$ the ideal $L$ is
   $(t)^{k+1}$ in $C$.

5. **Algebra maps.** `exists_algHom_of_spec` shows that a morphism
   $\operatorname{Spec}B\to\operatorname{Spec}A$ over $\operatorname{Spec}R$ is
   $\operatorname{Spec}$ of an $R$-algebra map $A\to B$, using that $\operatorname{Spec}$
   is fully faithful. `existsUnique_algHom_lift` restricts an $R$-algebra map
   $\psi:A\to C/t^{N+1}C$ to precision $n+1+d\le N+1$ and applies
   `AdicAlgHomLiftingStatement` with $k=n+1>d$. It returns the unique $R$-algebra map
   $A\to C$ whose reduction modulo $t^{n+1}$ equals that of $\psi$.

6. **The lifting problem for models.** `existsUnique_lift_of_models` takes models
   $X\cong\operatorname{Spec}A$ and $Y\cong\operatorname{Spec}C$ and an $R$-morphism
   $F:Y_N\to X$. Through step 4, $F$ becomes an $R$-morphism
   $\operatorname{Spec}(C/t^{N+1}C)\to\operatorname{Spec}A$, hence by step 5 an $R$-algebra
   map $\psi$. Every $R$-morphism $Y\to X$ is
   $\operatorname{Spec}\gamma$ for an $R$-algebra map $\gamma:A\to C$, again by step 5. The
   identification of $\iota$ with $\operatorname{Spec}$ of the reduction
   $C/t^{N+1}C\to C/t^{n+1}C$ shows that the equation on $Y_n$ for
   $\operatorname{Spec}\gamma$ holds exactly when $\gamma$ and $\psi$ have the same
   reduction modulo $t^{n+1}$. Step 5 then gives existence and uniqueness.

7. **Conclusion.** `dvrFiniteFlatLifting_of_inputs` chooses a uniformizer $t$, so that
   $I=(t)$ (`IsDiscreteValuationRing.irreducible_iff_uniformizer`), and a model $A$ of $X$.
   `DvrIntegralDiagonalStatement` gives $d$ with `HasIntegralDiagonal R A t d`. The algebra
   $A$ is free over the local ring $R$ (`Module.free_of_flat_of_isLocalRing`), hence
   projective. It sets $n=m+d$ and $N=m+d+d+1$. For a finite flat $Y$ with model $C$:
   - $t$ acts injectively on $C$, because $C$ is flat and $t\ne0$
     (`Module.Flat.isSMulRegular_of_nonZeroDivisors`);
   - $C$ is $tC$-adically complete: a finite module over the complete Noetherian ring $R$
     is $I$-adically complete (`IsAdicComplete.of_module_finite`), and completeness for
     $I$ acting on $C$ is completeness for the extended ideal $IC=tC$
     (`IsAdicComplete.map_algebraMap_iff`).

   Step 6 then solves the problem with agreement on $Y_n$, which is the agreement in the
   statement by step 2.

8. **Final theorem.** `dvrFiniteFlatLifting` supplies `dvrIntegralDiagonal` and
   `adicAlgHomLifting` as the two hypotheses of `dvrFiniteFlatLifting_of_inputs`.
