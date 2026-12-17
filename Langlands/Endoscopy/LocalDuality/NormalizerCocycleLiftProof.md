# Proof of the lifting of elliptic Weyl cocycles to normalizer cocycles

`Langlands.Endoscopy.LocalDuality.NormalizerCocycleLift.normalizerCocycleLift`
proves `NormalizerCocycleLiftStatement` from
`Langlands.Endoscopy.LocalDuality.NormalizerCocycleLift`. It introduces the data
of the statement and applies `exists_normalizerCocycle`, which proves the body
of the statement for fixed data.

Notation: $F$ is a nonarchimedean local field, $K$ a separable closure,
$\Gamma=\operatorname{Gal}(K/F)$, $i:U\to H$ a maximal torus of the connected
reductive group $H$, $X=X_*(U_K)$, $P$ the root datum, $\rho$ and $w$ as in the
statement. The proof follows the route on the page of the statement: lift the
Weyl elements to the normalizer, compute the defect, and split it with
Tate–Nakayama duality, here at a finite Galois level.

## Structural input

- $i_K$ is a maximal torus of $H_K$ (`maximalTorusBaseChangeForward`), hence a
  closed immersion and a monomorphism, and $H_K$ is connected reductive
  (`IsConnectedReductive.baseChange_of_algebraicExtension`).
- $U_K$ is split (`AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure`),
  so $X$ is free (`TorusPointsTensorGalois.latticeRepresentation_free`), and the
  centralizer of $i_K$ is $U_K$ (`maximalTorusCentralizer`).

## Lifts and the twisted action

- `IsRootDatumOf.exists_isNormalizingPoint_comp_eq_coweightEquiv`
  (`Langlands.GroupScheme.Reductive.RootDatumWeylLift`) chooses, for each Weyl
  element $u$, a point $n_u\in H(K)$ normalizing $U_K$ through $\theta_u$ with
  $\theta_u\circ\nu$ equal to the coweight map of $u$.
- `twistRepresentation` makes
  $\psi(\sigma)=\operatorname{coweight}(w(\sigma^{-1})\rho(\sigma^{-1}))$ a
  representation of $\Gamma$ on $X$; multiplicativity of
  $\sigma\mapsto w(\sigma)\rho(\sigma)$ is used together with the order reversal
  of `RootPairing.Equiv.coweightEquiv` (`coweightEquiv_mul_apply`).
- Set $n'(\sigma)=\sigma(n_{w(\sigma^{-1})})$ (`rationalConjugate`) and
  $\theta'_\sigma$ the Galois transport of $\theta_{w(\sigma^{-1})}$
  (`torusAutGaloisTransport`). Then $n'(\sigma)$ normalizes $U_K$ through
  $\theta'_\sigma$ (`IsNormalizingPoint.rationalConjugate`), and
  $\theta'_\sigma\circ(\sigma\cdot\nu)=\psi(\sigma)(\nu)$, by
  `torusAction_comp_torusAutGaloisTransport` and the hypothesis on $\rho$.

## The defect

Let $t=$ `torusPoint F K i` $:K^\times\otimes X\to H(K)$
(`Langlands.GroupScheme.Rational.TensorTorusPoints`), an injective homomorphism.
By `conj_rationalConjugate_torusPoint`,
$n'(\sigma)\,\sigma(t(a))\,n'(\sigma)^{-1}=t(\sigma\otimes\psi(\sigma))(a)$,
where `tensorAction ψ σ` denotes $\sigma\otimes\psi(\sigma)$ on
$K^\times\otimes X$. The defect
$d(\sigma,\tau)=n'(\sigma)\,\sigma(n'(\tau))\,n'(\sigma\tau)^{-1}$ normalizes
$U_K$ through an automorphism acting trivially on cocharacters, by the formula
for $\theta'$ and multiplicativity of the Galois action and of $\psi$; by
`eq_refl_of_comp_hom_eq` that automorphism is the identity, so $d(\sigma,\tau)$
centralizes $U_K$, lies in $U_K(K)$ and equals $t(c(\sigma,\tau))$ for some
$c(\sigma,\tau)$ (`exists_torusPoint_eq`).

The group-theoretic lemma `defect_cocycle` then shows that $c$ is an
inhomogeneous 2-cocycle for the action `tensorAction ψ`: it uses only that $t$
is an injective homomorphism, that $\sigma\mapsto$ `rationalConjugate` is an
action, and the conjugation formula above.

## Finite level

- `GaloisCohomology.Local.exists_finiteGalois_rightInvariant` gives a finite
  Galois $L_1$ with $w$ right invariant under its fixing subgroup.
- `exists_finiteGalois_torusAction_eq` gives a finite Galois $L_2$ whose fixing
  subgroup acts trivially on $X$: $U$ splits over a finite Galois extension
  (`torusFiniteGaloisSplitting`), embedded in $K$, and
  `exists_finiteGalois_le` passes from a finite subextension to a finite
  Galois one.
- The finitely many lifts $n_u$, $u$ in the finite range of $w$, are fixed by
  the fixing subgroup of a finite subextension
  (`TwistedGeneratorReduction.exists_finite_fixing_rationalPoints`), hence of a
  finite Galois $L_3$.

With $L_0=L_1\vee L_2\vee L_3$ and its normal fixing subgroup $N_0$: $n'$ is
right invariant under $N_0$, $N_0$ fixes every $n'(\tau)$, $c$ is right
invariant under $N_0$ in both variables, and $\psi$ is trivial on $N_0$ (using
$w(1)=1$). Ellipticity of $w$ says that $\psi$ has no nonzero invariant vector.

## Splitting the defect

`exists_coboundary_tensor`, a restatement of
`GaloisCohomology.Local.exists_coboundary_of_finiteLevel`
(`Langlands.GaloisCohomology.Local.FiniteLevelCoboundary`) with the action
written as `tensorAction` (`tensor_ρ_apply`), gives a finite Galois $L$ and
$f:\Gamma\to K^\times\otimes X$, right invariant under the fixing subgroup of
$L$, with $c(\sigma,\tau)=\sigma\cdot f(\tau)-f(\sigma\tau)+f(\sigma)$. The
vanishing behind it is `unitsTensor_h2_subsingleton`
(`Langlands.GaloisCohomology.Local.EllipticTensorH2`), Tate's theorem for the
fundamental class of $E/F$.

Put $n(\sigma)=t(-f(\sigma))\,n'(\sigma)$.

- *Cocycle:* `mul_defect_coboundary` gives $n(\sigma\tau)=n(\sigma)\,\sigma(n(\tau))$.
- *Local constancy:* $n$ is right invariant under the fixing subgroup of
  $L\vee L_0$, hence locally constant
  (`GaloisCohomology.Local.isLocallyConstant_of_rightInvariant`).
- *Normalizing:* $t(-f(\sigma))$ centralizes $U_K$
  (`torusPoint_mem_centralizerPoints`), so $n(\sigma)$ normalizes $U_K$ through
  $\theta'_\sigma$ (`IsNormalizingPoint.mul`), and
  $(\sigma\cdot\nu)\circ\theta'_\sigma=\psi(\sigma)(\nu)$ is the required formula.

## Supporting lemmas in this module

- `defect_cocycle`, `mul_defect_coboundary`: the group-theoretic computations
  above, for an injective homomorphism $j:A\to G$ from an abelian group, an
  action $r$ of $\Gamma$ on $G$, and $m:\Gamma\to G$ whose twisted conjugation
  preserves $j(A)$.
- `twistRepresentation`, `twistRepresentation_apply`, `coweightEquiv_mul_apply`.
- `exists_finiteGalois_le`, `exists_finiteGalois_torusAction_eq`,
  `torusAction_comp_torusAutGaloisTransport`.
- `tensor_ρ_apply`, `tensorAction`, `exists_coboundary_tensor`.
