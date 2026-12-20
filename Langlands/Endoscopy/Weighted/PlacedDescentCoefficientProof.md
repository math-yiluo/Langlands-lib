# The inputs of the descent coefficient from the placed diagram

`Langlands.Endoscopy.Weighted.placedDescentCoefficient` proves
[`PlacedDescentCoefficientStatement`](PlacedDescentCoefficient.md) for every
`DescentCorootData` $c$. The calculation is that of J.-L. Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §6.3, pp. 164–170, (17), (19)
and (20), in the character coordinates described just after (20) on p. 170
(`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).
The proof assembles the theorems `placedFixedCenter`,
`descentCorootAnnihilators`, `standardCorootMatching`,
`corootCharacterImages`, `dualNeutralAnnihilator` and `fixedCenterIndices`;
it contains no new group or lattice computation.

## The conditional theorem

`placedDescentCoefficient_of` derives the statement for $c$ from two further
statements:

- `PlacedFixedCenterStatement iL sL`, of which only the second clause is
  used: the placed fixed centre $L^\epsilon$ is the annihilator of the integral
  fixed equations `iL.fixedEquations sL`;
- `DescentCorootAnnihilatorsStatement c`: the evaluation
  $e$ = `iE.fixedEvaluation sE` is injective with image
  $T_0$ = `dualNeutral D (iE.fixedCenter sE)`, and it maps $S_1^\perp$ onto
  $L^\epsilon\cap T_0$ and $S_2^\perp$ onto
  $\widehat\tau^{-1}(\bar L_s)\cap T_0$.

`placedDescentCoefficient` applies it with `placedFixedCenter iL sL` and
`descentCorootAnnihilators c`.

Let $P$ be a `FixedCenterDiagram` on `DualTorus D` and `DualTorus Dbar`
satisfying the hypotheses of the statement, and let $d\ne 0$. The proof of
`placedDescentCoefficient_of` proceeds as follows.

### The orbit type and the injection

`standardCorootMatching` applied to the field `c.standard` gives a finite type
$\Omega$ and a `SimpleCorootMatching`; `Fintype.ofFinite` turns finiteness into
a `Fintype` instance. `corootCharacterImages`, applied to the datum `E`, the
action `(basedAutomorphisms E.datum E.base).subtype.comp sE`, the maps
$a=e_1$ and $b=q_E\,f\,e_2$, and the fields `inj₁`, `action₁`, `levi` and
`pullback` of $c$, gives the injection of $S_1+S_2$ into
`B.YQ ⧸ M.relations` carrying $S_1,S_2$ onto `M.S₁`, `M.S₂`. Its images
`image E s A a` and `image E s B b` are by definition `c.S₁` and `c.S₂`.

### The two intersections

Rewriting with the hypotheses $P.M_\epsilon$ = `iE.fixedCenter sE`,
$P.L_\epsilon$ = `iL.fixedCenter sL`, $P.\bar L_s$ = `iH.fixedCenter sH`,
$P.\tau$ = `dualProjection f` and $P.T_0$ = `dualNeutral D P.Mε`, the four
assertions of `DescentCorootAnnihilatorsStatement c` become
$$
e\ \text{injective},\qquad e(\text{all})=P.T_0,\qquad
e(S_1^\perp)=P.B=L^\epsilon\cap T_0,\qquad
e(S_2^\perp)=P.A=\tau^{-1}(\bar L_s)\cap T_0 .
$$

### Finiteness of $[L^\epsilon:U]$

By hypothesis $P.U$ = `dualNeutral D P.Lε`, and by
`PlacedFixedCenterStatement` $L^\epsilon$ is the annihilator of
`iL.fixedEquations sL`. The second clause of `dualNeutralAnnihilator` for this
lattice says that the identity component of an annihilator has finite index in
it, so `P.U.relIndex P.Lε ≠ 0`.

### The diagram calculation

With this and the three nonzero indices assumed in the statement,
`fixedCenterIndices` gives $U\le A$, $U\le B$, finiteness of $[A:U]$ and
$[B:U]$, and for the given $d$ the facts $c_J(d)\ne 0$ and
$$
\frac{c_I(d)}{c_J(d)}=[A:U]^{-1}[B:U].
$$

### Transport by the injective evaluation

Put $K=e^{-1}(U)$. Since $T_0=VU$ by the field `T₀_eq`, $U$ lies in the image
of $e$, so `Subgroup.map_comap_eq_self` gives $e(K)=U$. Because $e$ is
injective, `Subgroup.comap_map_eq_self_of_injective` rewrites
$S_1^\perp=e^{-1}(B)$ and $S_2^\perp=e^{-1}(A)$; the inclusions
$K\le S_1^\perp$ and $K\le S_2^\perp$ then follow from $U\le B$ and
$U\le A$ by monotonicity of preimages. `Subgroup.relIndex_comap` gives
$$
[S_1^\perp:K]=[B:U],\qquad [S_2^\perp:K]=[A:U],
$$
and `Subgroup.isFiniteRelIndex_comap_iff` transfers the finiteness of these
indices. Finally `dualIndexRatio c.S₁ c.S₂ K` is by definition
$[S_2^\perp:K]^{-1}[S_1^\perp:K]$ in $\mathbf Q$; after the two index
equalities, its image in $\mathbf R$ is $[A:U]^{-1}[B:U]$, the ratio
computed above.
