# Proof of the single-block sources of signed GL cycles

The theorem `Langlands.Endoscopy.Tempered.glCycleSource` proves
`Langlands.Endoscopy.Tempered.GLCycleSourceStatement` in all its universes. The
statement has two parts, a numerical one about proper Levis of the split even
index and the main implication producing `IsGLCycle`. No transfer, matching
theory or composite identity is constructed: the twisted alternatives use the
extensions given by `Langlands.Endoscopy.Tempered.principalBlock` and
`Langlands.Endoscopy.Tempered.compositeBlock`, the proofs of
`PrincipalBlockStatement` and `CompositeBlockStatement`.

## One-block Levis for the widths of a completed flag

`splitEven_singleBlock` treats the first part. Let $m>0$, let $c$ be a set of
cuts of $\{1,\dots,m\}$ and let $j$ be an end of the completed flag
$c' = $ `c.finish`, whose ends are those of $c$ together with $m+1$. The width
of $j$ is $n=j-s$, where $s$ is the start of the block ending at $j$.
By `Langlands.Endoscopy.SplitBC.LeviBlocks.start_lt` we have $s<j$, so $n>0$.
The field `bounds` of $c'$ gives $j\le m+1$, so $n\le m+1$.

The proper Levi of `Index.splitEven (m + 1)` has residual
`Index.splitEven (m + 1 - n)` and block list $[n]$. Its fields are checked as
follows.

* Both indices are split even, with the same discriminant `none`, so `same`
  holds by `rfl`.
* The list $[n]$ is nonempty, and its only entry $n$ is positive.
* The degrees satisfy $2(m+1)=2(m+1-n)+2n$ because $n\le m+1$. This is
  `balance`.
* For `boundary`, suppose the residual equals `splitEven 0`. Injectivity of
  the constructor `Index.evenO` gives $m+1-n=0$, so $n=m+1\ge 2$ since $m>0$.
  Hence the head of $[n]$ is not $1$.

## The extension supplied by a single-block source

`extension_of_blockCharacterSource` takes a proper Levi $M$ of $G$, a member $n$
of its block list, lower-degree ECR1, and a single-block source
`IsBlockCharacterSource D n σ hσ t μ π ha U χ Single`. It produces an extension
$T$ of $\pi$ for $\theta=$ `cycleTwist σ hσ n t` with four properties:

1. $T$ is the identity when $t=0$;
2. every $(U,\chi)$-functional $\ell$ of $\pi$ satisfies $\ell\circ T=\ell$;
3. the relation `Single` is total;
4. `Single f z` implies that the twisted distribution of $T$ for $\mu$ takes
   the value $z$ at $f$.

The three alternatives of the source are treated separately.

* **Zero sign.** Here $t=0$ and `Single f z` says that the distribution
  character of $\pi$ takes the value $z$ at $f$. Unfolding `cycleTwist` gives
  $\theta=$ `MulEquiv.refl`, and $T$ is `Representation.Equiv.refl π`. Its
  linear map is the identity. Property 2 is `LinearMap.comp_id`, and totality
  holds with $z$ the distribution character at $f$. The identity is the unit of
  `Module.End`, so `BaseChange.twistedDistribution_one` identifies the twisted
  distribution of $T$ with the distribution character of $\pi$. This gives
  property 4.
* **Nonzero sign, principal datum.** Here $\theta=$ `glTwist σ n hσ`. The source
  provides a key $y$ of degree $n$ with tempered parameter and a chart
  $\alpha$. It also provides an equivalence $e_\pi$, a surjection $q$ onto
  $\pi$ from a representation with a unique Whittaker line, a Whittaker
  normalized operator, and existence of principal matches. Finally it gives
  the identity `Single = PrincipalMatch D y α`. These are exactly the
  hypotheses of `PrincipalBlockStatement` for $M$, $n$ and the given
  lower-degree ECR1, and `principalBlock` returns an extension $A$ of $\pi$ for
  `glTwist`. The conclusions of `principalBlock` give properties 2 and 4.
  Totality is `principalMatch_total`, which uses the existence of principal
  matches on every test. Property 1 holds vacuously since $t\neq 0$.
* **Nonzero sign, composite datum.** In the same way the source provides a
  `CompositeData` chart $Q$ satisfying `Q.Identity`, with existence of composite
  matches and `Single = CompositeMatch Q α`. `compositeBlock` returns the
  extension, and its conclusions give properties 2 and 4. Totality is
  `compositeMatch_total`.

In each case the proof rewrites $\theta$ in the type of the sought extension,
which is `Representation.Equiv π (π.comp θ.toMonoidHom)`, before supplying it.

## The signed cycle along the identity chart

`isGLCycle_of_extension` fills the existential of `IsGLCycle` for the product
group $H=\mathrm{GL}_n(E)^{m+1}$ with measure $\mu^{m+1}$, the automorphism
$\eta$, the subgroup $U^{m+1}$ (`cycleSubgroup U m`) and the character
`cycleCharacter U m χ`. The representation is $\tau$, and the relation is
`CycleMatch μ m Single`. The data supplied are:

* the instances on $\mathrm{GL}_n(E)$ from the hypotheses, and the Haar
  measure $\mu$;
* the chart $\alpha=$ `ContinuousMulEquiv.refl`;
* the representation $\rho=\pi$ with its admissibility, and the extension $T$;
* the subgroup $U$, the character $\chi$ and the functional $\omega$;
* the axes $U\to U^{m+1}$, $u\mapsto$ `Pi.mulSingle i u`, built as
  `MonoidHom.mulSingle` composed with the inclusion of $U$ and corestricted by
  `mulSingle_mem_cycleSubgroup`;
* the relation `Single`.

The conditions of `IsGLCycle` are then verified one by one.

* The pushforward of $\mu^{m+1}$ along the identity is $\mu^{m+1}$
  (`ContinuousMulEquiv.coe_refl`, `Measure.map_id`).
* The rotation formula for $\eta$ in the chart is the hypothesis on $\eta$.
* The equivalence of $\tau$ with the external tensor product of $m+1$ copies
  of $\pi$, composed with the identity, is the hypothesis on $\tau$.
* The axes map $u$ to `Pi.mulSingle i u` by definition. By
  `cycleCharacter_mulSingle`, the product character takes the value $\chi(u)$
  on them.
* Nonvanishing of $\omega$ and the fact that it spans the Whittaker
  functionals are hypotheses. The remaining conditions on $T$ are properties
  1–4, with property 2 used for $\ell=\omega$.
* The pullback of a test along the identity homeomorphism is the test itself,
  so the relation `CycleMatch μ m Single` agrees with its pullback by
  definition.

## Assembly

`glCycleSource` combines the two parts. The degree bound $n<\deg G$ is the
second half of `Classification.standardDescent (Quadratic W)` applied to $G$,
$M$ and $n\in$ `M.blocks`. The extension from
`extension_of_blockCharacterSource` then yields `IsGLCycle` through
`isGLCycle_of_extension`.
