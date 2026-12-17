# Intermediate extension as a functorial image

`Langlands.Geometry.Perverse.intermediateExtension` proves
[`IntermediateExtensionStatement`](IntermediateExtension.md). Let
$L\dashv J\dashv R$ with $J:C\to D$ between abelian categories. Write
$\eta,\varepsilon$ for the unit and counit of the first adjunction and
$\eta',\varepsilon'$ for those of the second. The hypotheses make
$\eta$ and $\varepsilon'$ invertible, so $L$ and $R$ are fully faithful.

## The comparison and its normalization

`Adjunction.Triple.leftToRight` gives the natural transformation
$$
c_Y\colon LY\xrightarrow{\eta'_{LY}} RJLY
     \xrightarrow{R(\eta_Y^{-1})} RY.
$$
Naturality of $\varepsilon'$ and the triangle identity give
$\varepsilon'_Y\circ J(c_Y)\circ\eta_Y=1_Y$ in `comparison_normalized`.
This realizes the normalized comparison of Beilinson, Bernstein and Deligne,
*Faisceaux pervers* (1982), 1.4.21(b), pp. 53–54. As in Definition 1.4.22,
`intermediateExtensionFunctor` takes its image. Concretely, `comparisonArrow`
sends a map in $D$ to the naturality square of $c$ in the arrow category
of $C$. Composing with the image functor `im` gives $I$. Functoriality of
the image factorization gives natural maps $L\xrightarrow{\pi}I\xrightarrow{\iota}R$,
componentwise epic and monic respectively, with $\iota_Y\circ\pi_Y=c_Y$.

Since $J(c_Y)$ is invertible, $J(\iota_Y)$ is epic. It is monic because
$J$ is a right adjoint, hence invertible in $D$. Composing it with
$\varepsilon'_Y$ gives `intermediateRestrictIso`, a natural isomorphism
$JI\simeq 1_D$. In particular $I$ is faithful. For fullness, given
$f:IX\to IY$, full faithfulness of $JI$ gives $g:X\to Y$ with
$J(Ig)=Jf$. Then $\iota_Y\circ Ig$ and $\iota_Y\circ f$ have equal
adjoints under $J\dashv R$. Cancel $\iota_Y$ to obtain $Ig=f$.

## The boundary condition

In the spirit of BBD 1.4.17.1 and 1.4.25, pp. 52 and 55, use the kernel
of $J$ for the boundary. Suppose $JZ=0$. A map $Z\to IY$, composed with
$\iota_Y$, corresponds to a map $JZ\to Y$ and must vanish. Dually, a map
$IY\to Z$ vanishes after precomposition with $\pi_Y$. Cancellation gives
`NoBoundary J (I.obj Y)`.

Conversely, suppose $X$ satisfies `NoBoundary`. If $Jf=0$, then
$J(\operatorname{im} f)=0$ by `imageKilled`. Indeed, apply $J$ to the
image factorization and cancel the resulting epimorphism and monomorphism,
which $J$ preserves by its two adjunctions. Thus if $f$ starts or ends at
$X$, the map between $X$ and the image vanishes, so $f=0$. By testing
zero composites, an arrow into $X$ is epic if its restriction is epic,
and an arrow out of $X$ is monic if its restriction is monic.

The triangle identities give these tests for $\varepsilon_X$ and
$\eta'_X$ respectively. Their composite is $c_{JX}$ by `leftToRight_app_obj`.
Every epimorphism in $C$ is strong, so this is another image factorization.
Uniqueness of images yields $X\simeq I(JX)$.

## Simplicity

`simple_restrict_iff` treats the case of nonzero restriction in BBD
1.4.26, p. 55. If $X$ satisfies `NoBoundary` and $JX$ is simple, a nonzero
monomorphism into $X$ restricts to a nonzero monomorphism, hence an
isomorphism. By the preceding test it is epic, hence invertible. Also $X$
is nonzero since $JX$ is nonzero. This proves simplicity of $X$.

Conversely, if $X$ is simple and $JX$ is nonzero, any nonzero map into
or out of $X$ is epic or monic respectively. Preservation of these
properties by $J$ excludes nonzero maps from or to objects killed by
$J$. For a nonzero monomorphism $f:Y\to JX$, its adjoint $g:LY\to X$
is nonzero and hence epic. Then $f=J(g)\circ\eta_Y$ is epic as well,
so it is invertible. This proves simplicity of $JX$. Applying the
criterion to $IY$ and using $JIY\simeq Y$ gives preservation of simple
objects by $I$.
