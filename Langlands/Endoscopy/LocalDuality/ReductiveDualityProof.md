# Local duality for quasi-split groups via the algebraic fundamental group

`Langlands.Endoscopy.LocalDuality.reductiveDuality` proves
[`ReductiveDualityStatement`](ReductiveDuality.md). Let $F$ be a nonarchimedean
local field of either characteristic, $K$ a separable closure and
$\Gamma=\operatorname{Gal}(K/F)$. For a quasi-split group $G$ over $F$, write
$X_G$ for the classes in $H^1(F,G)$ admitting a locally constant representative.
Put $M=\pi_1(G)$ and $A_G=(M_\Gamma)_{\mathrm{tors}}$, written multiplicatively
in Lean. The proof gives the four inputs of
[`reductiveDualityReduction`](ReductiveDualityReductionProof.md).

## The natural injection

The proof of `hinv` applies [`reductiveInvariant`](ReductiveInvariantProof.md)
to ten results. The first six give the invariant on a connected reductive
group $H$ with simply connected derived group. For the cocenter projection
$q:H\to D=H/H_{\mathrm{der}}$, `cocenterClasses` gives a bijection
$A_H\to A_D$ and `cocenterH1` gives an injection $X_H\to X_D$. The proof
supplies `localCocycleComparison` for the latter theorem's comparison premise.
By [`torusDuality`](TorusDualityProof.md) and `torusFundamental`, the torus
class map for $D$ identifies $X_D$ with $A_D$. Thus the image of a class under
$q$ determines a unique element of $A_H$. The theorem `cocenterInvariant`
shows that it satisfies the tests against every morphism to a torus and
separates classes.

The last four results allow descent along a z-extension $p:H\to G$.
Using `regularZExtension`, `zExtensionLift` gives a single extension to
which any given pair of classes lifts. Push the invariant of a lift forward
by $A(p)$. The common refinement in `zExtensionRefinement` makes this value
independent of the lift and extension and gives naturality under group
homomorphisms. Since `zExtensionClasses` makes $A(p)$ injective, equal
values for the two classes imply equal invariants upstairs, hence equal
classes downstairs. This gives a natural injection with graph
`HasReductiveInvariant`, agreeing on tori with the torus class map.

## Surjectivity and duality

For `hsurj` the proof takes the second conclusion of
[`ellipticProjection`](EllipticProjectionProof.md) applied to `torusFundamental`.
For quasi-split $G$, [`localEllipticTorus`](EllipticTorusProof.md) supplies an
elliptic maximal torus $i:T\hookrightarrow G$. Ellipticity lets each element
of $A_G$ lift to a torsion coinvariant of $X_*(T_K)$. Torus duality realizes
that lift by a class $y\in X_T$. By the torus normalization and naturality in
`hinv`, the invariant of $i_*y$ is the prescribed element of $A_G$.

The final reduction combines `hinv` and `hsurj` into the unique bijection
$d_G:X_G\simeq A_G$ satisfying `IsReductiveClassMap`. The unit class of a
maximal torus maps to the neutral class of $G$ and has invariant $1$. Thus
$d_G$ takes precisely the neutral class to $1$. Transport gives $X_G$ an
abelian group law. For every homomorphism $f:G\to H$ of quasi-split groups,
$d_H(f_*x)=A(f)(d_G(x))$, so $f_*$ preserves multiplication.

The integral module $M$ is finitely generated as a quotient of the
cocharacter lattice of a maximal torus. Applying
[`componentDuality`](ComponentsProof.md) gives finiteness of $A_G$, hence
of $X_G$, and of the component group of the fixed dual centre in the
character module model. It identifies that component group with the
characters of $A_G$. Precomposition with $d_G$ gives the required isomorphism
$$
 e_G:\pi_0\bigl(\operatorname{Hom}(M,\mathbb C^\times)^\Gamma\bigr)
 \simeq \operatorname{Hom}(X_G,\mathbb C^\times),\qquad
 e_G([\kappa])(x)=\bar\kappa(d_G(x)),
$$
where $\bar\kappa$ is the descent of $\kappa$ to coinvariants restricted to
$A_G$. Every component has a representative, so this formula determines
$e_G$ uniquely.
