# Realizing local torus classes by an inner form

In Arthur, *A stable trace formula III*, §7, proof of Lemma 7.2,
p. 100, the construction of a global form uses local classes in the
adjoint group. `TorusAdjointFormStatement` treats the case in which
these classes come from a torus and agree under the comparison of
torus pairings. The multiplicity here is taken for the torus lift.
Its order can exceed the order of its image in adjoint cohomology.

Let $q:G\to A$ be an adjoint quotient over a number field $F$. Take a
torus $T$ over $F$ with a homomorphism $i:T\to A$, and a Galois
extension $E/F$ splitting $T$. Fix a finite set $S$ of finite places
with a unique prolongation each to $E$. Take $u\in S$ and a class
$x\in H^1(F_u,T)$ whose order divides $|S|$. All cocycles use the
discrete topology on their coefficient groups.

There are a locally constant cocycle $a$ of $\Gamma_F$ in $A(\bar F)$,
a connected reductive $F$-group $H$ and an isomorphism
$e:H_{\bar F}\to G_{\bar F}$ realizing the action twisted by $a$ as
in `IsAdjointTwist`. This same cocycle has the following properties.

* At $u$ its restriction is the image under $i$ of a representative
  of $x$.
* At each $v\in S$ its restriction is the image of a representative
  of a torus class $y_v$ satisfying `SameTorusValues` with $x$. Thus
  the local pairings agree on every globally fixed dual point.
* At every finite place outside $S$ and every real place the
  restriction of $a$ is a coboundary.

`IsTorusComponent` uses the decomposition map for the standard
embedding $\bar F\hookrightarrow\overline{F_v}$ and that same
embedding on the coefficient points. It asks for equality of the
restricted cocycle with the image of a suitable representative,
so it determines the corresponding local cohomology class.

The construction uses the global torus cocycle of `TorusTwistCopies`
and descent along the adjoint action. It requires the input map $i$
and torus class $x$. It does not assert that a prescribed adjoint
class admits such a lift, nor that an auxiliary Levi or a prescribed
torus embedding in the inner form has been realized.
