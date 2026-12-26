# The component map from logarithmic representatives

The theorem `Langlands.Stabilization.Descent.tamagawaComponents` proves
`TamagawaComponentsStatement` from the module
`Langlands.Stabilization.Descent.TamagawaComponents`. That statement is the
exponential form of the identification (3) in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.7.14,
pp. 911–913: the degree-zero group `D.H0` of the complex
\(X_1\to X_2\) is identified with the component group
`LocalDuality.Components ρ` of the fixed dual kernel.

Throughout, `L : LogDiagram D U V` gives the real logarithm spaces \(U,V\),
the injective period maps \(i:X_1\to U\), \(j:X_2\to V\) with discrete
images, the actions \(a_\sigma\) on \(U\) and \(b_\sigma\) on \(V\), and the
intertwining linear map \(F:U\to V\) with \(j(g(y))=F(i(y))\). The group
`L.logs` consists of the \(x\in U\) with \(a_\sigma x-x\in i(X_1)\) for all
\(\sigma\) and \(Fx\in j(X_2)\). The proof builds a homomorphism
`connecting : L.logs →+ Additive D.H0`, shows that it is surjective, shows
that it has the same kernel as \(x\mapsto\) the component of \(p(x)\), and
identifies the two quotients. The auxiliary lemmas are private and live in
the namespace `Tamagawa.LogDiagram`.

## Logarithms give cycles (`exists_cycle`, `unique_cycle`)

Let \(x\in\) `L.logs`. For each \(\sigma\) choose \(y_\sigma\in X_1\) with
\(i(y_\sigma)=a_\sigma x-x\), and choose \(c\in X_2\) with \(j(c)=Fx\).
Since \(i\) is injective, \(y_\sigma\) is obtained by applying a fixed
function to the operator \(a_\sigma\), and \(\sigma\mapsto a_\sigma\) is
locally constant, so \(y\) is locally constant. The triple \((1,y,c)\) is a
cycle (`CoeffComplex.IsCycle`). The equation in the first term holds for the
constant \(1\). The equation \(\beta_\sigma(y_\tau)\,y_\sigma=f(1)\,y_{\sigma\tau}\)
is checked after applying \(i\), using `actI`:
\(a_\sigma(a_\tau x-x)+(a_\sigma x-x)=a_{\sigma\tau}x-x\). The equation
\(\gamma_\sigma(c)=g(y_\sigma)\,c\) is checked after applying \(j\), using
`actJ`, `square` and `intertwine`: both sides become \(F(a_\sigma x)\).
So \(x\) represents the cycle \((1,y,c)\) in the sense of
`LogDiagram.Represents`.

When `D.A` is a subsingleton, the first coordinate of every cycle is \(1\).
Then two cycles represented by the same \(x\) are equal, because \(i\) and
\(j\) are injective.

## The connecting homomorphism (`connecting`, `connecting_eq`)

`connecting x` is the class in `D.H0` of the cycle chosen for \(x\), written
additively. By uniqueness, it equals the class of any cycle that \(x\)
represents (`connecting_eq`). The cycle \(1\) represents \(0\), and the
product of cycles representing \(x\) and \(x'\) represents \(x+x'\).
So `connecting` is an additive homomorphism.

## Averaging a locally constant cocycle (`average`)

This lemma uses that the acting group \(\Gamma\) is compact. Let
\(d:\Gamma\to U\) be locally constant with
\(a_\sigma(d_\tau)+d_\sigma=d_{\sigma\tau}\). Then \(d\) has a finite image
\(s\). For fixed \(\sigma\), the affine map \(w\mapsto a_\sigma w+d_\sigma\)
is a bijection of \(s\). It maps \(d_\tau\) to \(d_{\sigma\tau}\). It is
injective because \(a_{\sigma^{-1}}a_\sigma=1\). Its image contains
\(d_\tau=a_\sigma(d_{\sigma^{-1}\tau})+d_\sigma\). Writing \(t\) for the sum
of the elements of \(s\), reindexing the sum gives
\(a_\sigma t+|s|\,d_\sigma=t\). Hence \(u=-|s|^{-1}t\) satisfies
\(a_\sigma u-u=d_\sigma\) for every \(\sigma\).

## Surjectivity (`connecting_surjective`)

Take a cycle \((1,y,c)\) of `D.cycles`; its first coordinate is \(1\)
because `D.A` is a subsingleton. Put \(d_\sigma=i(y_\sigma)\). This is
locally constant, and the second cycle equation, with \(f(1)=1\), gives the
cocycle relation of `average`. So there is \(u\in U\) with
\(a_\sigma u-u=d_\sigma\). The vector \(j(c)-Fu\) is fixed by every
\(b_\sigma\): by the third cycle equation, `square` and `intertwine`,
\[
b_\sigma(j(c)-Fu)=F(d_\sigma)+j(c)-F(a_\sigma u)=j(c)-Fu .
\]
The hypothesis of the statement, that \(F\) maps the \(a\)-invariant vectors
onto the \(b\)-invariant vectors, gives an \(a\)-invariant \(v\) with
\(Fv=j(c)-Fu\). Then \(x=u+v\) satisfies \(a_\sigma x-x=d_\sigma=i(y_\sigma)\)
and \(Fx=j(c)\). So \(x\in\) `L.logs`, it represents the given cycle, and
`connecting x` is the given class.

## The invariant vectors (`vectors`, `vectors_open`, `vectors_preconnected`)

`vectors` is the subgroup of \(x\in\) `L.logs` with \(a_\sigma x=x\) for all
\(\sigma\) and \(Fx=0\).

It is open in `L.logs`. Since \(\Gamma\) is compact and \(\sigma\mapsto a_\sigma\)
is locally constant, there are finitely many operators \(a_\sigma\). For each
of them the map \(x\mapsto a_\sigma x-x\) from `L.logs` to the discrete group
\(i(X_1)\) is continuous, so the set where it vanishes is a neighbourhood
of \(0\). The same holds for \(x\mapsto Fx\) with values in the discrete
group \(j(X_2)\). The intersection of these finitely many neighbourhoods
lies in `vectors`, and a subgroup that is a neighbourhood of \(0\) is open
(`AddSubgroup.isOpen_of_mem_nhds`).

It is preconnected. For \(z\in\) `vectors`, every real multiple \(tz\) lies
in `vectors`, so the line \(t\mapsto tz\) is a preconnected subset of
`vectors` containing \(z\) and \(0\). Two such lines through \(0\) have
preconnected union, and `isPreconnected_of_forall_pair` applies.

## The kernel of `connecting` (`kernel_iff`)

`connecting x = 0` if and only if there is \(y\in\) `vectors` with
\(x-y\in i(X_1)\). Let \(x\) represent \((1,y,c)\). If this cycle is the
boundary of \((u,b)\), then \(u=1\) because `D.A` is a subsingleton, so
\(y_\sigma=\beta_\sigma(b)/b\) and \(c=g(b)\). Then \(v=x-i(b)\) satisfies
\(a_\sigma v=v\) by `actI`, and \(Fv=Fx-j(g(b))=0\) by `square`. So
\(v\in\) `vectors` and \(x-v=i(b)\). Conversely, if \(i(b)=x-y\) with
\(y\in\) `vectors`, the same computations read backwards show that the
boundary of \((1,b)\) is \((1,y,c)\).

## Comparison with the component map (`same_kernel`)

Assume that \(p\) is continuous and open and that \(p(x)=0\) exactly when
\(x\in i(X_1)\). The image \(p(\texttt{vectors})\) is an open subgroup of
`fixedDual ρ`, because \(p\) is open; an open subgroup is closed, so it is
clopen. It is preconnected as the continuous image of a preconnected set.
A preconnected clopen set containing \(1\) is the identity component. So
\(p(\texttt{vectors})\) is the identity component of `fixedDual ρ`. Now
\(x\) lies in the kernel of `connecting` if and only if \(x-y\in i(X_1)\),
that is \(p(x)=p(y)\), for some \(y\in\) `vectors`. This says that \(p(x)\)
lies in the identity component, that is, `component ρ (p x)` is trivial.
So `connecting` and the composite of `component ρ` with \(p\) have the same
kernel.

## Assembly (`identify_quotients`, `tamagawaComponents`)

The lemma `identify_quotients` says that two surjective homomorphisms
\(f,g\) from one abelian group with equal kernels give an isomorphism \(e\)
of their targets with \(e(f(x))=g(x)\). It is the composite of the first
isomorphism theorems for \(f\) and \(g\) and the identification of the
quotients by equal subgroups.

Apply it to `connecting`, surjective by `connecting_surjective`, and to
the composite of `component ρ` with \(p\). The latter is surjective because
\(p\) is surjective and `component ρ` is a quotient map. This gives
\(e:\texttt{D.H0}\simeq\texttt{Components ρ}\). For \(x\) representing a
cycle \(z\), `connecting_eq` identifies `connecting x` with the class of
\(z\). Hence \(e\) sends the class of \(z\) to `component ρ (p x)`, as the
statement requires.

## Hypotheses used

Every hypothesis of the statement is used. Compactness of \(\Gamma\) gives
the finite images in `average` and `vectors_open`. Triviality of `D.A`
gives uniqueness of representing cycles, the first coordinate of cycles in
surjectivity, and the boundary computation in `kernel_iff`. Surjectivity on
invariant vectors gives surjectivity of `connecting`. Discreteness of the
period lattices gives openness of `vectors`. Continuity, openness and the
kernel of \(p\) are used in `same_kernel`, and surjectivity of \(p\) in the
assembly. The surjectivity on invariant vectors, which the book derives from
(5)–(6) and ellipticity, is a hypothesis here and is not derived.

## Source

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, Progress in Mathematics 317, Birkhäuser, 2016, VII.7.14,
pp. 911–913.
