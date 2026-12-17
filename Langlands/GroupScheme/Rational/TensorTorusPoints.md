# Points of a torus over an extension field, written as a tensor product, inside a group

The module `Langlands.GroupScheme.Rational.TensorTorusPoints` concerns a
homomorphism $i:U\to H$ from a commutative group scheme $U$ (a torus) to a group
scheme $H$ over a field $k$, and a field extension $K/k$. It writes $K$-points
of $U$ as elements of $K^\times\otimes X_*(U_K)$ and transports them into
$H(K)$ along $i$.

## Definition

`torusPoint k K i a`: for $a\in K^\times\otimes X_*(U_K)$ (`Additive Kˣ ⊗[ULift ℤ]
cocharacterLattice`), evaluate $a$ as a $K$-point of $U$
(`TorusPointsTensorGalois.coefficientEvaluation`, which sends $x\otimes\nu$ to
$\nu(x)$) and map it into $H(K)$ (`rationalPoints (baseChanged k K H)`) by the
base change of $i$. On a pure tensor this is the unit $x$ pushed along $\nu$ and
then along $i_K$ (`torusPoint_tmul`).

## Results

- `torusPoint_add`, `torusPoint_zero`, `torusPoint_neg`, `torusPoint_sub`: the
  map is a homomorphism from the additive group of the tensor product to $H(K)$.
- `torusPoint_injective`: if $U_K$ is split and the base change of $i$ is a
  monomorphism, the map is injective, since coefficient evaluation is then a
  bijection onto $U(K)$ (`coefficientPointEquiv`).
- `exists_torusPoint_eq`: if $U_K$ is split, every point of $H(K)$ in the image
  of $i_K$ (`SubgroupFunctor.range`) is a `torusPoint`.
- `rationalConjugate_map`: Galois conjugation of $K$-points
  (`rationalConjugate`) commutes with the base change of any homomorphism of
  group schemes over $k$.
- `coefficientEvaluation_galois`, `rationalConjugate_torusPoint`: Galois
  conjugation by $\sigma$ corresponds to the diagonal action
  $x\otimes\nu\mapsto\sigma(x)\otimes\sigma\cdot\nu$ on the tensor product, with
  $\sigma\cdot\nu$ the Galois action on cocharacters
  (`cocharacterLattice.galoisRepresentation`).
- `torusPoint_mem_centralizerPoints`: tensor points centralize $i_K$, since
  $U$ is commutative.
- `conj_torusPoint_tmul`: if a point $n$ normalizes $i_K$ through an
  automorphism $\theta$ of $U_K$ (`IsNormalizingPoint`), conjugation by $n$
  sends the point of $x\otimes\nu$ to the point of $x\otimes(\theta\circ\nu)$.
- `conj_rationalConjugate_torusPoint`: in that situation, if a linear map $\varphi$
  on cocharacters satisfies $\varphi(\nu)=\theta\circ(\sigma\cdot\nu)$, then
  $n\,\sigma(t(a))\,n^{-1}=t\bigl((\sigma\otimes\varphi)(a)\bigr)$ for every $a$,
  where $t$ is `torusPoint` and $\sigma$ acts on $K^\times$ through
  `unitsRepresentation`. The proof checks pure tensors with the two previous
  results and extends by additivity.

## Mathematical content

For a torus $U$ split over $K$ the map $K^\times\otimes X_*(U_K)\to U(K)$,
$x\otimes\nu\mapsto\nu(x)$, is an isomorphism, compatible with the Galois
actions (Milne, *Arithmetic Duality Theorems*, Ch. I, §2). The module combines this with
conjugation by normalizing points, so that twisted Galois actions on $U(K)$
inside $H(K)$ become linear maps on the tensor product.
