# From the degree-one cokernel to the derived limit

`LevelFirst.limOneReduction` proves the implication from
`CokernelArithmeticStatement` to `LimOneComparisonStatement`. This is a
cochain version of the inverse-limit argument in Kaletha, *Global rigid
inner forms and multiplicities of discrete automorphic representations*,
§3.5, Lemma 3.5.3. It uses character detection for injectivity and compactness
of the cokernels for surjectivity. It proves neither arithmetic hypothesis.
Write $d$ for the relevant transition, $j$ for the global embedding and
$\partial$ for the total coboundary of an adelic zero-cochain.

## Compactness argument

For any sequence of continuous maps $f_n:X_{n+1}\to X_n$ of nonempty
compact Hausdorff spaces, `exists_compatible` finds $x_n=f_n(x_{n+1})$.
In the product, the sets imposing the first $k$ equations are closed and
nested. Each is nonempty by iterating the maps backwards from a choice of
points, applying $k-n$ transitions in coordinate $n<k$. Compactness gives a
point of their intersection. This also applies to arbitrary maps of finite
nonempty sets with the discrete topology.

## Injectivity

Let $E_n=j(\delta_n)dE_{n+1}$ be the hypothesis on adelic cocycles and let
$x_n$ be the class of $E_n$. Their cokernel images are compatible and hence
trivial by `compatible_eq_one` under character detection. For each $n$ the
set of global cocycles mapping to $x_n$ is therefore nonempty. Dividing by
one such cocycle embeds the fibre into the finite kernel of `compare` proved
in `LevelFirstKernel`. The map $z\mapsto\delta_n\,dz$ takes the next fibre
into the present one. Apply the finite case of the compactness argument to
obtain $z_n=\delta_n\,dz_{n+1}$ as an equation of global cocycles. The
principal correction in `LimOneInjectivityStatement` can be taken to be $1$.

## Surjectivity

For adelic cocycles $L_n$ let $b_n$ denote their cokernel images. Apply the
compactness argument with $f_n(x)=b_n\,dx$ on the cokernels. Lift a solution
$x_n=b_n\,dx_{n+1}$ to adelic cocycles $w_n$. The cocycle
$L_n\,dw_{n+1}/w_n$ has trivial image in the cokernel and thus is
$j(z_n)\partial a_n$ for a global cocycle $z_n$ and an adelic torus point
$a_n$. Surjectivity of the transition on the first adelic torus allows
recursive solution of $r_n=a_n\,dr_{n+1}$ starting at $r_0=1$.
Then $E_n=w_n\partial r_n$ satisfies
$$L_n=j(z_n)E_n/dE_{n+1}.$$
Projecting to the two components yields the exact cocycle identities of
`LimOneSurjectivityStatement`, as required for changing cochains in the
inverse-limit adelic complex.
