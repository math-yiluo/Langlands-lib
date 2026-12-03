# Concave Moy–Prasad groups meet the depth-zero open cell in factors

`DepthMoyPrasadCellFactorizationStatement` is a statement about points over the
maximal unramified extension \(K=F^{\mathrm{ur}}\) of a nonarchimedean local
field \(F\). `BuildingData` supplies a connected reductive group \(G\) over
\(K\), a maximal split torus \(S\) with its apartment, and the centralizer
\(T\) of \(S\), assumed to be a torus. The torus filtration is the minimal
congruent one, as in `depthMoyPrasad`.

## Statement

Let \(x\) be a point of the apartment and let \(g\) be a real-valued function
on the character lattice of \(S\). Assume that \(g\) is concave on
\(\Phi\cup\{0\}\), in the form `IsDepthConcave` of the ordinary depths
\(g(b)\), and that \(g(a)\ge 0\) for every relative root \(a\). Concavity at
\(0=0+0\) gives \(g(0)\ge 0\). Let \(\nu\) be a generic cocharacter. The maps
`aneg : Fin nneg → Φ` and `apos : Fin npos → Φ` are injective, and their ranges
are the indivisible roots positive on \(-\nu\) and on \(\nu\), respectively.
Thus each sign has its roots listed in an arbitrary order. Suppose that
\[
u_1\cdots u_{n_-}\; t\; v_1\cdots v_{n_+}\in G(K)_{x,g},
\]
where \(u_j\in U_{a^-_j,x,0}\), \(t\) is the image of an element of the
torus filtration at depth \(0\), and \(v_k\in U_{a^+_k,x,0}\). The statement
asserts that every factor already lies at depth \(g\). That is,
\(u_j\) lies in `filtrationBlock x g (aneg j)`, which is
\(U_{a,x,g(a)}\,U_{2a,x,g(2a)}\) for \(a=a^-_j\), with the second factor
trivial when \(2a\) is not a root. Further, \(t\) is the image of an element
of the torus filtration at \(g(0)\), and the \(v_k\) satisfy the same block
condition for \(a^+_k\). Here \(G(K)_{x,g}\) is `depthMoyPrasad` at the
ordinary depths \(g\). Each \(U_{a,x,0}\) contains \(U_{2a,x,0}\), so the
hypotheses on the factors are the depth-zero blocks.

## Origin

The statement is the point form of a step in the proof of Kaletha–Prasad
Theorem 8.5.2. That theorem gives the smooth model \(\mathcal G_{x,f}\) with
integral points \(G(K)_{x,f}\). It also shows that, for each ordering of the
indivisible roots of each sign, multiplying the factor models gives an open
immersion
\[
\prod_{a\in\Phi^{-}_{\mathrm{nd}}}\mathcal U_{a,x,f}\times\mathcal T_{f(0)}
\times\prod_{a\in\Phi^{+}_{\mathrm{nd}}}\mathcal U_{a,x,f}\to\mathcal G_{x,f}.
\]
The proof reduces to nonnegative real \(f\). It then passes from the zero
function to \(f\) through the functions \(t_i f\), where
\(0=t_0<\dots<t_n=1\) is chosen using the jumps of the root block filtrations
and the torus filtration at the index \(0\). For the step from \(t_i f\) to
\(t_{i+1}f\), Lemma 8.5.4 uses the factor models at the two functions. Write
\(V\) for the coarser model, \(V'\) for its open cell and \(\kappa\) for the
residue field. Let \(H\subset V_\kappa\) be the reduced Zariski closure of the
image of the finer integral-point group under reduction in \(V\). The finer
model is the dilatation of \(V\) along \(H\) by Proposition A.5.23, and its
special fibre maps onto \(H\) as in Proposition A.5.22.

Lemma 8.5.3 factors the first reduction kernel of \(V\) at the induction
step. Lemma 8.5.4 uses open base change for dilatations (Lemma A.5.11) to
identify the inverse image of \(V'\) in the finer model with the dilatation
of \(V'\) along \(H\cap V'_\kappa\). The proof identifies this dilatation with
the product of the finer factor models, using dilatation of products
(Lemma A.5.6). Taking integral points preserves this product. Starting at
the zero function (Theorems 8.3.13 and 8.2.5), the inverse image descriptions
show that an element of \(G(K)_{x,f}\) in the integral points of the
depth-zero cell has an ordered factorization by the integral points of the
factor models at \(f\). The generic multiplication map is a monomorphism,
so those factors agree with the factors of the given product. Applying this
to \(f=g\) gives the point implication.

This is exactly the lifting hypothesis of
`Langlands.GroupScheme.IntegralModel.isIso_cellPullbackLift` and
`Langlands.GroupScheme.IntegralModel.isOpenImmersion_orderedMultiplication_of_cellPullback`,
stated in terms of points of \(G(K)\). With the corresponding factor models,
their transition maps and the depth-zero open cell, it gives the open cell of
a smooth model of \(G(K)_{x,g}\).

Sources are Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Theorem 8.5.2, Lemmas 8.5.3 and 8.5.4 and the proof of Theorem 8.5.2, printed
pp. 311–313 (PDF pp. 342–344), with Definition 7.3.3 for the root blocks,
printed p. 247 (PDF p. 278).
