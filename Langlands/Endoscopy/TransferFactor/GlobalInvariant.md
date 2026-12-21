# The adelic image criterion and the class of a single torus

The source is Langlands and Shelstad, *On the definition of transfer factors*,
`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`,
§3.4 and §6.3 from the paragraph following (6.3.1) through (6.3.2).
The definitions belong to `Langlands.Endoscopy.TransferFactor.Global`.

Let $F$ be a number field, $K=\overline F$, $\Gamma=\operatorname{Gal}(K/F)$ and
$B=K\otimes_F\mathbb A_F$. We use the geometric adelic points and the diagonal
map of `Langlands.Stabilization.Elliptic.AdelicTorusDuality`. This is the
absolute Galois formulation of the splitting-field construction. The ring $B$
is the filtered union over finite Galois $L/F$ inside $K$ of
$L\otimes_F\mathbb A_F$, identified with $\mathbb A_L$.

`LiftedTwist` fixes the connected reductive group $G$'s inner twisting
$\psi:G_K\to G^*_K$ toward a quasi-split form, a simply connected cover
$C\to G^*_{\rm der}$, and lifts $u(\sigma)\in C(K)$ with
$\psi(\sigma x)=\operatorname{Int}(u(\sigma))\sigma(\psi(x))$ on geometric points.
Here and below a covering group element acting by conjugation is first mapped to
$G^*$. The same lifts are used for both tori of §3.4. `Maximal` supplies an
embedded maximal torus $i:T\hookrightarrow G^*$, and `LiftedTwist.choice`
uses the prescribed cover to form the actual preimage torus $T_{sc}$.

Fix the image $\gamma\in T(F)$ of a strongly $G$-regular endoscopic element
under an admissible embedding over $F$. For $\delta\in G(\mathbb A_F)$,
`ConjugatesTo` says that $h\in C(B)$ satisfies
$$h\psi(\delta)h^{-1}=i(\gamma)$$
in $G^*(B)$. The left side uses `LiftedTwist.coverMap` and
`LiftedTwist.twistedPoint`, and the right side extends `Maximal.point`
diagonally. `IsAdelicImageAt` asks for such an $h$. This is the second
criterion of §6.3. Regularity and admissibility are conditions on the input
embedding and point, external to this criterion.

`LiftedTwist.cochain` is $v(\sigma)=h u(\sigma)\sigma(h)^{-1}$. `HasMuT`
requires a conjugator as above and a locally constant cocycle representing the
specified $y\in H^1(\Gamma,T_{sc}(B)/T_{sc}(K))$. For each $\sigma$ the
cocycle value must be the projection of a $T_{sc}(B)$-point mapping to
$v(\sigma)$. Thus the cocycle condition is imposed after division by the
diagonal points, allowing the original cochain to have nontrivial central
coboundary.

`HasDValueAt` represents $d=\langle\mu_T,s_T\rangle\in\mathbb C^\times$
at this embedding. Its argument $s_T$ is on the full dual torus. We require a
fixed point restricting it along the cocharacter map of $T_{sc}\to T$ as in
`TransferFactor.scRestriction`. The pairing uses `HasAdelicTorusValue`, hence
the arithmetic fundamental classes and the component of that fixed point.
The predicates here specify representatives and values. They make no assertion
of existence, uniqueness or independence of the choices.
