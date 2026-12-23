# Adelic points of the cocenter as rational points times images: proof

`Langlands.Global.adelicCocenterFactorization` proves
[`AdelicCocenterFactorizationStatement`](AdelicCocenterFactorization.md). Let $G$ be a connected
reductive group over a number field $F$ whose derived subgroup is simply connected, and let
$q\colon G\to C$ be the quotient onto the cocenter. Then
$C(\mathbb A_F) = C(F)\cdot q(G(\mathbb A_F))$.

The proof applies the reduction
[`AdelicGroupPoints.adelicCocenterFactorization_of_finite_of_infinite`](AdelicCocenterFactorizationReduction.md)
to its two inputs:

- [`finiteCocenterSurjectivity`](FiniteCocenterSurjectivityProof.md): $G(F_v)\to C(F_v)$ is
  surjective at every finite place $v$, which is Kneser's vanishing of
  $H^1(F_v,G_{\mathrm{der}})$;
- [`torusInfiniteDensity`](TorusInfiniteDensityProof.md): for a torus over $F$, the rational
  points are dense in the points over $F_\infty$.
