# Global cohomology of the dual centre

Let $F$ be a number field in `Type 0` and $G$ a connected reductive group scheme over $F$. Work over the algebraic closure $K$ with group $\Gamma=\operatorname{Gal}(K/F)$. In `Langlands.Stabilization.Singular`, `dualCentreRep hG` is the integral representation on
$$
  \operatorname{Hom}_{\mathbf Z}(\pi_1(G),\mathbf C^\times),
  \qquad (\sigma z)(y)=z(\sigma^{-1}y).
$$
`Additive` writes the group law on the values additively. Here `fundamentalGroupGalois` uses the cocharacters of an actual maximal torus modulo the image of the cocharacters of its preimage in the simply connected cover of the derived group. The integral quotient retains torsion. This is the character description of $Z(\widehat G)$ since a central dual torus point kills the coroots of $G$, which generate that image. This definition works in these coordinates throughout. It makes no comparison assertion for a separately presented pinned dual group.

`dualCentreSmooth` gives the discrete module for continuous cohomology. By `torusLatticeGaloisContinuity` an open subgroup fixing a finite subextension pointwise fixes the cocharacters. Its inverses also fix them, hence fix every class in the quotient and every complex character. For a morphism $f:G\to H$, `dualCentreMap hG hH f` precomposes with `fundamentalGroupMap` on the geometric lattices. Equivariance follows from `algebraicFundamentalGroupMap`.

`DualCentreSha hG` is $\ker^1(F,Z(\widehat G))$, implemented with `absoluteSha` in degree one and the standard embeddings into local closures. It takes the kernel of localization at all finite and real places. Complex places impose no condition because their absolute Galois groups are trivial. `dualCentreShaMap hG hH f` restricts the map on continuous cohomology to a homomorphism
$$
 \ker^1(F,Z(\widehat H))\longrightarrow \ker^1(F,Z(\widehat G)).
$$
The helper `res_zero` commutes change of coefficients with restriction along a continuous group homomorphism and applies the local coefficient map to zero. This proves the restriction to the two kernels is well defined.

## Sources and scope

* Kottwitz, *Stable trace formula, cuspidal tempered terms* (1984), `kottwitz-1984-cuspidal-tempered-terms`, SHA-256 `d455f209214e1ffe160042d45456a441edced95587468b4dab118a81e10e3856`, §§1.5–1.8 and Lemma 2.2, pp. 615–617, §3.4.1, p. 621, §§4.1–4.2, p. 623. The definition uses the diagonalizable group in character coordinates and the global kernel. The source asserts naturality of reductive duality for normal homomorphisms.
* Kottwitz, *Stable trace formula. Elliptic singular terms* (1986), `kottwitz-1986-elliptic-singular-terms`, SHA-256 `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`, §4.2, p. 378, and §9.6, (9.6.2)–(9.6.3), p. 394. For a connected full semisimple centralizer $I\hookrightarrow G$ the direction is from the dual centre of $G$ to that of $I$. The construction extends the lattice formula to arbitrary morphisms. It asserts neither injectivity for arbitrary morphisms nor naturality of the arithmetic duality for them.
