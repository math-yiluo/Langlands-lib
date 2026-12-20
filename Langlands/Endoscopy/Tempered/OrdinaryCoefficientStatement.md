# An ordinary regular coefficient from a Whittaker approximation

AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, Appendix D.4, pp. 188–189, identifies a regular
nilpotent coefficient with the dimension of the corresponding
Whittaker space. `OrdinaryCoefficientStatement` gives this calculation
in the multiplicity-at-most-one case, conditional on local expansion,
orbit geometry, and compact subgroup hypotheses. It uses the compact
type method of S. Varma, *On a result of Moeglin and Waldspurger in
residual characteristic 2*, Lemmas 3, 5 and 7, PDF pp. 6, 8–10 and 14.

Use the same regular, left and right invariant Haar measure $\mu$ on
the locally compact, Hausdorff, totally disconnected group $G$ for all
characters and compact type tests. Let $\pi$ be an indexed family of
irreducible admissible smooth complex representations. For a subgroup
$U$ and a character $\chi$ let $W_a$ be the space of $(U,\chi)$-equivariant
linear forms on $\pi_a$. Assume that each nonzero element of $W_a$ spans
it. The family need not be finite.

Fix a finite-dimensional space $Y$ over a nonarchimedean local field $F$
with the module topology and a Borel additive Haar measure $dY$. Fix a
nontrivial unitary additive character $\psi$ and a symmetric nondegenerate
bilinear form $\beta$. Write $B(u,v)=\psi(\beta(u,v))$ and use the positive
Fourier kernel $B$ with measure $dY$. A chart $e$ takes zero to the
identity. `CharacterGerm.AtOne` means that for each $a$ and every test
$\varphi$ supported sufficiently near zero, the transport $b$ by $e$,
extended by zero, satisfies

$$
\Theta_{\pi_a}(b)=
\sum_r c_{ar}D_r(\widehat\varphi)+
\sum_j b_{aj}E_j(\widehat\varphi).
$$

Both sums are finite. The regular terms $D_r$ are square homogeneous of
dimension $d$, and $E_j$ of dimension $d_j<d$. Choose $r_0$ and $x\in Y$
outside the supports of every $E_j$ and every $D_r$ for $r\ne r_0$.

`WhittakerLattices` asks for the following data, independent of $\pi$.

* A sequence $C_n$ of compact types approximating $(U,\chi)$ in the sense
  of `CompactType.Approximates` and satisfying `CompactType.Stable`,
  including the triple convolution identity.
* A compact open additive subgroup $L$ and nonzero scalars $t_n\to0$.
  For the given $G$-action on $Y$, `OrbitPatch` realizes $D_{r_0}$ by
  integration on a stabilizer quotient and gives the small orbit and
  Haar volume conditions for $x+t_n L^\perp$.
* For large $n$, the normalized compact type test pulled back by some
  inner conjugation satisfies `CommonPhase` on $L_n=t_nL$ with
  $dY(L_n)^{-1} B(-t_n^{-2}x,\cdot)$. The conjugation and the finite
  character data can depend on $n$.

Then $c_{a r_0}$ is one if $W_a$ is nonzero and zero otherwise. The
assumptions leave the construction of the approximating subgroups and
characters, the orbit patches, and the local character expansion for a
particular group to separate arguments.
