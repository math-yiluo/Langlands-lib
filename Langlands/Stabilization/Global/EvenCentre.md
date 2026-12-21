# The fixed centre of the even orthogonal dual

`Langlands.Stabilization.Global.EvenFixedCentreStatement` is a supporting statement for the stabilization coefficient. For every group Γ, every natural number $m$ and every character $\eta:\Gamma\to\{\pm1\}$, assume $\eta$ is nontrivial if $m=0$. Put $\widehat H=\mathrm{SO}_{2m+2}(\mathbb C)$ with Γ acting through $\eta$ as in `Langlands.Endoscopy.EvenOrthogonal.twist`. The statement asserts both

$$
 |Z(\widehat H)^\Gamma|=2,\qquad
 Z(\widehat H)^\Gamma=\{I,-I\}.
$$

Lean uses `Nat.card` of the subtype for the first assertion. In the second it tests the underlying linear map on every vector, with a single sign for the whole map.

## Relation to the dual and the coefficient

Arthur, *The Endoscopic Classification of Representations*, §1.2, pp. 10–12, describes the middle swap and excludes the split binary factor from the elliptic data. In `Langlands.Endoscopy.Classical.EvenOrthogonal` the complex form has $m$ hyperbolic planes and a last plane with pairing $2(xx'-yy')$. In the coordinates $x+y,x-y$ this last plane is hyperbolic and its reflection $y\mapsto-y$ is exactly the swap. In dimension two the whole dual torus is central and the nontrivial swap acts by inversion. This accounts for the condition on $\eta$. In higher dimensions the scalar signs are already the centre and are preserved by the swap.

The statement isolates the fixed centre **before** taking an identity component or imposing a further automorphism. It is derived from the dual description to supply the finiteness needed for the identity component in Arthur §3.2, pp. 135–137, (3.2.4)–(3.2.6). In particular the order two here refers to the whole Galois-fixed centre. No topology on Γ and no choice of the additional twisting automorphism enter this statement.
