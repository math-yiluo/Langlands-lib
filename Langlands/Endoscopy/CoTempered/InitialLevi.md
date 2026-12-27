# Signed action on the standard Levi

`InitialLeviStatement` concerns the Levi side of the normalized Jacquet comparison in `InitialTransportStatement`. This is an auxiliary step toward the Aubert argument of AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2(2), printed pp. 122–124. Its mathematical inputs are the intrinsic rational Aubert involution and the identification of the parabolics of a standard Levi with restrictions of ambient parabolics.

Let $D$ be a rational chart over a nonarchimedean local field $k$ in universe $u$. For any subset $J$ of simple roots let $M_J$ be the rational standard Levi. Let $D_J$ be `canonicalRationalLeviAlternatingOperator` on the exact finite-length Grothendieck group of smooth complex representations of $M_J$, with spaces in universe $\max(u+1,r)$ for arbitrary $r$. It uses the parabolic family inside $M_J$ indexed by subsets of $J$ and the unadjusted alternating signs.

The first conclusion is $D_J^2=1$. For any group $R$ in universe $u$ equipped with a topology and any continuous multiplicative equivalence $e:R\simeq M_J$ with continuous inverse, the second conclusion concerns $A=e^*D_J$. This map is injective, and for each irreducible smooth class $c$ of $M_J$ there is an irreducible smooth class $d$ of $R$ with

$$A[c]=[d]\quad\text{or}\quad A[c]=-[d].$$

In particular this applies to the conjugation equivalence between associated Levis. The result does not specify the image of an individual external tensor in terms of its two factors.
