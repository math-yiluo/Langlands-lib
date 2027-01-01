# A Haar chart for the transverse slice

The module gives a global homeomorphism agreeing locally with a slice parametrization. Globality makes pullback and iteration available on all Schwartz–Bruhat tests. Only the local formula is used for the Lie algebra action.

## Patching a chart

For a map $f:X\to Y$ with invertible strict derivative $S$ at zero, `chart` uses the normalized map $g(x)=S^{-1}(f(x)-f(0))$. Its strict derivative is the identity, and $g(0)=0$. Take additive Haar measure $\mu$ on $Y$ and $\nu=(S^{-1})_*\mu$ on $X$. Under the proper ultrametric hypotheses on $X$, `Langlands.Analysis.local_map_restrict_eq_of_hasStrictFDerivAt` gives a sufficiently small positive-radius closed ball $B$ centered at zero on which $g$ is bijective onto $B$ and preserves $\nu|_B$. The strict derivative also gives a linear approximation on a neighborhood, ensuring continuity on the chosen ball.

`patch` uses $g$ on $B$ and the identity outside. The two pieces are clopen, so this is a continuous bijection. Images of closed subsets of $B$ are compact, and closed subsets of its complement are fixed. The map is thus closed and is a homeomorphism. Splitting the measure into its restrictions shows it preserves $\nu$. Composing with $S$ and translation by $f(0)$ gives $\varphi$ with $\varphi_*\nu=\mu$ and $\varphi=f$ near zero.

## Inner exponential coordinates

For a finite-dimensional ultrametric space $Y$ over a proper ultrametric normed field of characteristic zero, take complementary subspaces $P,W$, a continuous bilinear map $L$ and a linear map $j:P\to Y$ with $L(jp)z=p$. The model is $L(x)=\operatorname{ad} x$ and $P=[Y,z]$. The formula in `transverse` is

$$f(p,w)=\exp(L(jp))(z+w).$$

As in the transverse chart calculation in `LieKernel.CartanSliceChartProof`, `WeylExpChart.hasStrictFDerivAt_exp_comp` and the derivative rule for applying an operator give the strict derivative $w+L(jp)z=w+p$. Complementarity makes this an isomorphism. The preceding construction yields a homeomorphism $P\times W\to Y$ taking zero to $z$ and carrying an additive Haar measure to $\mu$.

`exp_pair` treats two small actions at once. If a property $Q$ is known for the maps specified by the exponential series near zero, convergence of the operator series there and uniqueness of sums give $Q(\exp L(x))$. The exponential approaches the identity in operator norm. When $\|T-1\|<1$, every nonzero $v$ satisfies $\|Tv-v\|<\|v\|$, so ultrametricity gives $\|Tv\|=\|v\|$. Hence the operators are isometries. If $A L(x)=L(Gx)A$ with $A,G$ continuous linear, take $x$ small enough for both $x$ and $Gx$. Induction gives the relation for powers, and mapping the vector series by $A$ yields

$$A\exp(L(x))=\exp(L(Gx))A.$$
