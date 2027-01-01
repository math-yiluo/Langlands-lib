# Verdier pairings on arithmetic complexes

Let $R_X$ denote Weil realization and $a$ the structure morphism to the
point. The comparison here follows formally from the tensor–Hom and
compact support adjunctions. It is used to identify a model of the dual
when proving lower weight estimates for external products.

`RealizesTensorRight X K` asks for a natural isomorphism from
$R_X(-\otimes K)$ to $R_X(-)\otimes R_X K$ using the native constructible
Weil tensor. Under this hypothesis, `dualYoneda` gives the following chain
of bijections natural in the arithmetic complex $L$.

$$
\begin{aligned}
\mathrm{Hom}(L,D K)
 &\simeq \mathrm{Hom}(Ra_!(L\otimes K),\mathbf 1) \\
 &\simeq \mathrm{Hom}(Ra_!(R_X L\otimes R_X K),\mathbf 1) \\
 &\simeq \mathrm{Hom}(R_X L,D R_X K).
\end{aligned}
$$

The middle step uses full faithfulness at the point, compatibility of
realization with compact support, and the realization of the unit via
the constant lisse sheaf. The last step restricts the native derived
closed structure to the full subcategory of Weil complexes and uses
its comparison with the derived internal Hom defining the Weil dual.

If $D R_X K$ belongs to the essential image of $R_X$, choose an arithmetic
model. Full faithfulness on $X$ and Yoneda then identify this model with
$D K$. This is `dualRealizationOfImage`. The essential image hypothesis
is separate from the tensor comparison.
