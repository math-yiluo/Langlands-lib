# Translation actions in the geometric product criterion

Ngô, *Le lemme fondamental pour les algèbres de Lie*, printed p. 132, suggests using the product formula to obtain freeness for the Hitchin fibration. `TraceProductCapsStatement` isolates the case of a product modulo a finite group acting by translations on the abelian factor. It combines the multiplication cap of §7.4, the self-action case of the freeness argument in §7.5 and the passage to local classes in §7.6.1.

Work over an algebraically closed field $K$ of positive characteristic different from $\ell$, with coefficients $F=\overline{\mathbf Q}_\ell$. Let $G$ be a smooth proper geometrically connected commutative group of dimension $d$. Assume that each ample line bundle on $G$ has nonzero $d$-th power of its first Chern class for some trivialization of the Tate twist. Fix projections $p,q$ exhibiting a product $G\times G$. Write

$$
W=H^{-1}_c(G,F(d)[2d]),\qquad P=\bigoplus_i H^i_c(G,F).
$$

Then $W$ is finite dimensional of dimension $2d$. One can choose a linear family $D\colon W\to\operatorname{End}_F(P)$ given by the normalized multiplication trace `IsGroupCapTrace`, with the following property for **every** local action.

Let $c\colon H\otimes A\to A$ be defined over the spectrum of a strictly henselian local ring with Noetherian underlying space. Take a map from $\operatorname{Spec} K$ realizing the coefficient fibre functor at the closed point. `TranslationCapComparison` on the pullback of $c$ requires an identification of the total fibre cohomology of $A$ with $(P\otimes_F E)^\Gamma$ for a finite group $\Gamma$ and a finite dimensional space $E$. Each element acts on pure tensors by pullback along a translation on $G$ and a linear map on $E$. For each $v\in W$ one geometric class $\mathbf 1_K[1]\to H_K$ must act in every degree as $D_v\otimes 1$ under the identification.

Under these hypotheses `GeometricCapProduct` holds for $c$ and $W$. This gives a commuting retract from a product with a free exterior algebra module as first factor, together with local representatives of the generators. The statement leaves the construction of the fibre comparison, its cap identities and the ample nonvanishing hypothesis to applications.
