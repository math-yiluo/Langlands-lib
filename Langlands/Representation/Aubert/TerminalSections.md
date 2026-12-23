# Transport of terms on representatives

`Langlands.Aubert.SectionModel` describes a representation as a space of
smooth induced functions on a group $G$. The coefficients are identified
with the ordinary coinvariants of an initial representation by a subgroup
$U$. The action of the inducing subgroup $P$ on them is prescribed by
$p[v]=[pv]$. This description isolates the data used to compare terms after
the two half-modulus characters in an induction–Jacquet composite cancel.

Consider two such models $S,T$ over $G,H$, a topological group isomorphism
$\theta:H\to G$ identifying the two pairs of subgroups, and a compatible
linear equivalence $b$ from the initial space over $H$ to the initial space
over $G$. The universal property of ordinary coinvariants gives a map on
coefficients sending $[w]$ to $[bw]$. Applying the same construction to the
inverse and checking on representatives gives `coefficientEquiv`. Its
compatibility with the coefficient actions follows on those same generators.

`compare` uses `Induction.transportSmoothInducedEquiv` to transport the
sections and thus identify the pullback of the first term with the second
term. By `compare_eval_proj`, a value represented by $bw$ at $\theta(h)$
becomes a value represented by $w$ at $h$. The formula only uses the class of
the representative, so it applies to maps given by further quotienting.
