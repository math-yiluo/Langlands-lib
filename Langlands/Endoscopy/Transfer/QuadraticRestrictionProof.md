# Proof of the regular determinant-one comparison

`Langlands.Endoscopy.Transfer.QuadraticGL2.quadraticRestriction` proves `QuadraticRestrictionStatement`. Throughout, $y$ is `toGL (llEmbed w)`, $δ_i$ is `orbitRep w u i` and $g_i$ is the matrix `c.g i` of a chart `c`. First `localClasses_of_index` derives the sign classification `LocalClasses` from the hypothesis that the norm subgroup has index two.

## Charts and the bijection

`charts_exist` applies the trace-fibre conjugacy theorem `EllipticSL2.conjugacy` to each $δ_i$. By `orbitRep_trace`, $δ_i$ has the trace of the embedded torus element. The resulting conjugator is composed with `basisSwap`, which by `conjugate_embed` carries the standard embedding to the Labesse–Langlands embedding `llEmbed`.

In `piece_injective`, equal GL₂ cosets of $g_is$ and $g_it$ give, by `cosets_eq` and `Charts.conj_mul`, equal images under `toGL` of $s^{-1}δ_is$ and $t^{-1}δ_it$. Since `toGL` is injective, $ts^{-1}$ lies in the SL₂ centralizer of $δ_i$, so the two SL₂ cosets agree.

In `charts_bijective`, if pieces with labels $i$ and $j$ have a common image, the same computation shows that $δ_i$ and $δ_j$ are conjugate in SL₂. The injectivity half of `orbitClass_bijective` then gives $i=j$, and `piece_injective` finishes. For surjectivity, take a coset $[x]$. The conjugate $x^{-1}yx$ has determinant one, so it is `toGL δ` for some $δ\in\mathrm{SL}_2(F)$. The first part of `classSign_ll` shows that δ matches $w$, so δ lies in the trace fibre. The surjectivity half of `orbitClass_bijective` gives a label $i$ and $s\in\mathrm{SL}_2(F)$ with $sδ_is^{-1}=δ$. The coset of $s^{-1}$ in the piece with label $i$ then maps to $[x]$.

`piece_continuous` uses the quotient topology from `leftQuotient_isOpenQuotientMap`. The lift $s\mapsto[g_i\,\mathrm{toGL}(s)]$ of `Charts.piece` is left multiplication after the continuous map `toGL`, followed by the GL₂ quotient map.

## The integrand on each piece

`kills` evaluates the second part of `classSign_ll` at an element $x$ of the stabilizer and at the identity. Both evaluations compute the class sign of the same matrix, so `normWeight d (-1) * normSign (det x)` equals `normWeight d (-1) * normSign (det 1)`. By `normWeight_sq` this weight squares to one, so it is nonzero and cancels, leaving `normSign (det x) = 1`. Therefore the character `detTwist h` is trivial on the stabilizer, and `weightedOrbit` is the descended integrand.

`on_piece` evaluates this integrand at $[g_is]$. Since `detTwist h` is trivial on determinant-one matrices and $(g_is)^{-1}y(g_is)=\mathrm{toGL}(s^{-1}δ_is)$ by `Charts.conj_mul`, the value is the constant `detTwist h (g_i)` times the SL₂ orbit function of $f\circ\mathrm{toGL}$ at $δ_i$.

## The integral

`comparison` rewrites the GL₂ quotient measure using `Split`. Then `integrable_add_measure` gives integrability on both summands from `TwistIntegrable`. The proof splits the integral with `integral_add_measure` and pulls each summand back along the continuous, hence measurable, map `Charts.piece` with `integral_map`. Using $t=-\operatorname{im} r$, `llFactor_weighted` turns `llFactor` times the constant character value into `normWeight d t` times the SL₂ `factor` at $δ_i$. The sum over the two labels is `orbitSum`, which `orbitSum_factor` identifies with `baseFactor` times `orbitalDifference`.

`quadraticRestriction` assembles the statement. The decomposition part comes from `charts_exist`, `charts_bijective` and `piece_continuous`. For each regular $w$, the value identity is `comparison` applied to the chart supplied by the hypothesis. The matching equivalence follows by rewriting `transfers_iff_difference` with these identities.
