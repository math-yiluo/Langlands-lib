# Upper degree bound on geometric fibres

In the proof of Theorem 7.3.1 on p. 115 of *Le lemme fondamental pour les algèbres de Lie*, Ngô bounds the ordinary degree contributed by a support $Z$ by $n-\dim Z\le 2d$. `CompactCeilingStatement` isolates the cohomological dimension bound on the geometric fibre used in that argument.

Let $X$ be separated of finite type over an algebraically closed field of characteristic $p>0$, with $p\ne\ell$. For any natural number $d$ bounding the topological Krull dimension of $X$, the statement asserts
$$H^i_c(X,\overline{\mathbf Q}_\ell)=0\quad(i>2d).$$
`Langlands.Ngo.Counting.compactGroup` takes the grade represented by the unit shifted by $-i$ in the compact direct image to the point. `Subsingleton` on its underlying vector space expresses vanishing. The bound allows singular fibres, and a uniform upper bound on their dimension suffices.

For a proper family, applying the bound to the ordinary direct image on the base also requires the identification of its geometric stalks by base change and detection of zero sheaves by stalks. Those comparisons are separate from this fibre statement.
