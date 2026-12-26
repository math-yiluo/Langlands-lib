# Trace forms and Haar scaling under conjugation

`Langlands.Endoscopy.Tempered.relativeDensity` proves `RelativeDensityStatement`.
Use `radicalDensity` with the inclusions of $R_0$ and $R_2$ into $R_{-1}$.
The fixed form on $R_{-1}$ is $\beta(a,b)=t(\operatorname{tr}(ab))$.
Its radical equals $R_2$ by the assumed duality. The family of forms is
$B_z(a,b)=\beta(a,[z,b])$ for $z\in R_2$. Cyclicity gives symmetry of the
fixed form and alternation of the family. Continuity of $t$ gives continuity
in $z$.

Since $[R_2,R_{-1}]\subseteq R_1$, the radical of each $B_z$ contains $R_0$.
At $x$, lifting from degree one shows the reverse containment by duality.
Lifting from degree two gives the asserted surjectivity.
Conjugation preserves both the fixed form and the family under simultaneous
transport of the parameter. Thus `radicalDensity` supplies the weight and
the transformation law with both determinants computed over $F$.
