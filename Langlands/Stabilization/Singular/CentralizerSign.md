# Local centralizer signs

For $x\in G(F)$ in a connected reductive group in characteristic zero, `neutralCentralizer` is the identity component of a closed representative of the scheme-theoretic point centralizer. `centralizerSign` applies `groupSign` to this component. The intended local use is the factor $e(I_v)$ in R. Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§5.1–6 and 9.1–2, using the sign construction of *Sign changes in harmonic analysis on reductive groups* (1983), pp. 291–292.

`CentralizerSignStatement` makes three comparisons in the connected case.

* Given a connected reductive representative $I$ of the full centralizer, the chosen full centralizer is connected reductive and the local sign is $e(I)$. In particular it equals $1$ when $I$ is a torus.
* When the full centralizer of $x$ is connected reductive, this property and the sign are invariant under rational conjugacy.
* Under the same connectedness and reductivity hypothesis let $G_K\simeq H$ over a characteristic-zero field extension. For any $y$ conjugate to the transported point, the full centralizer of $y$ is connected reductive and its identity component is isomorphic to the scalar extension of the full centralizer of $x$.

The last comparison identifies the groups that enter the product formula. It makes no assertion that a sign is unchanged by field extension.
