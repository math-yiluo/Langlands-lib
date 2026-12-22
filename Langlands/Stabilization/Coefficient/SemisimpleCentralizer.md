# Identity components of centralizers of semisimple elements

`SemisimpleCentralizerStatement` concerns a subgroup $H\subset\mathrm{GL}_n(\mathbb C)$ that is Zariski closed (`StandardModel.Algebraic`), connected in the classical topology, and has no nontrivial normal subgroup consisting of unipotent matrices. These are the hypotheses of `DiagonalCartanExistenceStatement` (module `Langlands.Stabilization.Coefficient.DiagonalCartanExistence`). Let $s\in H$ be semisimple, expressed as `Module.End.IsSemisimple` of the linear map defined by $s$.

Let $C\subset\mathrm{GL}_n(\mathbb C)$ be a subgroup whose underlying set is the connected component, in the classical topology, of the identity in the centralizer
$$Z_H(s)=\{g\in H : sg=gs\}.$$
The statement asserts that $C$ again has two of these properties: it is Zariski closed, and every normal subgroup of $C$ consisting of unipotent matrices is trivial. $C$ is connected by construction. Hence $C$ satisfies all three hypotheses of `DiagonalCartanExistenceStatement`.

The statement quantifies over such subgroups $C$ and does not construct one. In applications $C$ is the identity component $\widehat H=Z_{\widehat G}(s)^0$ of the centralizer of the endoscopic element of an endoscopic datum.

## Mathematical origin

* $Z_H(s)$ is Zariski closed. For a Zariski-closed subgroup of $\mathrm{GL}_n(\mathbb C)$, the identity component in the classical topology is the Zariski identity component, and it is algebraic: Borel, *Lie Groups and Linear Algebraic Groups, I. Complex and Real Groups*, §3.5 (PDF p. 13). This gives the first conclusion.
* As in `DiagonalCartanExistenceStatement`, the hypotheses make $H$ a connected reductive group. For a semisimple element $s$ of a connected reductive group, $Z_H(s)^0$ is reductive (Conrad, *Reductive group schemes* (2014), Theorem 1.1.19, p. 14).
* For a connected reductive group $C$ over $\mathbb C$, a normal subgroup $N$ consisting of unipotent matrices is trivial. The set of unipotent matrices is Zariski closed, so the Zariski closure of $N$ is a closed normal subgroup consisting of unipotent elements. Its identity component lies in the unipotent radical, which is trivial. So the closure is finite, and a unipotent matrix of finite order in characteristic zero is the identity. This gives the second conclusion.

Kottwitz, *Stable trace formula: cuspidal tempered terms* (1984), §7.2, p. 630, uses that the group of automorphisms of an endoscopic datum $(s,\rho)$ is algebraic with identity component $\widehat H$.

The module states the theorem and does not prove it.
