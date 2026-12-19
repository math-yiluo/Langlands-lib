# From a torus measure to a weighted class sum

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
Definition 16.1, p. 149, uses a quotient by the rational stabilizer.
Remark 17.7, p. 173, compares the centralizer measures. Here the measure on
one torus supplies **all** stabilizer and quotient measures at a parameter.
For the reduction convention see Waldspurger, *Endoscopie et changement de
caractéristique*, §3.1.1(1), p. 29, and [ReductionHaar](ReductionHaar.md).

Fix `LieSumData` over a nonarchimedean local field $F$, with Hausdorff
ambient group $G$ and regular two-sided Haar measure $dg$. The stabilizers
$H_c$ of its class representatives are closed. Let $T$ be an affine torus
over $F$. An element of `LieSumData.TorusIdentifications` gives topological
group isomorphisms $f_c:T(F)\to H_c$ for every class $c$. These
identifications are inputs. `LieSumData.InducedByTorus` says that each
stabilizer measure is the pushforward of a single measure $dt$ by $f_c$.
The quotient measures on $H_c\backslash G$ must already satisfy the
quotient integral formula in `LieSumData.Measures`.

`TorusLieMeasureStatement` gives three conclusions.

* Every Haar measure $dt$ on $T(F)$ induces a unique such family, including
  the measures on the quotients.
* If $dt$ is the reduction measure in a character chart $e$, a family is
  induced by $dt$ exactly when each stabilizer measure assigns
  `reductionMass e` to $f_c(T(F)_{0+})$. Here $T(F)_{0+}$ is `torusPositive`.
* Replacing $dt$ by $a\,dt$ for $a>0$ multiplies the stabilizer measures
  by $a$ and the quotient measures by $a^{-1}$.

The last conclusion gives the measure input for the class sum and stable
recursion in [StableMeasure](StableMeasure.md).
