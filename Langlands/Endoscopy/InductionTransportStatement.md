# Laws of transport on normalized induction

`Langlands.Endoscopy.InductionTransport.TransportStatement` is a conjunction of
four proposition definitions. This module states the laws for the maps of
[InductionTransport](InductionTransport.md). It supplies no proof of this conjunction.

* `ModulusStatement` compares `MeasureTheory.Measure.modularCharacter` of the
  subgroups $P,Q$ themselves under $e=\alpha|_P$. It assumes local compactness
  of each subgroup. The equality $\Delta_Q(e p)=\Delta_P(p)$ uses no character
  input. The second clause infers $\eta(e p)=\chi(p)$ when the complex values of
  both smooth characters equal the respective positive real square roots.
  The full equality is the specialization of
  `Langlands.Aubert.General.modularCharacter_continuousMulEquiv` to $e$.
  The separate radical normalization in `Change.ofRadical` uses conjugation on
  the closed radicals directly. Equating these two descriptions in a particular
  group needs the corresponding structural result, for instance a semidirect
  decomposition with unimodular Levi and radical. No equality between the two
  descriptions for arbitrary subgroups is asserted.
* `CompositionStatement` takes any `Change` as in the definitions, including
  equality of the chosen characters along $e$. It specifies
  $Df(g)=T f(\alpha^{-1}g)$ and $D R(g)=R'(\alpha g)D$. Reversal gives the
  inverse and successive changes with data $(\alpha,T),(\beta,S)$ give the
  change with $(\beta\circ\alpha,S\circ T)$. For corresponding subgroups and
  characters $\psi'(\alpha n)=\psi(n)$, it also specifies
  $(D_*\ell)(Df)=\ell(f)$, reversal and composition on the full Whittaker spaces.
* `NaturalityStatement` allows arbitrary intertwiners $A,B$ of the source and
  target inducing representations with $T'A=BT$. For the maps $i,j$ induced
  by postcomposition on the two sides it asks for $D'i=jD$. If $\ell=m\circ i$
  on the source side, it asks for $D_*\ell=D'_*m\circ j$ on the target side.
* `LeftTranslationStatement` uses $\varepsilon\in G$, conjugate subgroups,
  corresponding characters and exactly matching actions on one carrier.
  It specifies $Lf(g)=f(\varepsilon^{-1}g)$ and
  $D=L\circ R(\varepsilon)$ for conjugation and identity on values. Pulling a
  target functional back along $L$ keeps its subgroup and character fixed.

These are derived change-of-variable identities. Composition follows the order
of the value maps because the substitutions use inverse automorphisms. The dual
identities use inverse precomposition, and left multiplication commutes with
right translation. No preservation of a distinguished nonzero functional under
an arbitrary choice of value map is asserted.

The source is Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, `agikms-2410-13504-v3`,
`Atobe-Gan-Ichino-Kaletha-Minguez-Shin--Local intertwining relations and co-tempered A-packets--2024.pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
See §§1.2–1.4, pp. 16–18 for the covariance and twisted action, §1.8, p. 27
for the two Whittaker comparisons and $L(\varepsilon)$, and §2.1, pp. 33–38,
especially the proof of Lemma 2.1.5 and Lemma 2.1.8 for the two substitutions.
The abstract laws isolate their functorial content. The integral identities,
uniqueness statements and conclusions of Theorem 1.8.1 lie outside these laws.
