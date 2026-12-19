# Connected traces in a local packet table

`Langlands.Endoscopy.Generic.TableRestrictionStatement` derives the
character condition `RestrictsAt` used in the principal and endoscopic
comparisons from representation-theoretic branching on the individual
fibres. The normalization is that of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
§1.6, pp. 21–23, especially Remark 1.6.2 (1) and (3). The use in Appendix D.1,
pp. 180–181, concerns the connected packet in the outer-orbit convention.

Let $L$ be the full group in a packet table at a key $x$, with open identity
subgroup $L^\circ$. Let $\beta:H\to L^\circ$ be a topological group
isomorphism taking the chosen Haar measure $\mu$ to the restriction of the
ambient Haar measure. Let $\sigma_a$ be an indexed family of irreducible
admissible representations of $H$, and let $r$ map full packet occurrences
onto these indices. Put $f'=f\circ\beta^{-1}$ and
$\tau_a=\sigma_a\circ\beta^{-1}$. Write $\pi_d$ for the table model at
occurrence $d$. The test `tableConnectedTest` is the extension by zero of
$f'$ to $L$.

`TableBranching` imposes the following assumptions on each fibre $r^{-1}(a)$.

* Outside the even orthogonal case there is at most one occurrence, and
  each restriction is equivalent to $\tau_a$.
* In the even orthogonal case an involution $\epsilon$ outside the subgroup
  supplies the second coset and induces a measure-preserving automorphism
  $c$ of $L^\circ$ via $y\epsilon=\epsilon c(y)$. The full labels are
  distinct in the fibre. Each restricted representation admits a nonzero
  intertwiner from $\tau_a$. The fibre is closed under sign twist, expressed
  by a subgroup equivalence to another member of the same fibre, possibly
  itself, negating the action of $\epsilon$. Finally, either the outer
  average $(f'+f'\circ c^{-1})/2$ equals $f'$ or $\tau_a$ is equivalent
  to $\tau_a\circ c$.

Under these hypotheses, for every $a$ the conclusion is

$$\sum_{r(d)=a}\Theta_{\pi_d}(\operatorname{ext}_0 f')
  = m\,\Theta_{\sigma_a}(f),$$

where $m$ is the index prescribed by the kind, two for even orthogonal
and one otherwise. This cancels the inverse index in the full packet
distribution. The index-two assumptions require a genuine second coset,
so they do not treat the trivial group as an even orthogonal group of index
two. No equality of the two conjugate traces on arbitrary tests follows
for a split restriction. The hypotheses concern the specified test, and
constructing matching tests with the required invariance is a separate issue.
