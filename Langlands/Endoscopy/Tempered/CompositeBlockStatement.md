# Composite twisted GL data and the Whittaker-normalized block identity

`Langlands.Endoscopy.Tempered.CompositeBlockStatement` is the analogue of
`Langlands.Endoscopy.Tempered.PrincipalBlockStatement` for a composite twisted
endoscopic datum of a general linear block. It changes the normalization of the
twisted character identity. It does not prove the identity.

## The composite datum

Let $\widetilde G(n)$ be $\mathrm{GL}(n,E)$ with the pinned outer automorphism
`glTwist σ n hσ`, where $E=F$ or $E/F$ is quadratic. An elliptic twisted endoscopic datum of
$\widetilde G(n)$ is given by a semisimple element $s\rtimes\hat\theta$, with
$\hat\theta$ the dual twist, whose square has only the eigenvalues $\pm1$. Let
$n_+$ and $n_-$ be the dimensions of the two eigenspaces, so $n_++n_-=n$. The
datum is *simple* when one eigenspace is everything. It is *composite* when both
are nonzero. It is then $G_+\times G_-$ with classical groups $G_\pm$ of standard
degree $n_\pm$ (Arthur, §1.2, pp. 11–12; Mok, §2.4, p. 19).

`CompositeData B yp ym` records, for two keys `yp`, `ym` of a packet table `B`, the
data on the GL side of a composite datum $G_+\times G_-$. Here
$G_+$ is the group of `yp` and $G_-$ the group of `ym`. The fields are:

* a local group `glGroup` (the chart of $\mathrm{GL}(n,E)$) with its Haar measure,
  together with a class `rep` of admissible irreducible representations of it;
* a linear automorphism `extension` of the chosen model of `rep`, intertwining the
  representation with its twist by `twist` (field `intertwines`);
* an embedding type with a chosen element `embedding`, and a relation `matching`
  between Schwartz–Bruhat functions on the GL chart and arbitrary functions on
  $G_+(F)\times G_-(F)$ in the points of the packet table.

This mirrors `PacketTable.PrincipalData` in
`Langlands.Endoscopy.Classification.LocalPackets`, whose matching targets are
tests on one classical group. Here the target is a function on the product.
In the intended application `rep` is the class of the tempered representation
$\pi_{\phi_+}\boxplus\pi_{\phi_-}$ attached to $\phi_+\oplus\phi_-$, where
$\phi_\pm$ is the standard parameter of the key $y_\pm$. The relation `matching`
is the twisted transfer to $G_+\times G_-$. The structure itself imposes neither
condition: it fixes only the data. The statement is a pure change of normalization
and therefore needs neither.

The definitions on `CompositeData` are:

* `Matches f hp hm`: the test `f` matches the finite sum
  $\sum_k h_{+,k}\otimes h_{-,k}$ of the tensors (`Spectrum.tensor`) of
  connected tests on $G_+$ and $G_-$. Allowing a finite sum, rather than one
  tensor, covers a transfer to the product group that is not a pure tensor.
* `value hp hm`: the product of the two stable packet distributions on this sum,
  $\sum_k S_{y_+}(h_{+,k})\,S_{y_-}(h_{-,k})$. Here $S_y$ is
  `B.S.connectedValue (B.P y) (B.packet y)`, as in `ECR.Endoscopic.value`.
* `extendedTheta f`: the twisted character of the model of `rep` with operator
  `extension`, computed with the Haar measure of the chart.
* `Identity`: `Matches f hp hm → extendedTheta f = value hp hm` for all
  `f`, `hp`, `hm`. This is the composite case of the twisted character
  identity $\tilde f_N(\phi)=f'_{G_+}(\phi_+)\,f'_{G_-}(\phi_-)$ for
  $f'=f_+\times f_-$ (Arthur, Lemma 6.6.3, pp. 357–358).

`CompositeMatch Q α f z` holds when the pullback of `f` along the chart `α` is a finite
linear combination $\sum_k c_k\phi_k$ of tests, each matching a finite sum of
tensors, and `z` is $\sum_k c_k\,\mathrm{value}_k$. It has the shape of
`Langlands.Endoscopy.Tempered.PrincipalMatch`.

## The statement

Assume `Q.Identity`. Let $\mu$ be a Haar measure on $\mathrm{GL}(n,E)$ and
`α : GeneralLinear n E ≃ₜ* Q.glGroup.X` a chart with $\alpha_*\mu$ the Haar
measure of the chart and $\alpha\circ$`glTwist` $=$ `Q.twist`$\circ\alpha$. Let
$\pi$ be an admissible representation with an equivalence `eπ` to the model of
`Q.rep` pulled back along `α`. Let `q : I → π` be a surjection from a
representation $I$ (the standard module in the application) and `Ω` a Whittaker
functional on $I$ spanning the space of Whittaker functionals `functionals U χ I`.
Let `T` be an operator on $I$ in `WhittakerTwist (glTwist σ n hσ) I Ω`. Suppose
that `Q.extension` corresponds under `eπ` and `q` to `T.op`. Then there is an
extension `A : Extension (glTwist σ n hσ) π` with three properties:

1. $A\circ q=q\circ T_{\mathrm{op}}$;
2. $A$ preserves every Whittaker functional of $\pi$ for `U` and `χ`, so $A$ is
   the Whittaker-normalized intertwiner;
3. every `CompositeMatch Q α f z` gives `twistedDistribution μ π ha A f = z`.

The binders are those of `PrincipalBlockStatement`. The lower-degree hypothesis
on ECR1 there is replaced by `Q.Identity`, which is not a statement in lower
degree.

## Sources

* J. Arthur, *The Endoscopic Classification of Representations*, §1.2,
  pp. 11–12 (twisted endoscopic data of $\mathrm{GL}(N)$, simple and composite);
  §6.6, Lemma 6.6.3, pp. 357–358 (the composite product formula
  $f^G(\phi)=f_1^{G_1}(\phi_1)f_2^{G_2}(\phi_2)$, proved as the local form of
  the global Lemma 5.4.2).
* C. P. Mok, arXiv:1206.0882v5, §2.4, p. 19 (endoscopic data and parameters
  for unitary groups) and §7.3, p. 197 (global parameters for a local parameter that is not
  simple).
* AGIKMS, arXiv:2410.13504v3, Appendix D.2, p. 181 (the tempered Levi calculation
  that consumes a single twisted GL trace).
