# The scalar action and the dual constituent of the smaller mixed induction

`mixedAction` proves [MixedActionStatement](MixedAction.md). The argument follows §7.6 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, pp. 132–135. For the smaller induction $\pi'\subset I_{P'}(\pi'_{M'})$, the hypotheses supply only the distributional relation (A-LIR). The paper gets the scalar relation (LIR) by checking the conditions of Lemma 1.10.2, pp. 31–32. It checks these conditions with Lemma 7.6.1 on the Aubert dual side and Aubert duality. The Lean proof uses the five implications assumed in the statement, `MixedHeadStatement`, `MixedRealizationStatement`, `MixedAubertStatement`, `FiniteActionOrderStatement` and `ActsOfALIRStatement`, together with the fields of `C : MixedAction R p N q H h L M`.

## The dual side

The proof applies [MixedRealizationStatement](MixedRealization.md), with `MixedHeadStatement` as its first argument, to the dual presentation `q, H` and the inner presentation `h, L`. It uses the diagonal key `C.d`, the families `C.F` and `C.V`, the comparison `C.T` and the data `C.modules`. The remaining hypotheses are `C.tempD`, `C.pairedD`, `C.independent₀`, `C.transfer₀`, `C.inner`, `C.dual` and `C.independent`. The result has two parts:

* an element of `MixedInputs M (MixedAubert.counts q H)`;
* for every residual occurrence $i$ of the inner presentation, every summand label `H.label (C.F.quotient i) b` occurring once in the packet at `y`, together with an inner summand $l$ satisfying `H.label (C.F.quotient i) b = C.V.quotient (L.matchOcc ⟨i,l⟩)`.

## The conditions of Lemma 1.10.2 and the action

[MixedAubertStatement](MixedAubert.md) is applied to `p, N, q, H` and `M`. It also takes the inputs just obtained, the comparison `C.J` and independence `C.independent` at `y`. Its conclusion gives `N.MultiplicityFree` and `N.Disjoint`, which are the second and third conjuncts of the statement. It also gives, for every residual class $a$ of `p`,

$$
\mathrm{summands}\bigl(b\mapsto J(N(a,b))\bigr)=\mathrm{summands}\bigl(H(J_0(a),\cdot)\bigr),
$$

where $J$ and $J_0$ are `C.J.ambient` and `C.J.residual`. The conclusions for `H` are not used.

The field `C.order` (`MixedFiniteAction`) gives a finite group $Y$, a map of words to $Y$ and, for each residual class, a monoid representation of $Y$ through which the extended self-intertwiners factor. `FiniteActionOrderStatement` gives a positive power equal to the identity for each word and class. With `C.realize`, multiplicity freedom, disjointness, `C.paired`, `C.characters`, `C.ecr` and `C.alir`, [ActsOfALIRStatement](../Classification/ActsOfALIRStatement.md) gives `R.Acts p N`, the first conjunct.

## The marked occurrence

Let $j=\langle j_1,b_0\rangle$ be an occurrence of `N`, and let $i$ be a residual occurrence of `h` with $J_0(\ell(j_1))$ = `C.F.quotient i`, where $\ell$ is the label map of the residual packet of `p`. By `N.preserves j`, the ambient label at `N.matchOcc j` is `N.label (ℓ j₁) b₀`. The multiset identity at the class `toSupport j₁` then puts $J$ of this label in the summands of $H(J_0(\ell(j_1)),\cdot)$. Hence some summand $b$ has `H.label (J₀ (ℓ j₁)) b` equal to it. The type of $b$ depends on the inducing class. Reverting $b$ and rewriting with the assumed equality makes $b$ a summand of `H` at `C.F.quotient i`.

The second part of the dual side result, at $i$ and $b$, gives multiplicity one of this label in the packet at `y` and the inner summand $l$. Then `MixedHeadStatement` is applied to the ambient family `C.V` and the comparison `C.U`, with base parameter `M.extend M.base`. Its hypotheses are `C.tempE`, `C.pairedE`, `C.independent` and `C.transfer`, and it is evaluated at the occurrence `L.matchOcc ⟨i,l⟩`. Its second conjunct gives an occurrence $k$ of the packet at `y` with label `C.V.quotient (L.matchOcc ⟨i,l⟩)` and

$$
\mathrm{sign}_y(k,s)=\mathrm{sign}_t\bigl(L.\mathrm{matchOcc}\,\langle i,l\rangle,\ U.\mathrm{erase}\,s\bigr)
$$

for every $s$. Rewriting along the equalities above identifies the label at $k$ with `C.J.ambient` of the ambient label at `N.matchOcc j`. The same rewriting turns the multiplicity-one statement into multiplicity one of the label at $k$. This gives $k$ and $l$ in the last conjunct, with the occurrence `N.matchOcc j` from the statement.
