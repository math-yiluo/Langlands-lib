# Constancy of the twisted Whittaker sign on a line: proof

`Langlands.Endoscopy.TwistedGL.flatWhittaker` proves `FlatWhittakerStatement`,
the compact-model criterion behind the continuation of the Whittaker
normalization in AGIKMS, pp. 70–71 (source `agikms-2410-13504-v3-pdf`). The
proof follows the countable-zero-set argument sketched in the Markdown page of
the statement. No analytic choice of Whittaker generators is made.

## Notation

Fix a nonarchimedean field \(F\), smooth blocks \(\pi\) on a block shape
\(D\) and a parameter vector \(s\). Write \(I_t\) for the normalized induction
at \(t\), \(E_t : I_0 \to I_t\) for `extendParameterEquiv π 0 t`, which keeps
the restriction to the maximal compact subgroup, and \(W_t = E_t W E_t^{-1}\)
for `flatOperator W t`. Let \(N\) be the upper unipotent subgroup and \(\chi\)
the entrywise character of \(\psi\). For \(y\in\mathbb C\), \(\mathcal L_y\)
is the space of \((N,\chi)\)-equivariant functionals on \(I_{ys}\).

## Proof

Suppose that some \(\Omega\in\mathcal L_{z_0}\) and \(f\in I_{z_0 s}\) satisfy
\(\Omega(W_{z_0 s} f)\ne\Omega(f)\). We derive a contradiction.

**Two eigenvectors.** The hypothesis at zero gives \(\Omega_0\ne 0\) on
\(I_0\) with \(\Omega_0\circ W=\Omega_0\); choose \(f_0\) with
\(\Omega_0(f_0)\ne0\) and put \(v_+=f_0+Wf_0\). Since \(W\) is involutive,
\(Wv_+=v_+\), and \(\Omega_0(v_+)=2\Omega_0(f_0)\ne 0\). With
\(g=E_{z_0s}^{-1}f\) put \(v_-=g-Wg\). Then \(Wv_-=-v_-\) and
\(\Omega(E_{z_0s}v_-)=\Omega(f)-\Omega(W_{z_0s}f)\ne0\). Since
\(E_0\) is the identity (`compactRestriction_injective`), \(v_+\) is detected
by \(\Omega_0\) at the point \(0\) of the line and \(v_-\) by \(\Omega\) at
\(z_0\).

**The sign.** Fix \(y\) and a nonzero generator \(\Omega_y\) of
\(\mathcal L_y\). For \(u\in N\), the twisted equivariance gives
\(W_{ys}(I_{ys}(u)x)=I_{ys}(\theta u)\,W_{ys}x\), where \(\theta\) is
`glTwist c n hc`. By `glTwist_mem_upper` and
`entrywiseCharacter_upperTwist`, which uses \(\psi\circ c=\psi\), the pinned
twist preserves \(N\) and \(\chi\). Hence \(\Omega_y\circ W_{ys}\) lies in
\(\mathcal L_y\) and equals \(a\,\Omega_y\) for some \(a\in\mathbb C\). As
\(W_{ys}E_{ys}=E_{ys}W\), evaluation at \(E_{ys}v_\pm\) gives
\[
  \Omega_y(E_{ys}v_+) = a\,\Omega_y(E_{ys}v_+), \qquad
  -\Omega_y(E_{ys}v_-) = a\,\Omega_y(E_{ys}v_-).
\]
If \(\Omega_y(E_{ys}v_+)\ne0\), then \(a=1\) and \(\Omega_y(E_{ys}v_-)=0\).
So at every \(y\) one of \(E_{ys}v_+\), \(E_{ys}v_-\) lies in
\(\ker\Omega_y\). Because \(\mathcal L_y\) is the line through
\(\Omega_y\), `functionalKernel_le_relations` puts this kernel inside the
character relations of \(I_{ys}\).

**Compact averages.** Let \(S_k\) be the compact open exhaustion
`unipotentExhaustion` of \(N\). The entrywise character has open kernel: it
is trivial in rank zero and is the continuous standard character otherwise
(`isOpen_ker_of_continuous_complex_character`). For each \(k\) and \(t\) let
\[
  P_k(t) = E_t^{-1}\circ A_{k,t}\circ E_t \in \operatorname{End}(I_0),
\]
where \(A_{k,t}\) is the \(\chi\)-twisted average over \(S_k\) on \(I_t\)
(`characterAverage`). The module repeats, under private names, the private
`flatCharacterAverage`, its chart formula and `isEntireFamily_flatCharacterAverage`
of `Langlands.Representation.NormalizedIntertwining.CocycleCompactWhittaker`:
\(P_k(t)w\) is a finite combination of compact chart translations, so it is
an entire family in \(t\). Composing with \(y\mapsto ys\), every linear form of
\(P_k(ys)w\) is an entire function of \(y\).

Every equivariant functional \(J\) on \(I_t\) satisfies
\(J(E_tP_k(t)w)=J(E_tw)\) (`functional_characterAverage`). Hence
\(P_k(0)v_+\ne0\) and \(P_k(z_0s)v_-\ne0\) for every \(k\). On the other
hand, a relation is killed by \(A_{k,t}\) for all large \(k\)
(`eventually_characterAverage_eq_zero`). By the previous step, for every
\(y\) there is a \(k\) with \(P_k(ys)v_+=0\) or \(P_k(ys)v_-=0\).

**Countability.** For each \(k\) choose linear forms \(\ell_k^\pm\) with
\(\ell_k^+(P_k(0)v_+)=1\) and \(\ell_k^-(P_k(z_0s)v_-)=1\). The entire
functions \(y\mapsto\ell_k^\pm(P_k(ys)v_\pm)\) are not identically zero, so
their zero sets are countable (`eq_zero_of_not_countable`). By the previous
step these countably many countable sets cover \(\mathbb C\), which is
impossible because \(\mathbb R\) is uncountable. Hence
\(\Omega(W_{z_0s}f)=\Omega(f)\) for every \(z_0\), \(\Omega\) and \(f\).

## Lean structure

- `false_of_detected_pair`: the countability argument for any countable family
  of projections \(P_k(y)\) whose linear forms are entire.
- `flatAverage`, `flatAverage_chartFormula`, `isEntireFamily_flatAverage`,
  `analyticAt_flatAverage`, `functional_flatAverage`: the transported averages,
  their analyticity along the line and their invariance under equivariant
  functionals.
- `false_of_line_detection`: two vectors detected at two points of the line,
  one of which is killed at every point by a functional whose kernel lies in
  the relations, give a contradiction.
- `kernel_le_relations_of_generator`, `isOpen_ker_entrywiseCharacter`,
  `extendParameterEquiv_self_apply`: the one-dimensional kernel criterion, the
  open kernel of the entrywise character and the trivial transport.
- `flatWhittaker`: the eigenvectors, the sign computation and the final
  contradiction.
