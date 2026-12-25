# Recovering the paired extension from an action on sections: proof

`Langlands.Endoscopy.Tempered.sectionPairing` proves
[`SectionPairingStatement`](SectionPairingStatement.md) at all nine universe
levels. The first assertion is the theorem `sectionAction`. The second is
`signedSectionPairing`, which applies `sectionAction` to the sections of the
induced representation of a signed block presentation. The statement page
places the result in AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, §1.10 and the proof of Lemma 6.2.1. The proof
below uses only the hypotheses of the statement and the declarations named
here. The theorems `sectionAction`, `smooth_coefficients`,
`eq_pairedOp_of_word`, `normalized_pairedOp` and `signedSectionPairing` are
in the namespace `Langlands.Endoscopy.Tempered`; names of the form
`PacketTable.…` are in the namespace `Langlands.Endoscopy.Classification`.

## Evaluation at the identity

Let \(H\) be a finite group acting by \(T\) on the smooth sections
`SmoothFunctions P σ` of a smooth coefficient representation \(\sigma\) of
\(P\) on \(V\). Let \(A_h\) be linear automorphisms of \(V\) and \(N_h\) maps
from sections to \(V\) with

\[
(T_h f)(1)=A_h N_h(f),\qquad N_h(T_k f)=A_k N_{hk}(f).
\]

Fix \(h,k\in H\) and \(v\in V\). The section
`Langlands.Induction.compactLocalSection` of \(\sigma\) at the point \(1\)
with value \(A_{hk}v\), taking the whole quotient as the prescribed open
set, has the value \(A_{hk}v\) at the identity
(`Langlands.Induction.compactLocalSection_apply`). Its construction uses the
smoothness of \(\sigma\). Call it
\(f_0\) and put \(f=T_{(hk)^{-1}}f_0\). Since \(T\) is a representation,
\(T_{hk}f=f_0\). The first identity gives \(A_{hk}N_{hk}(f)=f_0(1)=A_{hk}v\),
and injectivity of \(A_{hk}\) gives \(N_{hk}(f)=v\). Evaluating
\(T_{hk}f=T_hT_kf\) at the identity and applying the first identity and then
the second,

\[
A_{hk}v=(T_hT_kf)(1)=A_h N_h(T_kf)=A_hA_kN_{hk}(f)=A_hA_kv .
\]

So \(A_{hk}=A_hA_k\). Taking \(h=k=1\) gives \(A_1A_1=A_1\), and cancelling
the injective \(A_1\) gives \(A_1=1\). Hence \(h\mapsto A_h\) is a
representation \(\rho\) of \(H\) on \(V\), with \(\rho(h)=A_h\) by
definition.

For the `FinitePairedAction` of \(A_h\) the proof takes the group \(H\)
itself, the element \(h\), which has finite order because \(H\) is finite
(`isOfFinOrder_of_finite`), the action \(\rho\) and the trivial character.
The required identity \(A_h=1\cdot\rho(h)\) holds by definition of \(\rho\).

## Signed block presentations

Fix a `PacketTable` presentation \(p\) whose ambient group is
nonarchimedean, an inducing class \(c\), translates \(L\) of the normalized
operators that are natural and compose, and a homomorphism
\(T\colon\mathcal N\to\operatorname{End}(I_P(\pi))\), with
\(\mathcal N\) = `p.Normalizer`, that agrees with the paired self-maps on all
words. The space \(I_P(\pi)\) (`R.Space p c`) consists of the smooth
sections for the inducing representation pulled back along the parabolic
projection and twisted by the smooth normalizing character `half` of the
parabolic model.

- `smooth_coefficients`: this coefficient representation is smooth. The
  inducing representation is admissible
  (`PacketTable.Transfers.Operators.inducing_admissible`), hence smooth; its
  pullback along the continuous projection is smooth
  (`Langlands.isSmooth_comp`); twisting by the smooth character `half`,
  whose kernel is open, preserves smoothness (`Langlands.isSmooth_twist_iff`).
- `eq_pairedOp_of_word`: \(T_h\) equals the paired operator
  `R.pairedOp p c h` (`PacketTable.Transfers.Operators.pairedOp`), the
  normalized operator of the Weyl component of \(h\) followed by the induced
  map of the extension attached to \(h\). The two functions agree after
  composition with `p.word`, because the self-map of a word is the paired
  operator of its class
  (`PacketTable.Transfers.Operators.selfMap_eq_pairedOp`, a definitional
  equality), and `p.word` is surjective
  (`PacketTable.Presentation.word_surjective`).
- `normalized_pairedOp`: write \(h=(a,w)\) and \(h'=(a',w')\), and let
  \(E_{h'}\) be the extension attached to \(h'\). For every section \(f\),

  \[
  \bigl(R_P(w)\,\mathrm{pairedOp}_{h'}f\bigr)(1)
  =E_{h'}\bigl((R_P(ww')f)(1)\bigr).
  \]

  `PacketTable.Transfers.Operators.Translates.Natural`, applied to
  \(E_{h'}\) viewed as an equivalence from the translate \(w'\pi\) to
  \(\pi\), moves \(E_{h'}\) across the normalized operator: the left side
  equals \(E_{h'}\) applied to \((L(w,w')R_P(w')f)(1)\).
  `PacketTable.Transfers.Operators.Translates.Composes` identifies
  \(L(w,w')R_P(w')f\) with \(R_P(ww')f\) at the identity, and \(ww'\) is
  the Weyl component of \(hh'\).

`signedSectionPairing` applies `sectionAction` to \(H=\mathcal N\), the
coefficient representation of `smooth_coefficients`, the action \(T\), the
extensions \(A_h=E_h\), and the normalized values \(N_h(f)=(R_P(w)f)(1)\)
for \(h=(a,w)\). The first identity is
`PacketTable.Transfers.Operators.pairedOp_apply` after
`eq_pairedOp_of_word`, and the second is `normalized_pairedOp` after
`eq_pairedOp_of_word`. The group \(\mathcal N\) is finite by the instance
in the module `Langlands.Endoscopy.Classification.NormalizerGroup`.
`sectionAction` returns a representation \(\rho\) of \(\mathcal N\) with
\(\rho(h)=E_h\). Multiplicativity of \(\rho\) at \((a,w)\) and
\((a',w')\), whose product is \((a+a',ww')\) in the additive notation of
the first factor, is the identity

\[
E_{(a+a',\,ww')}v=E_{(a,w)}\bigl(E_{(a',w')}v\bigr)
\]

for every \(v\); this is
`PacketTable.Transfers.Operators.ExtensionMultiplicative`. For a word
\(u\), the extension of `R.op p u c` is \(E_{\mathrm{word}(u)}\), so the
`FinitePairedAction` of `sectionAction` at `p.word u` is the second
conclusion.

The action hypothesis is used only through `sectionAction`; no instance of
`PacketTable.Transfers.Operators.MultiplicativeActionStatement` is invoked.
