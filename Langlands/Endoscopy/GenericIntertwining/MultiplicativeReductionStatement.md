# Reduction of Proposition 1.7.2 to same-Levi operators and the ℓ-cocycle

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Proposition 1.7.2 (p. 25) and its proof in §A.6, p. 151. The same-Levi inputs
are Arthur, *The endoscopic classification of representations*, Proposition
2.3.1 and (2.3.28), and Mok, *Endoscopic classification of representations of
quasi-split unitary groups*, Propositions 3.3.1 and 3.3.5.

## The paper's argument

For standard parabolics \(P_i=M_iN_i\) (\(i=1,2,3\)), \(w_1\in W(M_1,M_2)\),
\(w_2\in W(M_2,M_3)\) and an irreducible tempered \(\pi\) of \(M_1\), Proposition
1.7.2 asserts
\(R_{P_1}(w_2w_1,\pi_\lambda)=R_{P_2}(w_2,w_1\pi_\lambda)\circ R_{P_1}(w_1,\pi_\lambda)\).
§A.6 writes each operator as \(R_{P_1}(w_1,\pi_\lambda)=\ell(w_1,\pi_\lambda)\circ
R_{w_1^{-1}P_2|P_1}(\pi_\lambda)\) (see `LeftNormalized.md`) and computes
\[
\begin{aligned}
R_{P_2}(w_2,w_1\pi_\lambda)\circ R_{P_1}(w_1,\pi_\lambda)
&=\ell(w_2,w_1\pi_\lambda)\circ R_{w_2^{-1}P_3|P_2}(w_1\pi_\lambda)\circ
  \ell(w_1,\pi_\lambda)\circ R_{w_1^{-1}P_2|P_1}(\pi_\lambda)\\
&=\ell(w_2,w_1\pi_\lambda)\circ\ell(w_1,\pi_\lambda)\circ
  R_{w_1^{-1}w_2^{-1}P_3|w_1^{-1}P_2}(\pi_\lambda)\circ R_{w_1^{-1}P_2|P_1}(\pi_\lambda)\\
&=\ell(w_2w_1,\pi_\lambda)\circ R_{(w_2w_1)^{-1}P_3|P_1}(\pi_\lambda)
 =R_{P_1}(w_2w_1,\pi_\lambda).
\end{aligned}
\]
The second equality moves \(L(\tilde w_1)\) past the same-Levi operator
(conjugation), the third uses multiplicativity of the same-Levi operators
(Arthur Proposition 2.3.1, Mok Proposition 3.3.1) and Lemma A.6.1.

## The Lean statement

`MultiplicativeReductionStatement` is this computation at the level of
operators, for one representation `π` of `D.M` on a complex vector space `V`,
in a locally compact non-archimedean topological group `G`. Its data:

- parabolics `D`, `E`, `F` (the paper's \(P_1,P_2,P_3\)) and lifts
  `a : Lift D E`, `b : Lift E F`, `w : Lift D F` (the representatives
  \(\tilde w_1,\tilde w_2,\widetilde{w_2w_1}\)) with `p : LiftProduct a b w`,
  i.e. `w.rep = b.rep * a.rep * p.z` with `p.z` central in `D.M`;
- `Q₂ Q₃ : LeviParabolic D.M` and `Q₃' : LeviParabolic E.M`, the paper's
  \(w_1^{-1}P_2\), \((w_2w_1)^{-1}P_3=w_1^{-1}w_2^{-1}P_3\) and \(w_2^{-1}P_3\), with the
  transport facts `h₁ : a.Transports Q₂ E.toLevi`, `h₁' : a.Transports Q₃ Q₃'`,
  `h₂ : b.Transports Q₃' F.toLevi` and `h : w.Transports Q₃ F.toLevi`;
- scalars `κ₁ κ₂ κ : ℂ`, the constants of \(\ell(w_1,\pi_\lambda)\),
  \(\ell(w_2,w_1\pi_\lambda)\) and \(\ell(w_2w_1,\pi_\lambda)\);
- intertwining maps `A₁ : I_D(π) → I_{Q₂}(π)`, `B : I_{Q₂}(π) → I_{Q₃}(π)`,
  `A : I_D(π) → I_{Q₃}(π)` and `A₂ : I_E(a π) → I_{Q₃'}(a π)`, standing for
  \(R_{w_1^{-1}P_2|P_1}(\pi_\lambda)\), \(R_{w_1^{-1}w_2^{-1}P_3|w_1^{-1}P_2}(\pi_\lambda)\),
  \(R_{(w_2w_1)^{-1}P_3|P_1}(\pi_\lambda)\) and \(R_{w_2^{-1}P_3|P_2}(w_1\pi_\lambda)\).

Its hypotheses:

1. `B.comp A₁ = A` (multiplicativity of the same-Levi operators);
2. `(h₁'.left π 1).comp B = A₂.comp (h₁.left π 1)`, i.e.
   \(L(\tilde w_1)\circ R_{w_1^{-1}w_2^{-1}P_3|w_1^{-1}P_2}(\pi_\lambda)=
   R_{w_2^{-1}P_3|P_2}(w_1\pi_\lambda)\circ L(\tilde w_1)\) (conjugation);
3. `p.LeftCocycle h₁' h₂ h π κ₁ κ₂ κ` (Lemma A.6.1 on \(Q_3\to Q_3'\to P_3\)).

Its conclusion is
`h.normalized π κ A = (F.map (p.cast π)) ∘ (h₂.normalized (a.act π) κ₂ A₂) ∘ (h₁.normalized π κ₁ A₁)`,
that is \(R_{P_1}(w_2w_1,\pi)=R_{P_2}(w_2,w_1\pi)\circ R_{P_1}(w_1,\pi)\) with each
\(R_{P}(x,\cdot)\) written as \(\ell(x,\cdot)\circ R_{x^{-1}P'|P}(\cdot)\) and the target
\(I_{P_3}(w_2(w_1\pi))\) identified with \(I_{P_3}((w_2w_1)\pi)\) by
`LiftProduct.cast`.

## Scope

The statement is the formal part of the §A.6 argument; it contains no
intertwining integrals, \(L\)- or \(\epsilon\)-factors. The analytic inputs (the
decomposition of \(R_P(w)\), the same-Levi multiplicativity and conjugation, and
Lemma A.6.1 for the paper's scalars) enter only as the hypotheses above.
Because it is a statement for a single representation `π`, it applies to each
\(\pi_\lambda\) separately, at any \(\lambda\) where the operators involved are
defined.

The file states the reduction and does not prove it.
