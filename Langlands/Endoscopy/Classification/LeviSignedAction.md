# Comparing a paired extension with the signed action on the Levi

`PacketTable.Transfers.Operators.LeviSignedStatement` is the algebraic part of
the construction of the paired extension in [AGIKMS, §§1.10, 6.2 and Lemma
6.3.1](https://arxiv.org/abs/2410.13504v3). The idea of permuting equal
factors and twisting individual factors also appears in KMSW, chapter 2,
§2.5, in the unitary and linear settings. The present statement is derived
on the packet table for classical groups. It requires its own hypotheses on
the lifts and twists.

## Model and inputs

Fix `R : D.Operators`, a presentation `p`, and a residual class `c`. Write
$L=R.\mathrm{linear}$ and $\pi= L.\mathrm{inducing}\ p\ c$. Its space is

$$
 \left(\bigotimes_{j\in\mathrm{Fin}(p.t)} V_{p.\mathrm{gl}(j)}\right)
 \otimes V_c,
$$

where $V_b$ is the chosen `LocalGroup.model` of `L.rep b` and $V_c$ is the
chosen model of the residual irreducible class. The action is the binary
external tensor product of the finite GL product with the residual action.
Assume this inducing representation is admissible and irreducible.

`GeneralLinear.Twists` supplies a group automorphism $\theta_b$ and a linear
equivalence $T_b$ for each block label. At every occurring label require
$T_b^2=1$ and $T_b\pi_b(m)=\pi_b(\theta_b(m))T_b$. The data are shared
by repeated occurrences. In an application one has to take the normalized
twists, for example the descents in `TwistedGL.IsArthurDescent`. The
displayed algebraic requirements alone do not determine their signs.

`SignedLifts` says that the fixed representative in `R.lift p w` acts on
Levi points by the signed permutation with these $\theta_b$ on the GL
factors and fixes the residual coordinate. For $w=(f,\sigma)$ the entry at
$j$ comes from $\sigma^{-1}j$ and is twisted if $f_j=1$. This choice makes
the lift independent of the residual packet component, in accordance with
the type of `R.lift`. Put $A_w=$ `U.signed w` from the [signed tensor
construction](SignedTensor.md), and $T_w=A_w\otimes 1=$ `U.levi w c`.

## Assertions

* $T_w\pi(m)=\pi(\alpha_w(m))T_w$ for the given lift action $\alpha_w$.
  Consequently the extension $E_{w,a}$ in `R.extension p w a c`, from
  inverse pullback to $\pi$, is $zT_w$ for some complex scalar. `ScalarAt`
  expresses this equality of linear maps.
* `ChangeCancels` gives $\pi(l)E_{w,a}(\pi\circ\alpha_w^{-1})(l^{-1})=
  E_{w,a}$ for every Levi element $l$. This is the cancellation on values
  of sections for left multiplication of the lift by $l$. Any application
  to normalized unpaired intertwiners must separately justify their change
  by the inverse factor.
* Fix one packet occurrence $k$ of $c$. If for all $w,a$ the scalar is the
  character $\chi_k(a)$ of the **full** residual quotient, then
  `ResidualFormula` gives
  $\pi(1,\epsilon)E_{w,a}=\chi_k(a)(A_w\otimes\pi_c(\epsilon))$ for
  every residual element $\epsilon$, including an element of the other
  component in the even orthogonal case. Furthermore
  $E_{ww',a+a'}=E_{w,a} E_{w',a'}$, precisely `ExtensionMultiplicative`.

The last implication isolates the need to identify the scalar, which in
§1.10 uses a twisted endoscopic identity. This statement makes no transfer,
regularity or packet multiplicity assertion.
