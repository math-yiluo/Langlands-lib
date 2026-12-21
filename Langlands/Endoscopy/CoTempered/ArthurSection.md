# Regular common-Levi values and naturality

`ArthurSectionNaturalityStatement` concerns the step before left translation in
Arthur (2.3.25) and Mok (3.3.42). It states a consequence of the integral
formula and uniqueness of meromorphic continuation. Its conclusion is equality
on all smooth induced sections, after applying any isomorphism of the
inducing modules on their common carrier.

## The input on a line

Fix `D` and `Q` with the same Levi. The flat extension of a section `f` has
value $e^{zH(x)} f(x)$ at $x$. Here `ArthurSection.value` requires
$H(pk)=a(\operatorname{pr}_M p)$ on a compact open Iwasawa model, where
$a$ is the continuous real additive direction of the twist. The source is
`D.sections π` with its positive half modulus. The line, measure and scalar
factors are common to the two representations. Different target parabolics
can use different lines.

For the Arthur application, `L z` and `epsilon z` are the Artin factors of
$\rho_{Q|D}^\vee\circ\phi_{\psi_z}$ for the twisted **Levi** Arthur
parameter, with the same additive character throughout. The quotient
measure is the one used for the unnormalized same-Levi operator. On the
nonempty open convergence region `ArthurSection.factor` is

$$
 \frac{\gamma_A(0,\psi_z,\rho_{Q|D}^\vee,\psi_F)}
      {\epsilon(1/2,\psi_z,\rho_{Q|D}^\vee,\psi_F)}
 = \frac{\epsilon_z(0)L_z(1)}{L_z(0)\epsilon_z(1/2)}.
$$

`Integral` requires a function on $(N_D\cap N_Q)\backslash N_Q$ with the
specified values on every representative, scalar absolute integrability
and equality of the normalized integral with the proposed number.
`Regular π F` requires, for every section, point $g$ and smooth dual test
$\ell$, a meromorphic function of $z\in\mathbb C$ analytic at zero. On the
region it is the normalized integral of
$e^{zH(ug)}\ell(f(ug))$. At zero it is
$\ell((F_{Q|D}f)(g))$. There is no division by a possibly singular
normalizing factor at zero.

The proposition assumes these regular specializations for both operators,
closedness of the Levi and smoothness of the target inducing representation.
It applies to arbitrary supplied factor functions with the indicated
nonvanishing on the region. The Artin interpretation, Haar normalization
and existence of the continuations are external to the proposition. The
same line can be used for two realizations of one parameter because their
inducing modules are being compared by an isomorphism, with a common
normalization. The page states only the implication from such data.

## Sources

* AGIKMS, *Local intertwining relations and co-tempered A-packets of
  classical groups*, arXiv:2410.13504v3, §1.7, pp. 24–25 and Appendix A.6,
  p. 151, the integral before Lemma A.6.1. The latter uses tempered notation.
  The use of $\phi_{\psi_z}$ here follows the definition in §1.7.
* Arthur, *The Endoscopic Classification of Representations*, §2.3,
  p. 95, (2.3.25)–(2.3.28), and Mok, *Endoscopic classification of
  representations of quasi-split unitary groups*, arXiv:1206.0882v5,
  pp. 66–67, (3.3.41)–(3.3.45), for the decomposition with an Arthur parameter.
