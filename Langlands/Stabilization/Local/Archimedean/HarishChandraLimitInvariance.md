# Invariance of Harish-Chandra preimages under the torus

Let \(\mathfrak g\) be a complex Lie algebra with enveloping algebra
\(U(\mathfrak g)\), and let \(\mathfrak h\) be a split Cartan subalgebra
with root part \(\mathfrak q\) (`rootSubmodule H`, the sum of the
nonzero weight spaces). The module supplies the invariance step in the
proof of the decay statement of Mœglin–Waldspurger IX.1.5, Lemma (ii).
The torus element \(\exp X_j\), with \(X_j\) fixed by \(\sigma\), acts on
\(U(\mathfrak g)\). It fixes the element \(V\), and \(\Gamma_\sigma\) is
equivariant for this action, so the preimage of \(V\) under
\(\Gamma_\sigma\) is invariant.

## A lemma on eigenspaces

`mem_of_mem_iSup_eigenspace`: let \(D\) be an endomorphism of a complex
vector space \(M\), and let \(E_c \subseteq \ker(D - c)\) be submodules
indexed by \(c \in \mathbb{C}\). If \(m \in \sum_c E_c\) and \(D m = 0\),
then \(m \in E_0\). Write \(m = m_0 + m'\) with \(m_0 \in E_0\) and
\(m' \in \sum_{c \ne 0} E_c\). Then \(D m' = 0\), so \(m'\) lies both in
\(\ker D\) and in \(\sum_{c \ne 0} \ker(D - c)\). Eigenspaces for distinct
eigenvalues are independent (`Module.End.eigenspaces_iSupIndep`), so
\(m' = 0\).

## The automorphism of the enveloping algebra

- `envelopingMap τ`: the algebra endomorphism \(\tilde\tau\) of
  \(U(\mathfrak g)\) extending a Lie algebra endomorphism \(\tau\) of
  \(\mathfrak g\), with \(\tilde\tau(\iota x) = \iota(\tau x)\)
  (`envelopingMap_ι`).
- `innerDerivation a`: the derivation \(u \mapsto a u - u a\).
- `expWeightPart a ρ c`: the vectors \(u\) with \(a u - u a = c u\) and
  \(\rho u = e^c u\), for an algebra endomorphism \(\rho\). A product of a
  vector of part \(c\) and a vector of part \(d\) lies in part \(c + d\)
  (`mul_mem_expWeightPart`), because \(u \mapsto a u - u a\) is a
  derivation, \(\rho\) is multiplicative and \(e^{c+d} = e^c e^d\). So the
  sum of the parts is closed under multiplication
  (`mul_mem_iSup_expWeightPart`). It contains the scalars, in part \(0\).
  If it contains \(\iota(\mathfrak g)\), it is all of \(U(\mathfrak g)\)
  (`mem_iSup_expWeightPart`). The proof lifts an element to the tensor
  algebra and inducts on it.
- `envelopingMap_eq_self_of_commute`: let \(X \in \mathfrak h\), and let
  \(\tau\) be an automorphism of \(\mathfrak g\) acting on every weight
  space \(\mathfrak g_\chi\) by \(e^{\chi(X)}\) (`IsWeightExponential`).
  Then \(\tilde\tau(V) = V\) for every \(V \in U(\mathfrak g)\) that
  commutes with \(\iota X\). For \(x \in \mathfrak g_\chi\) the element
  \(\iota x\) lies in part \(\chi(X)\) for \(a = \iota X\) and
  \(\rho = \tilde\tau\): indeed \([\iota X, \iota x] = \iota[X, x] =
  \chi(X)\, \iota x\) and \(\tilde\tau(\iota x) = e^{\chi(X)}\iota x\).
  Since \(\mathfrak g\) is the sum of the weight spaces
  (`iSup_weightSpace_toSubmodule_eq_top`), the parts span
  \(U(\mathfrak g)\). The lemma on eigenspaces, applied with
  \(D = \operatorname{ad}(\iota X)\), puts \(V\) in part \(0\), where
  \(\tilde\tau\) acts by \(e^0 = 1\).

## Equivariance of \(\Gamma_\sigma\)

Let \(\sigma\) be a linear endomorphism of \(\mathfrak g\) and \(\tau\) a
Lie algebra endomorphism commuting with \(\sigma\). Let \(\rho\) be an
endomorphism of \(\mathfrak q\) with \(\rho(y) = \tau(y)\).

- `envelopingMap_cartanEnveloping`: if \(\tau\) fixes \(\mathfrak h\)
  pointwise, then \(\tilde\tau\) fixes the image of
  \(\operatorname{Sym}(\mathfrak h)\) in \(U(\mathfrak g)\). The
  symmetrization map is natural
  (`map_symmetricAlgebraSymmetrize`), and \(\tau\) acts trivially on the
  generators \(h \in \mathfrak h\).
- `envelopingMap_twistedCommutator`: for \(x \in \mathfrak g\) and
  \(u \in U(\mathfrak g)\),
  \(\tilde\tau\bigl(u\,\sigma(x) - x\,u\bigr) =
  \tilde\tau(u)\,\sigma(\tau x) - \tau(x)\,\tilde\tau(u)\), using
  \(\tau\sigma = \sigma\tau\).
- `lift_envelopingMap`: the same identity for the extension to the
  tensor algebra of \(\mathfrak q\). The operator attached to
  \(\operatorname{Tens}(\rho)(t)\), applied to \(\tilde\tau(u)\), equals
  \(\tilde\tau\) of the operator attached to \(t\), applied to \(u\).
  The proof is by induction on \(t\).
- `symmetricHarishChandraMap_map_symTensMap`: if moreover \(\tau\) fixes
  \(\mathfrak h\) pointwise, then
  \(\Gamma_\sigma \circ (\operatorname{Tens}(\rho) \otimes 1) =
  \tilde\tau \circ \Gamma_\sigma\) on
  \(\operatorname{Sym}(\mathfrak q) \otimes \operatorname{Sym}(\mathfrak h)\).
  On \(t \otimes m\), the element \(\Gamma_\sigma(t \otimes m)\) is the
  operator of \(t\) applied to the image of \(m\), which \(\tilde\tau\)
  fixes.
- `map_symTensMap_transportFamily`: let \(\Gamma_\sigma\) be injective,
  let \(\tilde\tau(V) = V\), and let \(u\) be a family with
  \(\Gamma_C(u(C)) = V\) for every \(C\) (the maps `hcFamilyMap`). Let
  \(C\) satisfy \(\sigma(C y) - C y = y\) on \(\mathfrak q\). Then the
  transported element \(W = (\operatorname{Tens}(C) \otimes 1)\,u(C)\)
  (`transportFamily`) satisfies
  \((\operatorname{Tens}(\rho) \otimes 1)\,W = W\). Both sides have image
  \(V\) under \(\Gamma_\sigma\): the right side by
  `symmetricHarishChandraMap_transportFamily`, and the left side by
  equivariance and \(\tilde\tau(V) = V\).
