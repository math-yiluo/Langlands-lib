# Properness of semisimple twisted orbits over a local field

This module proves `SemisimpleOrbitProperStatement` ([Source](Source.md)):

```
theorem semisimpleOrbitProper : SemisimpleOrbitProperStatement
```

This is Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.4.11(i). Let $F$ be a nonarchimedean local field of characteristic
zero, $G$ an affine connected reductive group over $F$, $\theta$ an
automorphism of $G$ with finite geometric outer order, and $p\in G(F)$ a
twisted semisimple point with a semisimple model. Let $H$ be the group of
rational points of the neutral component of the model's centralizer. Then the
twisted orbit map $H\backslash G(F)\to G(F)$, $Hx\mapsto x^{-1}p\,\theta(x)$,
is proper.

## Proof

The proof applies the reduction `semisimpleOrbitProper_of_geometricClass`
([SemisimpleOrbitProperReduction](SemisimpleOrbitProperReduction.md)) to two
geometric inputs about the set $O_p=$ `geometricClass θ p`
([GeometricClass](GeometricClass.md)). This set consists of the rational points
whose image in $G(\bar F)$ lies in the $\theta$-twisted class of $p$.

- **Closedness.** `GeometricClassClosedStatement` says that $O_p$ is closed in
  $G(F)$ for twisted semisimple $p$. It is obtained as
  `geometricClassClosed_of_twistedClassZariskiClosed twistedClassZariskiClosed`.
  The theorem `twistedClassZariskiClosed`
  ([TwistedClassZariskiClosed](TwistedClassZariskiClosed.md)) says that over an
  algebraically closed field the twisted class of a twisted semisimple point is
  Zariski closed. The reduction
  `geometricClassClosed_of_twistedClassZariskiClosed`
  ([GeometricClassClosedReduction](GeometricClassClosedReduction.md)) applies it
  to the base change of $G$ to $\bar F$. It then passes to rational points
  closed in the topology of the local field.
- **Relative openness.** `rationalClassOpen`
  ([RationalClassOpen](RationalClassOpen.md)) proves
  `RationalClassOpenStatement`: for every $z\in G(F)$ the rational twisted
  class $\{x^{-1}z\,\theta(x):x\in G(F)\}$ equals $U_z\cap O_z$ for some open
  $U_z\subseteq G(F)$. This is Platonov–Rapinchuk–Rapinchuk, *Algebraic Groups
  and Number Theory*, vol. I, 2nd ed., Corollary 3.9, applied to the
  twisted-conjugation action.

The reduction combines these facts as follows. The geometric class $O_p$ is a
disjoint union of rational twisted classes, each relatively open in it, so the
rational class of $p$ is closed in $O_p$ and hence in $G(F)$. The topological
criterion `isProperMap_cosetOrbit_of_isClosed`
([OrbitProperCriterion](OrbitProperCriterion.md)) then gives properness. It
uses three further facts. The group $G(F)$ is a σ-compact locally compact
group acting continuously. The orbit map onto a locally compact orbit is
open, by the Baire category argument. Finally, $H$ has finite index in the
stabiliser of $p$.
