# Spectral restriction beyond irreducible representations

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.2.4, pp. 328–332, apply the restriction (2) to characters of induced representations in (3)–(7). These representations can be reducible. `FiniteRestrictionStatement` extends the generator formula of `SpectralRestrictionStatement` to every admissible finite-length smooth representation of the ambient group.

Use the rational extension \(G\xrightarrow{i} H\xrightarrow{q}D\), the origin \(t\) with \(ti(g)=i(\theta(g))t\), and the full `TwistExtension.Untwists` hypotheses, including generation by \(q(Z(H))\) and \(q(t)\). Assume \(D/q(Z(H))\) finite. Both \(G,H\) are locally compact Hausdorff, totally disconnected and sigma compact with Borel measurable structures and chosen Haar measures \(dg,dh\). The group \(H\) is nonarchimedean, and \(D\) is a commutative group with a topology.

There is a unique linear map \(L\) from the span of admissible irreducible distribution characters of \(H\) to distributions on \(G\) with range the span `twistedSpectrum` and the following properties. The latter span uses invertible twisting operators with irreducible underlying admissible action. Both spans use a fixed carrier universe.

* For every admissible finite-length smooth representation \(J\) of \(H\) in this universe, \(J\circ i\) is admissible, the character \(\Theta_J\) of \(J\) belongs to the domain and
  \[
  (L\Theta_J)(f)=\operatorname{tr}\big((J\circ i)(f) J(t)\big).
  \]
  Here \(\Theta_J\) uses \(dh\) and the integrated action on the right uses \(dg\). This formula allows nonsplit extensions.
* Given a `TwistBlocks` decomposition of \(J\circ i\) for the automorphism \(J(t)\), the same image is the sum of the twisted distribution characters on the fixed summands with their diagonal operators. No decomposition is required for the first formula.
