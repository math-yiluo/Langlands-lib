# Separation by cocharacters and comparison on the Levi

The theorem `pinnedHeredity` proves `PinnedHeredityStatement`. It first
separates a simple relative root \(a\) from any distinct indivisible
positive relative root \(b\). Take a cocharacter \(\delta\) standard for
\(\{a\}\), which `standardCocharacter` supplies. It pairs positively with \(b\), since
otherwise \(b\) would be a nonnegative integral multiple of \(a\),
contrary to positivity, distinctness and indivisibility. The cocharacter
\[
 \tau=\langle b,\delta\rangle\nu-\langle b,\nu\rangle\delta
\]
annihilates \(b\) and pairs positively with \(a\).

The dynamic centralizer of \(\tau\) contains the \(b\)-root group, so
conjugation by \(\tau(2)\) fixes each point of that group. It scales
\(c_a\) by a strictly positive power of \(2\), different from one in
characteristic zero. Thus \(c_a\) vanishes there. Since simple roots are
indivisible, the coordinate sum on a simple root group equals its own
coordinate. Surjectivity and nontriviality of \(\psi\) now give
nondegeneracy. Local constancy of the complex additive character and
continuity of the sum give openness of the kernel.

For \(b\) annihilated by \(\zeta\), conjugation by \(w^{-1}\) sends its
root group into the group for \(w^{-1}b\). Consider a simple \(a\) with
\(wa\ne b\). If \(a\) belongs to the associated Levi, alignment makes
\(wa\) simple. Apply the separation above to \(wa,b\) and transport the
cocharacter back by \(w^{-1}\). If \(a\) lies outside that Levi,
\(-w^{-1}\zeta\) already separates \(a\) from \(w^{-1}b\). In both cases
the transported \(a\)-coordinate vanishes. For simple \(b\) there is one
remaining coordinate, and `Compatible` identifies its value. For
nonsimple \(b\) both sums vanish.

The root test in `standardHeredity` therefore identifies the transported
character on \(U\cap M\) with the literal restriction. Substitute this
equality in the conclusion about `InducedWhittaker.Cells`.
