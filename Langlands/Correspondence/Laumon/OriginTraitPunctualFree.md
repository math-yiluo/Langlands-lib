# The generic restriction unit on the origin trait

Let \(K\) be a bounded constructible complex on the affine line over a finite
field \(k\), with perverse Weil realization and \(\ell\)-adic coefficients for
\(\ell\ne\operatorname{char} k\). Write \(t\colon T_0\to\mathbb A^1_k\) for the
arithmetic henselian trait at zero and \(j\colon\eta_0\to T_0\) for its generic
point. `OriginTraitGenericUnitMonicity` states that the unit
\[
 t^*\mathcal H^{-1}K\longrightarrow j_*j^*t^*\mathcal H^{-1}K
\]
is a monomorphism in the category of pro-étale modules over the condensed
coefficient ring.

`mono_originTraitGenericUnit` first applies `WeilSheaf.mono_unit_app` to the
inclusion \(\mathbb G_m\hookrightarrow\mathbb A^1_k\). The lower perversity
condition rules out nonzero punctual subobjects of the degree \(-1\)
cohomology sheaf of the Weil realization. Forgetting the Weil structure and
applying the adic-to-condensed equivalence gives an injection into a direct
image on the geometric fibre. The cohomology comparison for Weil realization
identifies its domain with the geometric pullback of \(\mathcal H^{-1}K\).

The geometric projection has faithful pullback. Its adjunction unit is
therefore monic, and its pushforward preserves monomorphisms. Composing that
unit with the pushforward of the geometric injection embeds
\(\mathcal H^{-1}K\) into a direct image from \(\mathbb G_m\), by functoriality
of pushforward around the geometric square. The open restriction unit is
monic because the injection factors through it. Weakly étale base change
identifies the pullback of this unit to \(T_0\), up to the canonical
comparison isomorphisms, with the unit for \(j\).

The proposition is a consequence of the punctual-subobject condition in the
curve perverse heart. It supplies the generic restriction injection used in
the specialization argument of Laumon (1987), §2.2.1, including the proof of
Lemme (2.2.1.1), printed p. 155.
