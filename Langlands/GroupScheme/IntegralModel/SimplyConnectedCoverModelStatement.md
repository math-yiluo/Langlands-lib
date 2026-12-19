# The reductive model of the simply connected derived cover

Sources:

- B. Conrad, *Reductive group schemes*, in *Autour des schémas en groupes*
  I, Panoramas et Synthèses 42–43 (2014):
  - Theorem 5.3.1, p. 160: a reductive group scheme \(\mathcal G\to S\) has a unique
    semisimple closed normal \(S\)-subgroup \(\mathcal D(\mathcal G)\) with
    \(\mathcal G/\mathcal D(\mathcal G)\) a torus, and the formation of
    \(\mathcal D(\mathcal G)\) commutes with every base change on \(S\);
  - Exercise 6.5.2(i), p. 235: every semisimple \(S\)-group has a simply
    connected central cover, a central isogeny from a simply connected
    semisimple \(S\)-group, unique up to unique isomorphism over it.

## Statement

`Langlands.GroupScheme.ReductiveModelSimplyConnectedCoverStatement.{u}` is a
`Prop`-valued definition. It says: for every nonarchimedean local field `F`
with valuation ring \(\mathcal O_F\) = `𝒪[F]`, all group schemes `G`, `D`,
`C` over `Spec F`, every integral model `M : LocalFieldIntegralModel F G`
whose group `M.group` over \(\mathcal O_F\) is reductive (`IsReductive`), and
all homomorphisms `d : D ⟶ G`, `π : C ⟶ D` with
`IsSimplyConnectedDerivedCover d π` (so `d` is the derived subgroup of the
connected reductive group `G` and `π` a simply connected central cover of
it), there is an integral model `N : LocalFieldIntegralModel F C` with
`N.group` reductive and

`M.integralPoints.comap (rationalPoints.map (π ≫ d)) = N.integralPoints`,

that is, the integral points of `N` in \(C(F)\) are exactly the points whose
image in \(G(F)\) is an integral point of `M`.

An integral model in the Library (`IntegralModel`) is an affine, flat,
locally finite type group scheme over the ring of integers together with a
chosen isomorphism `genericIso` of its generic fibre with the given group;
`integralPoints` is the image of the \(\mathcal O_F\)-points in the rational
points through that isomorphism.

This file states the result as a definition and does not prove it.

## Mathematical content

Write \(\mathcal G\) for `M.group`. By Conrad's Theorem 5.3.1 the derived
group \(\mathcal D(\mathcal G)\) is a semisimple closed normal subgroup of
\(\mathcal G\), and since its formation commutes with base change its
generic fibre is the derived group of \(G\), that is \(D\). By Exercise
6.5.2(i) it has a simply connected central cover
\(\widetilde{\mathcal G}\to\mathcal D(\mathcal G)\) over \(\mathcal O_F\).
Its generic fibre is a simply connected central cover of \(D\), so by the
uniqueness of such covers over a field it is identified with
\(\pi : C\to D\) by an isomorphism over \(D\); this gives the model `N` with
\(\widetilde{\mathcal G}\) semisimple, hence reductive.

The composite \(\widetilde{\mathcal G}\to\mathcal D(\mathcal G)\to\mathcal G\)
is finite (a central isogeny followed by a closed immersion), hence proper.
Its \(\mathcal O_F\)-points map into the \(\mathcal O_F\)-points of
\(\mathcal G\). Conversely, if \(x\in C(F)\) maps to a point of
\(\mathcal G(\mathcal O_F)\), then \(x\) is an \(F\)-point of the base change
of \(\widetilde{\mathcal G}\to\mathcal G\) along that
\(\mathcal O_F\)-point, a proper scheme over \(\mathcal O_F\), and the
valuative criterion of properness extends it to an \(\mathcal O_F\)-point of
\(\widetilde{\mathcal G}\). Hence the integral points of `N` are the full
preimage of those of `M`.

## Use

The module `Langlands.Endoscopy.Weighted.CentralizerCoverReduction` proves
`Langlands.Endoscopy.Weighted.CentralizerCoverStatement` from this statement:
there the model `N` is the hyperspecial model of the simply connected cover
\(D_{SC}\) of the derived group of the connected centralizer \(D\), whose
integral points are the preimage of \(K_\eta\) (Waldspurger, *À propos du
lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §1.3 and §4.4).
