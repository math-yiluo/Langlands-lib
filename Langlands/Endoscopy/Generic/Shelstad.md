# Changing the basepoint of a real tempered packet

`Langlands.Endoscopy.Generic.ShelstadStatement` isolates the normalization
argument behind the archimedean case cited in Atobe–Gan–Ichino–Kaletha–
Mínguez–Shin, Appendix D.1, p. 180. Its inputs are stated separately from
the desired uniqueness and trace assertions.

## Labels and transfer factors

Let $I$ index the packet on the given group and $S$ be its finite component
group. The initial labels $\eta_a:S\to\mathbb C^\times$ are distinct
one-dimensional characters. They may use any common basepoint. The map
$q:X\to S$ is a surjection. In the real application, $X$ supplies
semisimple representatives upstairs, with the projection to the component
group used for the pairing. Write $\Delta(t,a)$ for the Whittaker-normalized
spectral factor at the corresponding endoscopic parameter and member $a$.
The transfer hypothesis is the relative identity
$$\frac{\eta_a(qt)}{\eta_b(qt)}=\frac{\Delta(t,a)}{\Delta(t,b)}.$$
This is the ratio law of D. Shelstad, *Tempered endoscopy for real groups
III*, Corollary 11.1, pp. 38–39, in the quasi-split setting of pp. 41–42.
The statement requires this law only for the packet under consideration.
In particular it does not assert a bijection between the packet on one
real form and all characters.

A representative of the Whittaker datum supplies a subgroup $U$ and a
character $\chi$. The actions $\pi_a$ are on topologized spaces intended
as smooth globalizations. Genericity means the existence of a nonzero
continuous $(U,\chi)$-functional. Assume that $\Delta(t,a)=1$ for every
such member and every $t$, the normalization of Shelstad, Theorem 11.5,
p. 42. Supply a generic index $i_0$. This uses only the existence part
of the Kostant and Vogan results recalled on that page.

## Output

`rebaseLine η i₀ a` acts on $\mathbb C$ by the ratio $\eta_a/\eta_{i_0}$.
Changing the basepoint corresponds to choosing the trivial extension
character for the quasi-split normalization of the pairing. The statement
identifies the resulting traces on $q(t)$ with the absolute spectral
factors, as in Shelstad, Corollary 11.6. It asserts `ContinuousStrong` for
these lines and for any family of finite-dimensional representations of $S$
equivalent to them member by member. Thus genericity determines a unique
member and its rebased trace is identically one.

This is a conditional reduction. The finite labels, representatives,
factors, relative identity, normalization and generic basepoint must all
be supplied for the actual packet with the specified datum. No tempered
classification or construction of spectral factors is included. Application
to a complex group viewed by restriction of scalars as a real group also
requires identifying the packet, Whittaker data and component group in
these conventions. The statement is not a comparison of those conventions.
