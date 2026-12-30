# Rank-one globalization over the CM extension

Let $E/K$ be a totally complex quadratic extension of a totally real number
field, with compact additive adelic quotient for $E$. Write $c$ for the
conjugation over $K$. `LateCMLinesStatement` assigns a class in
`GlobalPacket.FixedClass c 1` to every Hecke character $\chi$ of $E$ satisfying
$\chi\circ c=\chi^{-1}$. The assignment is injective and has no finite-order
hypothesis.

`Late.CMLine` specifies the realization. The character is unitary. Each complex
place has character data in the selected completion coordinate, and any such
datum $d$ gives the singleton parameter $[d]$ of the cuspidal class. An actual
representative has central character $\chi$ and a single spectral presentation
whose exceptional set is exactly the set of ramified finite places of $\chi$.
The factor at every finite place, including the exceptional ones, acts on a
complex line by $\chi_v\circ\det$.

This is a derived degree-one ingredient for Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, Proposition 8.3.1(ii)(a)–(b),
pp. 237–238. Allowing characters of infinite order permits nontrivial complex
infinitesimal characters. The realization comes from twisting the constant
cusp line. The conjugate-inverse relation gives unitarity and the required
contragredience, and twisting also identifies the local parameters. The theorem
starts with the global characters. It does not construct them in general
position, prescribe their ramification or determine the embedding signs.
