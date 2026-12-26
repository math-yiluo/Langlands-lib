# Ellipticity and the endoscopic map of stable parameters

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.1.1, pp. 749–751, describe the connected fixed centre of the
group attached to a pair $(\mu,\omega)$ by restricted roots and the
Galois action $\omega(\sigma)\sigma$. Ellipticity means that this centre
is the connected fixed centre of the ambient group.

`Cocharacters` supplies rational cocharacter coordinates on the connected
fixed torus. A reflection fixes exactly the kernel of its restricted root,
and the reflections generate the ambient Weyl group. In these coordinates
`ambient` imposes invariance under the Weyl group and Galois group.
`fixedCentre` uses the smaller Weyl group at $\mu$ and the twisted Galois
action. `Elliptic` tests equality of the two sets on all representatives of
the class.

`ParameterEllipticityStatement` gives the root descriptions of both sets.
For $\mu$ presented by $(t,e)$ the roots in the second test have norm
$1$ on $t$ outside type 3 and $-1$ in type 3. The statement also says
that one representative suffices for testing ellipticity.

The final implication is the rational cocharacter version of VII.1.7 (2),
pp. 764–765. Here $C$ describes the endoscopic group and $B$ the original
group. The map of pairs goes from $C$ to $B$. In the other direction
`Comparison.project` models the isogeny from the connected fixed torus
to the quotient by $(1-\theta)T$ after passing to rational cocharacters.
The Weyl and twisted Galois compatibilities and equality of the projected
ambient fixed spaces are hypotheses. The last of these expresses ellipticity
of the datum. Under these hypotheses the image of every elliptic class
is elliptic. Construction of the torus isogeny from a group and datum is
outside this statement.
