# Character sums over packet occurrences

Work in `Langlands.Endoscopy.ECR` with the parameter conventions of `Split`.
`Spectrum` supplies rational points, membership in the algebraic identity
component, the test-function predicate, irreducible unitary classes and
character evaluation. Interpret tests as $C_c^\infty$ and `theta` as the
distribution character evaluated with the chosen measures. No regularity,
linearity or measure construction is asserted for abstract inputs.

`Test G` is a function on the full group satisfying the predicate.
`ConnectedTest G` uses extension by zero from $G^\circ$, realizing the same
function on the full group for evaluation. For connected groups `connected`
requires every point to belong to the identity component. For $O_{2n}$
use membership in $SO_{2n}$, with component index two. `Kind.index` gives
one for $SO_{2n+1}$, $Sp_{2n}$ and $U_n$. A trivial factor with one
component uses a connected kind.

`Spectrum.Support P s f` imposes the extra restriction only for the full
even orthogonal group. If $s\in A_\psi^+$ then $f$ must vanish outside
$SO_{2n}$. Otherwise $f$ must vanish on $SO_{2n}$. The test uses the
kernel of the whole-block dimension parity on $s$ itself.

For `packet : S.PacketAt P`, the pairing has domain `P.family.Full`.
Writing $q$ for projection to this quotient, `distribution` is

$$D_\psi(s,f)=\frac{1}{[G:G^\circ]}\sum_{j\in\mathrm{Occ}}
  \langle q(s+s_\psi),j\rangle\,\Theta_{\mathrm{label}(j)}(f).$$

The sign uses addition in the occurrence module. Every occurrence contributes,
even when its underlying irreducible class is repeated. `connectedValue`
sets $s=0$ and uses the extended test, retaining the same denominator.
`tensor` multiplies two such extended functions on the product of the
point sets and is zero off the product of the identity components.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§§1.2–1.3 pp. 16–17, §§1.5–1.6 pp. 20–22, especially (ECR1) and (ECR2).
