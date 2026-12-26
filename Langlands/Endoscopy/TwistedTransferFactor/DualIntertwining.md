# The endoscopic extension acting on the twisted coordinate

`DualIntertwiningStatement` gives the conjugation formula of Kottwitz–Shelstad (4.2.1) for an element of the endoscopic extension with a specified torus factor and twist-fixed factor. In dual torus coordinates the central multiplier is trivial on the coroot lattice. On twist-fixed elements of that lattice, the conjugated coordinate has the same evaluation as the original one.

## Conventions

Write $j$ for the dual source torus embedding of the chart, $g$ for its aligning conjugator and $\tau$ for the matrix realizing the twist. The aligned endoscopic element is $j(s)\tau$. For $x$ in the endoscopic extension, put $u=g x_1 g^{-1}$ and suppose $u=j(v)b$ with $b\tau=\tau b$. Write $c$ for the torus coordinate of the central cocycle $a'(x_2)$ in the defining relation of the datum. The formula is

$$u j(s)u^{-1}=j\left(s\frac{v\circ\theta_*}{v}\,c^{-1}\right).$$

The inverse on $c$ comes from moving the cocycle in the relation $j(s)\tau u=j(c)u j(s)\tau$ to the other side. Here $\theta_*$ acts on the source cocharacters by the pinned chart automorphism. The first assertion of the statement gives existence and uniqueness of the torus coordinate trivial on the coroot lattice for every central element.

## Origin and scope

The matrix relation follows from the endoscopic intertwining law and the compatible twist on the dual chart. The coroot calculation uses the pinned root homomorphisms of the dual splitting. This isolates the calculation in the proof of Lemma 4.2.A. Realizing Galois elements by normalizer elements admitting the displayed decomposition requires additional geometry.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §2.1 (2.1.4a) and §4.2 pp. 32–33, Lemma 4.2.A and formula (4.2.1).
