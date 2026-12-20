# The quadratic character on fixed units

The restriction on a character at a symmetric root uses the quadratic
character attached to the root field over the field of the unordered
pair of opposite roots. See Kottwitz–Shelstad, *On splitting invariants
and sign conventions in endoscopic transfer*, §3.4, p. 7, and the root
factors in Mœglin–Waldspurger I.2.2, pp. 32–33.

For a finite extension $L/F$ with a nonidentity involution $\sigma$ over
$F$, put $E=L^{\{1,\sigma\}}$. The map `toFixed` sends a fixed unit of
$L$ to the same element considered as a unit of $E$. The fixed field
degree formula gives $[L:E]=2$, and the automorphism count shows the
extension is Galois. Enumerating its two automorphisms gives

$$\operatorname{toFixed}(x\sigma(x))=N_{L/E}(x).$$

Assume $F$ is a characteristic zero nonarchimedean local field and $L$
carries the spectral norm over $F$. In `exists_normCharacter` we pull
back `LocalClassField.normResidueSign` along `toFixed` and embed the
integer units in the complex units. The formula and injectivity of
`toFixed` identify the kernel exactly with the image of `relativeNorm`.
The sign character is continuous because it is trivial on the open
subgroup of squares of $E^\times$. For continuity of the pullback,
the spectral tower identity makes the inclusion of $E$ into $L$ an
isometry, and the topology of the units is induced by the field.
