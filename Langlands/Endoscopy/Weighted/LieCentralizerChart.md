# Character coordinates on the geometric centralizer

Let $E/F$ be Galois and let $K$ be an extension of $E$. Let $T$ be a
commutative group scheme over $F$ split as a torus over $K$. For a based
root datum $D$ with character and cocharacter groups $X,Y$, choose an
identification $e$ of $Y$ with the cocharacters of $T_K$.
`LieTorusTwist.chart` gives an isomorphism
$$T(K) \simeq \operatorname{Hom}(X,K^\times).$$
The action on the right uses the torus action on $X$ restricted along
$\operatorname{Aut}_F(K) \to \operatorname{Gal}(E/F)$.

The construction uses `coefficientPointEquiv` for the actual points of $T$.
After changing the lifted integer scalars to integers, `liePointContraction`
identifies $K^\times \otimes Y$ with the group on the right by perfect
duality and the finite free tensor–Hom isomorphism. `chart_tmul` computes
the image of $e(y)(z)$ at $x$ as $z^{\langle x,y\rangle}$. If $e$
intertwines the contragredient action on $Y$ with cocharacter transport,
`chart_smul` proves equivariance. It suffices to check pure tensors,
where `coefficientEvaluation_galois_tmul` gives the action on both factors
and the root datum pairing moves that action to the character side.

If $T$ already splits over $E$, `extendIdentification` extends the chosen
cocharacter identification over $E$ using the bijective tower extension.
`chart_extend_smul` deduces equivariance from transport over $E$.
`chart_extend_tmul` evaluates a point first formed over $E$ and then
extended to $K$. For $z\in E^\times$ the formula at $x$ is
$$\operatorname{incl}_{E,K}(z)^{\langle x,y\rangle}.$$
Here the tower comparison follows the calculation of `TorusCupDescent`,
identifying the geometric extension in `TorusCocharacterTower` with the
cocharacter extension in `CocharacterFieldTransport`. This supplies the
centralizer coordinates needed for the evaluation in `LieInertiaData`.
