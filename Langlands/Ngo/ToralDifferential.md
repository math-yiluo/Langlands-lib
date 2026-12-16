# Polynomial one-forms and the differential

Let $X$ be the full character lattice, $V=k\otimes_{\mathbb Z}X$,
$S=\operatorname{Sym}_k(V)$ and $C=S^W$. In the notation of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), §1.1, pp. 8–9, $S$ is the ring of polynomial functions on the
split toral Lie algebra. The direction space for the one-forms here is its
dual $V$. Passing to the Lie algebra itself requires a duality comparison.

`toralForms k X A` places coefficients first, giving $A\otimes_k V$.
`toralFormsComm` is the tensor commutor to $V\otimes_k A$.
`toralFormsComm_map` interchanges the two actions by induction on tensors,
and `toralFormsComm_smul` sends $r(c\otimes v)$ to $v\otimes rc$.
For $A=S$, `toralCoefficientAction` is `toralAction` viewed as $C$-linear
because every $c\in C$ is fixed. `toralWeightAction` extends the lattice
action to $V$. The two representation laws give those of `toralFormAction`
by functoriality of tensor products. Its formula on pure tensors is
$g(f\otimes v)=g(f)\otimes g(v)$. This implements the direct action on
functions and characters, corresponding to inverse precomposition on points.
Tensor induction gives `toralFormAction_smul`, the semilinearity identity
$g(f\omega)=g(f)g(\omega)$ for every $f\in S$.
`toralInvariantForms k P` is its fixed submodule over $C$.

By the universal property of the symmetric algebra `toralFirstOrder`
sends a linear function $v$ to $(v,1\otimes v)$ in the trivial square-zero
extension $S\oplus(S\otimes_k V)$. `toralDifferential` extracts the second
component. This construction encodes the ordinary polynomial differential,
since the first component is the identity and multiplication in the extension
gives the Leibniz rule. `F.differential i` applies it to $F_i=F(T_i)$.

`ToralDifferentialStatement` states that every $dF_i$ is fixed, and for any
lattice basis $L$ the coefficient of $1\otimes (1\otimes L_j)$, expressed
via `toralCoordinates k L`, is `MvPolynomial.pderiv j (F.polynomial L i)`.
These are polynomial identities over any field, including finite fields.
This is a derived comparison. Equivariance can be checked on linear functions,
and taking the $j$-th component gives the derivation specified by the values
$\delta_{j\ell}$ on the variables $X_\ell$.
