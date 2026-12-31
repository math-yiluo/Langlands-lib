# Central cocycles and rational characters via tori

`CocenterPairingStatement` asserts that for a connected reductive group with simply connected derived subgroup each dual central cocycle gives a unique character of rational points by simultaneous pullback from a torus. On tori this relation is the given torus correspondence on cocycles. It is preserved by pullback between arbitrary connected reductive groups.

## The relation

Fix a separable closure $K/F$, a group $W$ acting on it over $F$, and a family $P$ satisfying `TransferFactor.Toral.IsTorusCorrespondence` with respect to the specified reciprocity data. The [torus laws](../TransferFactor/ToralRelativeStatements.md) require a proof of `IsTorus` at each group scheme to which they are applied. Write $\pi_1 G$ for the geometric algebraic fundamental group. `CentralPairing.Cochain` uses the model $\operatorname{Hom}(\pi_1 G,\mathbf C^\times)$ of the dual centre and `Cocycle` imposes the crossed homomorphism identity. `restrict` precomposes the values with the induced map on $\pi_1$.

For a torus $T$, `torus` transports the parameter to the cocharacter model using `LocalDuality.torusToFundamental` and evaluates $P$ on the image of rational points in the abelianization of the affine points. `ViaTorus` asks for one morphism $q:G\to T$ and one cocycle $b$ for $T$ such that

$$ a = (\pi_1 q)^* b, \qquad \chi = P_T(b)\circ q(F). $$

This formulation allows any such presentation. The reason for the simply connected hypothesis in the existence and uniqueness clause is that then $G\to G/G_{\rm der}$ induces an isomorphism on $\pi_1$ and every map to a torus factors through that quotient. On a torus the assertion is an equivalence for all cochains, including the cocycle condition on its right side.

This is an algebraic step in constructing the pairing used to define $\omega$. The statement uses abstract groups, a supplied torus correspondence and multiplicative characters, without topology or a continuity assertion. The choice between the classical pairing and its inverse in the two corrected transfer factors is separate.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §2.1 p. 17, the character attached to the central class.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §4.3 p. 11 and §§5.3–5.4 p. 14, the reductive pairing, agreement with the torus pairing and normalization of the two characters. The simultaneous pullback criterion is derived from the torus quotient and functoriality.
