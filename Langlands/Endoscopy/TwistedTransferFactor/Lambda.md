# The auxiliary character of a z-pair

`LambdaStatement` identifies the auxiliary character on the central kernel of a z-extension with the normalized character of its projected parameter. The renormalized character is the inverse of the classical character. Changing the embedding multiplies the auxiliary character by the restriction of the character attached to the unique central twist. A coboundary or a twist pulled back from the quotient leaves the character unchanged.

## Normalization

Fix a matrix endoscopic datum, a z-extension $Z_1\xrightarrow{i}H_1\xrightarrow{p}H$ and a [compatible dual realization](ZPairMatrix.md) with closed upstairs dual group. The splitting must act on the upstairs dual centre through the specified Galois action. For an embedding $f$ of the endoscopic extension the [parameter](ZParameter.md) $b_f$ is the projection to $\widehat Z_1$ after removing the Weil component. The formula `ZPair.Hom.lambdaH` uses the given torus correspondence interpreted classically and the same [normalization](Omega.md) as the twisting character. Thus

$$ \lambda_{f,\Delta'}(z)=\langle z,b_f\rangle,\qquad
   \lambda_{f,\Delta_D}(z)=\langle z,b_f\rangle^{-1}. $$

The identification is an equivalence with `CentralPairing.Corresponds` for $Z_1$. As in the reductive pairing, the character is a group homomorphism on rational points.

## Change of embedding

If $g$ is a second embedding for the same realization, write $g(x)=\nu(w)f(x)$ in the coordinates of the new centre, with $x$ over $w$. For each convention $n$ the unique corresponding character $\varphi_n$ on $H_1(F)$ satisfies

$$ \lambda_{g,n}=(\varphi_n\circ i(F))\,\lambda_{f,n}. $$

A coboundary has trivial character. If $\nu$ is pulled back along $p$ from a cochain for $H$, its restriction along $i$ is the identity by exactness on fundamental groups. In this second case the assertion does not require a cocycle condition on that downstairs cochain.

The correspondence hypothesis is [the torus version](../TransferFactor/ToralRelativeStatements.md), which requires `IsTorus` for each group scheme in the pairing, naturality and orbit laws.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §2.2 p. 23, parameter of the auxiliary character after Lemma 2.2.A.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§5.3–5.4 p. 14, character of the projected parameter with the renormalized and classical pairings. The variation formula follows from the change of parameter and naturality of the pairing.
