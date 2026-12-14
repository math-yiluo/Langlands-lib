# A perfect pairing compatible with bidual evaluation

Assume primitive affine point reconstruction over an algebraically closed perfect field of characteristic $p$. Let $P$ denote the projection to the stable image of Verschiebung on each finite module. For the series pairing $E_T$ and its transpose $Q_T$, set
$$H_T(y,x)=E_T(y-Py,x)+Q_T(Py,x).$$
The resulting `coherentPairing` is a natural linear equivalence to the dual with values in eventually zero field covectors. It satisfies both operator adjunctions and
$$H_{T^D}(z,y)=H_T(y,b_Tz),$$
where $b_T$ is induced by evaluation into the Cartier bidual.

The operators and pullback commute with the projection, so the two summands inherit the operator laws and naturality. The kernel is stable under Verschiebung. Applying a high enough iterate to a kernel element lands in the stable image, where injectivity of $Q_T$ forces the iterate to vanish. Thus the original element lies in Verschiebung torsion, and injectivity of $E_T$ kills it. Composing with the inverse of $E_T$ gives an injective endomorphism of an Artinian module, proving surjectivity.

The series pairing vanishes on two projected inputs. Indeed one can lift the first through as many iterations of Verschiebung as are needed for Frobenius to kill the second. The operator adjunction then gives zero. On two torsion inputs, `seriesPairing_bidual` gives symmetry. Expanding these identities by bilinearity and using the two transposition formulas for $Q$ gives the displayed bidual identity on arbitrary inputs. This construction uses no division by two.
