# The quotient formula for the global pairing

`Langlands.Endoscopy.TransferFactor.Global.AdelicPairingStatement` states
Langlands and Shelstad, *On the definition of transfer factors*, §6.3, (6.3.2),
`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`.
The reference pair comes second.

For the two preimage tori and the maps $l,r$ to their quotient $U$ of §3.4,
take a fixed point $\kappa$ of the dual of $U$ restricting to $\kappa_a$
and $\kappa_b$ respectively. Let the single-torus classes $y,y'$ have values
$d,d'$ at those restrictions. The statement asserts
$$\langle l_*(y^{-1})r_*(y'),\kappa\rangle=v
\quad\Longleftrightarrow\quad v=d'/d.$$
It also gives `RelativeTorus.HasValue` at $d'/d$ for pairs whose single-torus
invariants are $y,y'$. This formulation applies to all such fixed points and
classes. In LS the point is $s_U$ and the classes are $\mu_T,\mu_{\bar T}$.

The two explicit inputs are the normalized global Tate–Nakayama isomorphism
`Langlands.Stabilization.Elliptic.GlobalTorusTateNakayamaStatement` from
`Langlands.Stabilization.Elliptic.AdelicTorusDuality` and its functoriality
`AdelicTorusNaturalityStatement` in the present module. The latter says for any
homomorphism $f:T\to U$ of number field tori that a value at $f^*\kappa$
is also the value of the pushed-forward class at $\kappa$. Both inputs use
`HasAdelicTorusValue` with arithmetic fundamental classes. The reference is
Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §2,
(2.1.1) and Theorem 2.2, pp. 373–374, `kottwitz-1986-elliptic-singular-terms`,
SHA-256 `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`.
In the theorem on normal homomorphisms, every homomorphism of tori is allowed.
The result here requires only the torus case.
