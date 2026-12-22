# Recognizing the local pieces in the adelic product

The source is Langlands and Shelstad, *On the definition of transfer factors*,
`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`,
§§3.4, 3.7 and the decomposition preceding Theorem 6.4.A.

`Langlands.Endoscopy.TransferFactor.Global.HasLocalPieces` uses the
simultaneous choices of `IsInnerFormChoice` from `TransferFactor.InnerForm`.
Write $A$ for `deltaQuasiSplitPart` on the given pair and $B$ for its
value on the rational reference pair, each in the order
$\Delta_I\Delta_{II}\Delta_{III_2}\Delta_{IV}$. The remaining piece $z$
is `deltaIIIOneRel` for these choices, including the common cover and
the quotient torus $U$. The lemma `relative_of_pieces` exhibits these
same witnesses for `IsInnerFormRelativeFactorValue` at
$$\frac{A}{B}z.$$

`IsFiniteComparison` specializes this condition to a finite place $v$.
`atGroup` extends scalars to $F_v$ and `atPoint` evaluates an adelic
point there using the base change equivalence. Rational points first
enter the adeles by the diagonal map. The endoscopic datum is the
localization `GlobalStandardEndoscopicDatum.localizeStandard` from
`Endoscopy.Data.Localization`. The local Weil map must commute with
the global one under the chosen decomposition homomorphism.
The absolute value is the completion norm. The condition asks for local
choices producing the specified three values at this pair of pairs.
It makes no assertion about existence of such choices or the product
over places.
