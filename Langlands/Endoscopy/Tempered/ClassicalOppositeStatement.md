# The projected opposite sum in classical matrix coordinates

`Langlands.Endoscopy.Tempered.ClassicalOppositeStatement` gives a criterion
for the orbit identity (‡) of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local Intertwining Relations and Co-tempered A-packets of Classical
Groups*, arXiv:2410.13504v3, Appendix D.5, pp. 190–192. The formulation
with a homomorphism $\pi:M\to G$ allows projection from the simply
connected cover of the derived group.

Fix a rational splitting on $M$ in characteristic zero. There is an
auxiliary rational pinning with raising vectors scaled by the coefficients
of the principal cocharacter, and its lowering vector has a rational
preimage $Y_0$. Write $f=d\pi$ and let $J$ extend rational vectors to a
separable closure $K$. Take negative simple vectors $y_j$ normalized by
$[X_j,y_j]=H_j$. Each case below uses an injective matrix description $A$
of the rational Lie algebra of $G$ and a $K$-linear map $L$ on the
geometric Lie algebra of $M$. The statement specifies how $LJ$ agrees
with $Af$ after extension and how $L$ identifies the individual $y_j$
with the standard negative simple matrices, up to a bijection of indices.

* For split symplectic and odd special orthogonal groups, use the
  `SplitBC` coordinates. The representative $N$ can be given by the sum
  with coefficients `simpleTrace` inverted or by a rational diagonal
  conjugate of the ordinary sum, as in `SplitCoefficientStatement`.
* For even special orthogonal groups, $A N$ is half the rational shift
  `Generic.EvenShift.shift`, as in `Generic.EvenCoefficientStatement`.
  The comparison of $LJ$ with $Af$ uses the change of basis at a square
  root of the discriminant parameter. This includes the nonsplit case.
* In unitary coordinates, $A N$ is `UnitaryRegular.opposite` over a field
  embedded in $K$, as in `Generic.UnitaryCoefficientStatement`. The
  coordinate implication uses only the embedding of fields.

In the first two cases assume the indicated matrix conjugations are
realized on $A$ by rational points of $G$ (the split torus and the even
special orthogonal matrix group respectively). Then $fY_0$ and $N$ are
rationally conjugate. In the unitary case one even has $fY_0=N$. These
conclusions hold for every preimage of the indicated lowering vector.
Construction of the coordinate maps and identification of the supplied
splitting with the classical matrix pinning are separate inputs.
