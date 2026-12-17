# Descent in a classical endoscopic split

`Langlands.Endoscopy.Generic.SplitDescentStatement` gives a measure for
induction on the two **individual** factors of the split in AGIKMS §1.6.
It uses `ECR.Parameter` and `ECR.Parameter.Split`. The standard degree is
`C.dimension P.blocks`, including all repetitions and the two halves outside
the good part. Its identification with the degree of the given classical
group belongs to the interpretation of the catalog. `TwistDimensions` asks
that twisting by a conjugate-self-dual character preserve each whole block
dimension and the dimension of its Arthur factor. In the parameter model
this comes from tensoring with a line trivial on the Arthur group.

Take a representative $s$ in the occurrence module whose image in
$A_\psi/(A^0_\psi+\langle z_\psi\rangle)$ is nonzero. This criterion
also applies to a nonidentity connected even orthogonal component by the
inclusion of the determinant kernel (`Packet.evenComparison`). In that
case one uses a representative in $A^+_\psi$. No passage to a disconnected
packet is needed for the degree calculation.

The two twisted degrees sum to the original degree and each is strictly
smaller. Indeed, both the zero vector and the all-ones vector map to zero,
so at least one occurrence is sent to each side. Every block has positive
dimension. The non-good part stays entirely on the positive side. Under
`TemperedBlocks` the last $\mathrm{SL}_2$ acts trivially in every block,
the two factors also satisfy this condition and all three elements used for
the Arthur shift in the character sums are zero. The file states this
result for supplied splits. Existence of admissible splits, their packet
identities and the comparison with actual parameters are separate inputs.

## Why use degree here?

The assertion about **packet cardinality** in the proof on p. 181 does
not extend to all repeated blocks in the conventions of §§1.5–1.6.
For example, over a nonarchimedean field of characteristic zero, let
$R=S_2\oplus S_4\oplus S_6$ on the Deligne $\mathrm{SL}_2$, with trivial
Weil action. Here $S_d=\operatorname{Sym}^{d-1}\mathbf C^2$. These three
inequivalent irreducibles are symplectic. The determinant pairing on
$\mathbf C^2$ induces a nondegenerate pairing on its symmetric powers
by symmetrizing the tensor product pairing, alternating in odd degree.
In the monomial basis it pairs complementary exponents with nonzero
coefficients. Thus $\phi=R\oplus R$ is a tempered parameter for split
$\mathrm{SO}_{25}$, with trivial Arthur factor.

Act by $-1$ on one copy of each summand and $+1$ on the other. The split
has two copies of $\mathrm{SO}_{13}$, parameter $R$ on each, and both
twisting characters trivial. Collapsing equal occurrences in §1.5 gives
three binary coordinates. For $\phi$, the image of $z_\phi$ is zero and
that of $s$ is $(1,1,1)$, so this is a nonidentity component and the
group has order eight. For $R$, the image of $z_R$ is $(1,1,1)$, giving
order four. Under the nonarchimedean tempered bijection of Arthur,
Theorem 1.5.1(b), the endoscopic product packet therefore has $4\cdot4=16$
members and the original packet has eight. This example is a calculation
in the source conventions, outside the Lean statement. The bijection is
used only to interpret the example. The degree inequalities $12<24$ on
both sides are independent of that classification result.

## Sources

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
  and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
  `agikms-2410-13504-v3-pdf`, SHA-256
  `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
  §1.1 p. 16, §§1.5–1.6 pp. 19–22 (the two special linear factors,
  components, splitting and twists), proof of Corollary D.1.3 pp. 180–181.
* Arthur, *The Endoscopic Classification of Representations. Orthogonal
  and Symplectic Groups*, `arthur-2013-endoscopic-classification`, SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`,
  Theorem 1.5.1(b), printed p. 42 (PDF p. 58).
