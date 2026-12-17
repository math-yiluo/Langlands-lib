# The finite singleton step

`Langlands.Endoscopy.Generic.SingletonStatement` is a conditional form of
the singleton argument in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix
D.1, Corollary D.1.3, p. 180. It isolates the use of ECR1 and regular terms
from both the induction and the construction of the packets.

## Data

* The connected packet `Q` has one occurrence. Its pairing surjects onto
  the characters of its additive component group. This uses the surjective
  part of the finite-place parametrization. Mere injectivity in the setup
  of Conjecture D.1.1 would not imply that its sole character is trivial.
* On a locally compact Hausdorff totally disconnected group $H$, each
  occurrence has an admissible irreducible representation. The ordinary
  character $T_i$ is the trace distribution with the specified Haar measure.
  A subgroup $U$ and character $\chi$ represent the chosen Whittaker datum.
* The other group is $\mathrm{GL}_{n+1}(E)$ over a finite extension $E$ of
  $\mathbb Q_p$ with its canonical local field structure. The smooth
  representation $\rho$ is admissible, irreducible and analytically
  tempered. The pinned inverse transpose is composed with an involutive
  field automorphism $\sigma$ over a field $F$. The nontrivial unitary
  additive character of $E$ is $\sigma$-invariant. `W` is an involutive
  intertwiner for this twist. The distribution $D$ uses its operator in
  the twisted trace and the specified Haar measure on the Borel space.
  `UnitWhittakerAction` means that the indicated space contains a nonzero
  functional and the operator acts by a common scalar of absolute value
  one on the functionals by precomposition.

## Analytic inputs and conclusion

Assume ECR1 for the principal transfer, with extended character realized
by $D$ and the connected value realized by $\sum_i T_i$ on matching
tests. In particular this last requirement includes any comparison from a
full orthogonal packet to connected tests. Assume the normalized limits for
$D$ and each $T_i$, independence, adjoint test differences and transfer
conditions of `PrincipalRegular` with measure factor $d$. Two further
hypotheses specify what is needed at the selected regular indices.

1. If the operator has `UnitWhittakerAction` for the standard GL character,
   the selected twisted coefficient has norm $d$. This is the input from
   Varma, *On descent and the generic packet conjecture*, Corollary 5.32
   and Remark 5.33 (p. 144), with the same normalization as equation (6.1).
2. Each selected ordinary coefficient is the indicator of nontriviality of
   the space of $(U,\chi)$-functionals. This is the regular case of the
   Mœglin–Waldspurger formula with Whittaker multiplicity one, including
   the dyadic extension, as used in Varma, Theorem 5.10 (p. 137) and
   proof of Theorem 6.15 (p. 149).

The conclusion `PacketStrong Q U χ π` gives existence and uniqueness among
all generic occurrences, together with triviality of the character of this
occurrence. The statement requires neither ECR2 nor a local intertwining
relation. To apply it to a parameter one must supply its actual standard
GL lift of positive rank, the packet and test realizations, and the analytic
inputs with the indicated choices of regular orbits, measures and Whittaker
data. The definition does not construct these objects or prove those inputs.
