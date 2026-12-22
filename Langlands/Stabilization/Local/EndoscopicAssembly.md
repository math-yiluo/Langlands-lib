# Endoscopic compact theta by simultaneous transfer

The source is Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.3.4–5, pp. 963–965. Use `M.orb.almost.Q` for
$I_{ac}(\tilde M,\omega)$ and use `D` for the compact simultaneous transfer
diagram of I.4.11. Haar coordinates are fixed throughout.

`TransferChart` takes the compact transfer `T` and its image theorem
`Diagram.Image` as inputs. `coord` identifies the compact source of the
orbital chart with the diagram source. In orbital coordinates `matched`
requires the strongly regular matching formulas, with `determines` giving
separation for the stable quotients. `height` identifies the heights of
terms on the support of each matching row. Take `M.A` to contain the
heights on both sides in the common affine coordinates of VIII.3.1.
There is no assumption that every height on one side occurs on the other.
`Level e` and `atLevel e` describe the levels of the auxiliary space and
the subspaces of classes with representatives at those levels. `bound` is
the uniform inverse transfer bound of XI, §6, in the form used on p. 964.
The compact image theorem and this bound are external inputs.

`transfer` takes the simultaneous compact transfer on each height piece.
Use `X` for the compact ambient orbital quotient. For `Φ x y` take the
extended family of stable classes cut at $y$, with entries at elliptic
data given by the first endoscopic maps in VIII.3.1. Its entries at the
other pairs record the relevant constant terms. `Admissible` requires the
three conditions of `Diagram.simultaneous` on each slice, namely fixed
values, agreement of relevant restrictions, and vanishing of auxiliary
nonrelevant restrictions. These are the inputs from VIII.3.2–3. The other
two requirements are support of a slice at its own height and a common
level for all slices of a given class at each elliptic datum.

`AssemblyStatement` gives injectivity of transfer and a unique linear map
$\theta$ into the ordinary almost compact quotient such that

$$
(\theta(x))^{M'}_y=\Phi(x)_y(M')
$$

for every height and elliptic datum. This equality of components is
`Realizes`. It characterizes ${}^c\theta_{\tilde M}^{\tilde G,\mathcal E}$.
`InductionStatement` assumes that each elliptic relevant datum of $R$ occurs
in one for $M$, with a stable constant term `q` commuting with transfer and
satisfying VIII.3.3 (i) on the first family. It gives VIII.3.5 on the
assembled maps. Take `J` to index the Levis containing $\tilde R$ as in
VIII.3.3 (i) and `c L` their ordinary constant terms. The displayed sum in
VIII.3.5 on p. 964 prints $\mathcal L(\tilde M)$. The proof on p. 965
invokes VIII.3.3 (i), which sums over $\mathcal L(\tilde R)$. The statement
allows this latter indexing with the coefficient
$d_{\tilde R}^{\tilde G}(\tilde M,\tilde L)$.
