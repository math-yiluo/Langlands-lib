# The matrix L-group of a based datum with a finite outer action

Let $\rho$ = `rep D φ` and $S$ = `blockShift D` be as in `Induced`, for a finite group $Q$
acting on `D`, and let $s:W\to Q$ be a homomorphism from a group $W$.

`lgroupCarrier D φ s` is the set of pairs $(g,w)\in\mathrm{GL}_N(\mathbb C)\times W$ with
$g\,S(s(w))^{-1}\in\rho(\widehat G)$. It is a subgroup because conjugation by $S(p)$
preserves $\rho(\widehat G)$ (`blockShift_conj`). Thus it is the matrix form of the
semidirect product $\rho(\widehat G)\rtimes W$ with $W$ acting through $Q$.

`lgroup D φ s` is the resulting `Endoscopy.Generic.MatrixLGroup W`. Its fibre over $1$ is
$\rho(\widehat G)$ (`lgroup_dual`), which is connected by `isConnected_rep_range`.

- `lgroup_reductive`: a normal subgroup of the fibre over $1$ consisting of unipotent
  matrices is trivial (`rep_range_unipotent_normal`).
- `lgroup_algebraic`: the fibre over $1$ is Zariski closed in the entries
  (`rep_range_algebraic`).
- `continuous_of_le_ker`: a homomorphism of topological groups which is trivial on an open
  subgroup is continuous.
- `lgroup_section`: if $\ker s$ contains an open subgroup of $W$, then $w\mapsto S(s(w))$ is a
  continuous homomorphic section of the L-group over $W$.
- `lgroup_closed`: under the same hypothesis the L-group is closed in
  $\mathrm{GL}_N(\mathbb C)\times W$. It is the preimage of the closed set $\rho(\widehat G)$
  (closed by `StandardOutKernel.isClosed_dual`) under the continuous map
  $(g,w)\mapsto g\,S(s(w))^{-1}$.
