# Finite products of common regular paths

`KOrbitalProductStatement` concerns a finite set \(V\) of real places.
At each place take an induced real Levi space \(R_v\) and orbital data
\(C_v\). Assume finite geometric outer order on the supported ambient
components and `kEquiCharts` at each place. The latter supplies, at
each rational equisingular class, a chamber presentation of the local
orbital quotient and a nonempty open patch in each chamber approaching
the fibre through common regular indices as in `KOrbitalChambers`.

Write \(E_v\) for `kEquiGeom` tensored with the dual measure line. It
allows sums over rational equisingular classes as well as geometric
distributions on individual fibres. Fix any tuple \(x\in\prod_v E_v\).
There are finite sets \(P_v\) of paths \(\mathbb R\to E_v\) satisfying
the following assertions.

1. Each path on a right germ has the form
   \(\delta_{q(t)}\otimes\mathrm{coord}(C_v)\), where \(q\) approaches a
   rational equisingular fibre through common regular points and
   \(\delta_{q(t)}\) evaluates the orbital quotient at that point.
   For any two `kEquiLocal` functionals on \(E_v\), agreement on a
   right germ along every path in \(P_v\) implies agreement at \(x_v\).
2. Let \(F,G\) be complex multilinear forms on the \(E_v\). Assume
   that fixing all arguments but one always gives `kEquiLocal`
   functionals in the remaining argument. Suppose that for each choice
   \(p_v\in P_v\) one has
   \[
     F((p_v(t_v))_v)=G((p_v(t_v))_v)
   \]
   on a product of right neighborhoods of zero. The parameters \(t_v\)
   vary independently, and the neighborhoods may depend on the choice
   of paths. Then \(F(x)=G(x)\).

The path sets are chosen before the forms. The local hypothesis uses
one measured test at a time for both the singular pairing and the
nearby common regular evaluations, following Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016),
V.1.11, pp. 489–490, (1)–(4). The product criterion is a derived
step toward the passage to compound forms in Arthur, *A stable trace
formula I. General expansions*, §6, pp. 86–87, Propositions 6.1–6.2.
It leaves the identification of the forms, the splitting formulas,
local representability and the regular comparison as separate issues.
It uses no global induction or stabilization theorem.
