# Separated approximants at the original outside level

For a Hecke stage $X$, symmetries $σ$, a finite set $S$ of finite places and finite local tests $v_p$, `finiteWeight` is the function

$$z(x)=\prod_{p\in S} v_p(x_p)\,\mathbf 1_{\{x_p\in K_p\text{ for all }p\notin S\}}.$$

Here the condition outside $S$ runs over finite places and $K_p$ is the prescribed unramified subgroup.

`LevelSlicesStatement` takes an ordinary discrete Hecke datum with trivial central subgroup and assumes `CompactAt` at each infinite place. It uses `CompactSlicesStatement`, `SliceL1Statement`, `AdelicSlicesStatement`, `PlaceTestsStatement`, `InfiniteSlicesStatement` and `BoundedSlicesStatement`.

* Every symmetric test in `separatedAt` with this finite weight, at any bound, belongs to `X.Level S`.
* A symmetric test $f$ given by one restricted product with joint infinite part and the specified finite tests also belongs to that level. There is one Hecke bound $d$ satisfied by $f$ such that sums of separated symmetric tests with bound $d$ and weight $z$ approximate $f$ to arbitrary accuracy in adelic Haar $L^1$.

This is an internal application of bounded approximation to the restricted Hecke tests used for the comparisons in Arthur, §1.5, Theorem 1.5.2 and (1.5.3)–(1.5.5), and Mok, §2.5, Theorem 2.5.2 and (2.5.1)–(2.5.8). The ordinary outside unit gives invariance under the omitted subgroups. The coefficient spaces of the original bound and the approximation bound can be added while keeping their common finite level.
