# A pairing using the integral forms of a real cycle

`Presentation.logPairing` is a coordinate construction for the study of the joint pairing in Mœglin–Waldspurger I.2.3 and real transfer in I.4.13. The two complexes here are `geometric` and `weilDual` for the same presentation. The construction assumes the source character group $M$ and the group of relations $N$ are free over $\mathbb Z$. The Weil cochain is locally constant. The result establishes the pairing laws for these models without identifying the pairing with a particular normalization in the literature.

Take a pair of logarithms of the phases of the geometric cycle as in `KLogForms` with associated integral forms $l,t$. For a dual cycle $(c,d)$, `Logs.eval` is
$$d(l)c(j)(t).$$
Here the integral forms are written additively. A different choice of logarithms adds $k-k\circ\tau_M$ to $l$ and $k|_N+h+h\circ\tau_N$ to $t$. The extra terms from $h$ cancel by `weil_norm`. The remaining contributions are inverse to each other by `weil_differential`. This proves `Logs.eval_eq`.

`logValue` chooses logarithms on geometric cycles and assigns $1$ outside them. On cycles the preceding independence lets us compute with any logarithms. Adding logarithms gives multiplicativity on the geometric side. Multiplicativity on the dual side is pointwise. Geometric boundaries admit logarithms with both forms zero. On a dual boundary the two evaluations cancel by the identity $l|_N=t-t\circ\tau_N$ from `Logs.compatible`. Together these calculations give the four laws of `TorusComplex.Pairing`.
