# Smoothness of the difference map of an étale chart

For a presheaf of groups on schemes over \(S\), `chartDifference a`
sends a pair of points of a chart \(a\colon U\to G\) to \(a(u)a(v)^{-1}\).
The chart need not cover the whole group.

The proof of `isSmooth_chartDifference` tests the difference map against
a scheme map \(g\colon T\to G\). It first pulls the chart back along
the map \(T\times_S U\to G\) given by \((t,v)\mapsto g(t)a(v)\).
The resulting scheme represents the desired base change, since giving
a point of the pullback amounts to solving \(a(u)=g(t)a(v)\). The
projection to \(T\times_S U\) is étale, and the projection from
\(T\times_S U\) to \(T\) is smooth when \(U\) is smooth over \(S\).
Their composite is smooth.

This is the change of variables for the group difference map applied to
an étale chart. It is used in constructing the open fibrewise identity
component described in Bosch, Lütkebohmert and Raynaud, *Néron Models*
(1990), §8.4 after Theorem 3 (printed p. 233, PDF p. 240).
