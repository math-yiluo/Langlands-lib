# The Poincaré bundle on `A × A^∨` at reduced points

`poincareOnProductPullbackIso`: for an abelian scheme \(A\) over \(S\) with a
dual given by evaluation data, `poincareOnProduct` is the Poincaré line bundle
on \(A\times_S A^\vee\). Its pullback along a morphism
\(m\colon Z\to A\times_S A^\vee\) is the Poincaré point (`poincarePoint`) at the
two components of \(m\). The point \(m\) followed by the pair map defining
`poincareOnProduct` is \((m_2,m_1)\) (`pairOver_left`). The isomorphism is the
composite pullback isomorphism (`LineBundle.pullbackCompEqIso`).

`nonempty_poincarePoint_reduction`: let \(I\subset R\) be an ideal and
\(A_0\) the reduction of an abelian scheme \(A\) over \(R\) modulo \(I\), with a
dual scheme. Take a point \((x',y')\) of \(A\times_R A^\vee\) that is the
reduction map applied to points \(x\) of \(A_0\) and \(y\) of the reduction of
\(A^\vee\), both over the same point of \(R/I\). The Poincaré bundle of \(A\) at
\((x',y')\) is then isomorphic to the Poincaré bundle of \(A_0\) at \(x\) and the
image of \(y\) under the base-change comparison of duals. This specializes
`nonempty_poincarePoint_baseChange` to \(R\to R/I\), after `poincarePointCongr`.
