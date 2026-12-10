# Haar masses of finite cylinders

Let a topological group \(G\) have continuous component homomorphisms to local
groups \(J_i\) with compact open subgroups \(K_i\). Suppose the base cylinder
specified by the \(K_i\) is compact and open in \(G\). For a finite set \(S\) of
indices, suppose every tuple in \(\prod_{i\in S}J_i\) lifts to an element of
\(G\) whose components outside \(S\) lie in the \(K_i\).

`Langlands.measure_cylinder_mul_prod` compares the Haar mass of the base
cylinder \(C_0\) with that of a cylinder \(C_U\) given by open sets \(U_i\)
that agree with \(K_i\) outside \(S\). For Haar measures \(\mu\) on \(G\) and
\(\nu_i\) on the local groups, the identity is
\[
\mu(C_U)\prod_{i\in S}\nu_i(K_i)
= \mu(C_0)\prod_{i\in S}\nu_i(U_i).
\]

The proof restricts to the open subgroup specified by the conditions outside
\(S\) and pushes its Haar measure along the finite projection. The lifting
hypothesis makes the pushforward left invariant, and the base cylinder gives
a compact open rectangle of positive finite mass. Haar uniqueness compares
the pushforward with `Measure.pi`, and the rectangle formula gives the same
normalization scalar for both cylinders.
