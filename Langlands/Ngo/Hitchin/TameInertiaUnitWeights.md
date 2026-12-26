# Averaging on powers of the group of units

This module constructs the weights of `TameInertia.Averaging` (module
`TameInertiaAverage`) for a power of a group of units with an integral
matrix action. Let
\(f:B\to C\) have square-zero kernel. On the units with image one in \(C\),
define
\[
  s_b(x)=1+b(x-1).
\]
The inverse of this value is \(1-b(x-1)\). Since any two elements of the
kernel multiply to zero, \(s_b\) is multiplicative in \(x\) and
\(s_{b+c}(x)=s_b(x)s_c(x)\). Thus for an element \(w\) of trace one,
the product of all \(s_{g(w)}(x)\) is \(x\).

`unitAveraging` uses an identification of the group of points with a power
of \(B^\times\) under which the reduction kernel consists of tuples with
each coordinate reducing to one. It transports \(s_{g(w)}\) coordinate by
coordinate. The action of \(i\in G\) on the ring takes \(s_b\) to \(s_{i(b)}\).
The integral matrix part acts by products of powers, which commute with
every \(s_b\) by multiplicativity. These facts prove the translation law
for the weights and yield an `Averaging` structure.
