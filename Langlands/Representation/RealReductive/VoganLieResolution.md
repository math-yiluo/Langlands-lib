# A free resolution with the same generators in every degree

`VoganLieResolution` represents an augmented resolution of a complex Lie module $V$. The unaugmented terms are copies of the same free module $P=U(L)^{(I)}$. There are differentials $d_n:P\to P$ for $n\geq 1$, with $d_0=0$ for uniform indexing. The augmentation $p:P\to V$ is surjective. The image of $d_1$ is the kernel of $p$, and that of $d_{n+2}$ is the kernel of $d_{n+1}$. All maps intertwine the Lie actions.

The construction in `VoganLieResolution.nonempty` uses a set $I$ of finite trees. Leaves carry vectors in $V$. A branch carries two smaller trees and an enveloping element. The trees map onto $V$ by the leaves and onto $P$ by reading a branch as a generator indexed by the first tree with the specified coefficient, plus the sum encoded by the second tree. Induction on finitely supported functions gives the latter surjectivity.

Extend the map to $V$ from the free generators. For each successive kernel, take the map onto $P$ and replace values outside the kernel by zero. Its extension has image equal to the kernel, since intertwiners also respect the enveloping action. Recursing on these maps gives the resolution.

This is an internal form of the elementary construction by successive free covers. It permits character conditions on a Lie subalgebra to be tested in all degrees using a single underlying vector space.
