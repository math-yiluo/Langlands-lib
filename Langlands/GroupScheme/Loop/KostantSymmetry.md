# Twisted Kostant sections and local Picard actions

For a twisted Kostant pair in good characteristic, `SectionSymmetry.ofKostant`
constructs the data for the action of Ngô §3.3. The equivariant homomorphism
is the descent of the centralizer comparison for the split pinning. Its
restriction to the regular locus identifies the two centralizers. The
regular orbit theorem places the Kostant section in this locus. The
structure theorem gives smoothness, affineness and commutativity of the
section centralizer. The ambient group is a reductive twist, and both
vector space and parameter space are affine over the base.

`CameralFrameMap.uniform_actionIso` is the comparison step of Ngô §3.5.1.
Work over a power series disc with residue field $k_v$ finite over a finite
field $k$, with a reduced root datum on finite free lattices, a choice of
base in good characteristic and twisted Weyl action. Assume a normalized
cameral evaluation satisfying the root condition. For a generically regular
parameter $x$ there is an $N>1$ working for every finite extension $k'/k$.
On $\operatorname{Spec}(k_v[[t]]\otimes_k k')$, compare the pullback $c$
of $x$ and any $d$ congruent to $c$ modulo $t^N$. For every power series
disc mapping there over the original disc, the two pulled back parameters
yield isomorphic Picard actions on their affine Springer functors.

The proof first chooses a single Lie transport over the extended base by
`uniform_lieTransport`. The twisted adjoint vector space represents a
self-centralizing Lie chart. Applying `SectionSymmetry.actionIso` to that
transport gives the whole family of equivariant isomorphisms. This step
concerns actions over each disc's coefficient ring. Comparing their
restrictions of scalars to $k'$ is a separate step.
