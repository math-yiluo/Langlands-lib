# A common lattice for incidence and Whittaker normalization

`matchedFrames : MatchedFramesStatement` is the pair of the private
theorems `matchedEven : EvenMatchedFrames` and
`matchedUnitary : UnitaryMatchedFrames`. The two arguments have the same
structure. For the even special orthogonal group, the point is half of
`shift m F` and the commutator has rank $2m(m+1)$. For the quasi-split
unitary group, the point is `opposite n (Extension a)` and the rank is
$(n+1)n$.

## One rescaling of the group measure

Fix the group Haar measure $μ$, the additive Haar measure $dY$ and the
exponential chart $e$. The even or unitary half of `classicalPatch`
gives $r>0$ such that $r•μ$ is a Haar measure. It agrees with $dY$
under every conjugate of $e$ on small compact open sets. It also
provides the normalized orbit patch at every nilpotent point with the
indicated nonzero power. `evenAction` or `unitaryAction` makes every
Haar measure on the group right invariant, in particular $r•μ$. The
proof chooses $r$ before $ψ$ and $c$, so one rescaling serves every
character and every scale.

## The regular point, the rank and the polar formula

For $ψ$ and $c$, the proof applies `evenFiltration` or `unitaryFiltration`
to $e$. This gives the point $x$, its nilpotence and nonzero power, and
in the even case `EvenNegative`. It gives a linear endomorphism $D$ of
the Lie algebra with $D y = xy - yx$, a compact open subgroup $L$ and
a unit $s$ whose powers tend to zero.

The filtration theorem also gives symmetry and nondegeneracy of $β$.
Write $B$ for the annihilator of $L$ for the pairing character of $β$.
The theorem supplies the identity
$D y ∈ zB ⇔ y ∈ zL + \ker D$ for every unit $z$ and the passage from an
orbit patch on dilated cosets of $B$ to `WhittakerLattices`.

`classicalGerms` gives, for the measure $r•μ$, a quotient orbital
distribution $R$ at every nilpotent point, in particular at $x$.

The patch at $x$ yields a linear map with the commutator formula and
the rank $2m(m+1)$ or $(n+1)n$. Both this map and the filtration's $D$
are given entrywise by the commutator, so they are equal by
extensionality. The same argument identifies with $D$ every
endomorphism quantified in the target. The rank is therefore the
patch's rank. The polar formula is the annihilator identity at $z=1$.
The lemma `scale_one` shows that `scaledSubgroup L 1 = L`, and membership
of $Dy$ in $B$ unfolds to $ψ(β(z,Dy))=1$ for all $z∈L$.

## The volume ratio and the Whittaker lattices

For any finite index type $J$, choose an additive Haar measure $db$ on
$F^J$, a continuous linear injection $C$ from $F^J$ onto the Lie
centralizer of $x$, and a complex weight $w$. Form the complex ratio

$$
q = \frac{dY(L)}{db(C^{-1}(L))}.
$$

The patch, applied to the same $L$ and to $R$, gives $q≠0$ and an
orbit term $T$ at $x$ with weight $w$. Its integral is a
`QuotientOrbital` distribution and $T$ has the `FrameMass` for
$e,C,db,q$. The patch also gives an orbit patch for every compact open
$B$ and every sequence $t$ satisfying the scaled annihilator identity
and $t_k→0$.

Take for $B$ the annihilator of $L$. It is open by `isOpen_annihilator`
and compact by `isCompact_annihilator_compactOpen`, since the pairing
character is a self-dual bicharacter. Take $t_k=s^k$. The last clause of
the filtration result uses the volume normalization of $r•μ$ to turn
this orbit patch into `WhittakerLattices` for the integral of $T$ in the
stated dimension. Thus the lattice $L$ of the polar formula is the one
in the ratio $q$.
