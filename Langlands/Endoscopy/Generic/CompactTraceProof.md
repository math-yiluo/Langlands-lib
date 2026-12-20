# Proof of the twisted compact trace formula

`Langlands.Endoscopy.Generic.compactTrace` proves `CompactTraceStatement`
at its full universe generality. Admissibility includes smoothness, so
`compactApproximation` (from `CompactApproximationProof`) applies to the
same sequence of compact types. Write $P_n=ρ(f_n)$, $W_n$ for the
isotypic space of level $n$, and $T_n=P_nA$, a finite-rank endomorphism
because $P_n$ has finite rank (`Character.finiteRankIntegratedAction`).
The twisted distribution on $f_n$ is the finite-rank trace of $T_n$ by
definition. Compact approximation gives four facts used below: $P_n$ maps
into $W_n$, so $T_n$ does too; $P_n$ fixes $W_n$; at all sufficiently
high levels Whittaker functionals separate $W_n$; and for a fixed vector
$v$, eventually $ℓ(P_nv)=ℓ(v)$ for every Whittaker functional $ℓ$.

## Trace through a line

The private lemma `traceOnLine` computes the trace of a finite-rank
endomorphism $T$ with image in a subspace $W$, given a linear form $Ω$
injective on $W$ and a vector $x∈W$ with $Ω(x)=1$. For each $v$, both
$Tv$ and $Ω(Tv)x$ lie in $W$ and have the same value under $Ω$, so they
are equal. Thus $T$ is the rank-one operator $v↦Ω(Tv)x$, and
`FiniteRankEnd.trace_rankOne` gives $\operatorname{tr}T=Ω(Tx)$.

## Nonzero Whittaker space

Choose a nonzero Whittaker functional $Ω$ and a vector $w_0$ with
$Ω(w_0)=1$. Consider a level $n$ at which separation holds, at which
recovery holds for $w_0$, and at which $A$ preserves $W_n$; all
sufficiently large $n$ qualify. Put $x=P_nw_0∈W_n$; recovery gives
$Ω(x)=Ω(w_0)=1$. The multiplicity hypothesis writes every Whittaker
functional as $bΩ$, so a vector of $W_n$ killed by $Ω$ is killed by all
of them and is zero by separation: $Ω$ is injective on $W_n$. By the
lemma above, the trace of $T_n$ is $Ω(T_nx)$. Since $A$ preserves $W_n$
and $P_n$ fixes it, $T_nx=P_nAx=Ax$. Finally $Ω(Ax)=sΩ(x)=s$, which is
the value of the right side because the Whittaker space is nontrivial.

## Zero Whittaker space

If the space of Whittaker functionals is trivial, its only element is
zero, so every vector is annihilated by all Whittaker functionals. At the
levels where separation
holds, each $T_nv∈W_n$ is therefore zero, so $T_n=0$ and its trace is
$0$, which is the value of the right side.
