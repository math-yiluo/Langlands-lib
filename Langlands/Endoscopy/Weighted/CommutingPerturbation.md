# Uniform control of commuting perturbations

This is a topological criterion for comparing the two integral loci in
the local constancy argument of Halleck-Dubé, *The weighted fundamental
lemma for non-split groups*, §16, proposition on local constancy, part 2.
The criterion is derived from compactness of a shell in the Lie algebra.

Let \(V\) be a Hausdorff topological Lie algebra over a nontrivially
normed field, \(M\) a compact open additive subgroup and \(f\) a
continuous map into a Hausdorff space. Suppose that
\[
 f(u)=f(x),\quad f(z)=f(0),\quad [u,z]=0 \quad\Longrightarrow\quad z=0.
\]
Then `eventually_mem_iff` gives a neighborhood of \(x\) such that for
every \(y\) in it commuting with \(x\) and every \(f\)-preserving linear
Lie automorphism \(e\),
\[
 e(x)\in M\quad\Longleftrightarrow\quad e(y)\in M .
\]

Fix \(a\) with \(0<|a|<1\). The set `shell M a` consists of \(z\in M\)
with \(a^{-1}z\notin M\). It is compact and omits zero. Every vector
outside \(M\) has a first multiple by a power of \(a\) in \(M\), and
this multiple lies in the shell.

The pairs \((f(u),f(z))\) for commuting \(u\in M\) and \(z\) in the
shell form a compact set missing \((f(x),f(0))\). The powers of \(a\)
together with zero also form a compact set. Consequently, when \(y\)
is sufficiently close to \(x\), all pairs
\((f(v), f(a^n(y-x)))\) with \(v=x\) or \(v=y\) avoid the former compact
set. If \(e(v)\in M\) and \(e(y-x)\notin M\), its first multiple in
the shell commutes with \(e(v)\), contradicting this avoidance. Thus
\(e(y-x)\in M\) whenever either image belongs to \(M\).
