# The cuspidal defect map with its two Haar lines

`TwistedHaarEpsilonStatement` expresses the geometric identity in
Mœglin–Waldspurger, vol. 2, VIII.4.4, proposition and (1), p. 975, with
the cuspidality conclusion discussed after (5) on p. 977. The field is
nonarchimedean of characteristic zero. Write \(T\) for the compact orbital
classes `tests t B.param.P.value` with the required vanishing near the
exceptional parameters in [TwistedExceptional](TwistedExceptional.md).

Assume the measured comparison data, local induction hypotheses and
expansions of [TwistedMeasuredDefect](TwistedMeasuredDefect.md).
`DescentCoverage` asks for [induction data](TwistedCuspidal.md) for
each proper source Levi \(R\) of \(M\). Properness means that the
subgroup functor image of the Levi inclusion is different from the
whole group. These data include the normalized constant term and the
ordinary and individual endoscopic descent identities, with the required
lower comparison domains. Their existence is a hypothesis.

The class \(\epsilon_{\tilde M}(f)\) is required to satisfy
[`EpsilonBound.Cuspidal`](EpsilonBound.md). It vanishes on every regular
orbit coming from such an \(R\), where regularity is required also in
\(M\). Write \(C\) for this subspace `cuspAlmost` of the almost compact
orbital quotient. The statement asks for a linear map
\[
 e:T\otimes\mathrm{Mes}(G(F))\longrightarrow
 C\otimes\mathrm{Mes}(M(F)).
\]
For every \(d\) in `sourceGeom M` tensored with the dual Levi measure
line and every measured input \(f\), `HaarIdentity` reads
\[
 \langle d,e(f)\rangle =
 I_{\tilde M}^{\tilde G,\mathcal E}(d,\iota f)
 - I_{\tilde M}^{\tilde G}(d,\iota f),
\]
where `includeHaar` is the inclusion \(\iota\) tensored with the identity.
The two weighted terms use [the fixed source measures](Weighted/SourceStability.md).
The pairing uses an [evaluation on geometric distributions](EpsilonEvaluation.md)
and a [Haar coordinate](../../Analysis/Local/HaarLine.md) on \(M(F)\).
The assertion includes existence of an evaluation and uniqueness of \(e\)
for **each** such evaluation and coordinate separately.

For fixed source measures \(dg_0,dm_0\), take \(dg=a\,dg_0\) and
\(dm=b\,dm_0\). In these coordinates the asserted formula is
\[
 [e(f)]_{dm}=b^{-1}a\,\epsilon_{\tilde M}([f]_{dg}).
\]
This change of coordinates follows from the two tensor factors. It
keeps the comparison data and the weighted integrals fixed.
