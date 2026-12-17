# Jacquet evaluation on a line of parameters

For a nonarchimedean normalized induction the Jacquet functional in AGIKMS
§1.8 starts from a scalar integral. `JacquetCell` records the opposite
radical $\bar N$, a representative $t$, the domain $N'=t\bar N t^{-1}$
inside the upper unipotent $U$, and a Haar measure $\mu$ there. Given a
character $\chi$ of $U$, a functional $\omega$ on the inducing space and
a section $f$, `HasIntegral` requires integrability and the equality

$$\int_{N'} \omega(f(t^{-1}n))\chi(n)^{-1}\,d\mu(n)=a.$$

In the application $t$ is the pinned lift of $w_\ell w_\ell^M$, the
product of longest Weyl elements for the connected groups. The predicate
by itself does not select this lift, relate the opposite radical to the
parabolic, normalize the Haar measure, or require the Levi functional to be
Whittaker. Those are inputs to identifying a particular Jacquet integral.

`Flat` means that $f_z|_K=f_0|_K$ for all $z\in\mathbf C$.
`Continues` tests a given family of Whittaker functionals $\Omega_z$ along
one complex line of representations on the same space. It requires a compact
open $K$ with $P K=G$, flat lifts through every section at zero, and an open
connected set $S$ containing zero. On a nonempty open subset $A\subseteq S$
the integrals must give the evaluations on all sections. On $S$ each
$\Omega_z(f_z)$ for a flat family must be analytic. Thus a second analytic
function giving the same integral on $A$ has the same value at zero by
analytic uniqueness (`Continues.eval_zero`). Lifting each section at zero
then proves `Continues.unique_zero` for two such families with the same
data. The hypotheses concern a specified line and region. Existence of a
continuation and compatibility between different lines are separate issues.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.8
p. 27, the Jacquet integral preceding Theorem 1.8.1. The linewise test and
uniqueness lemmas express the holomorphic continuation in that formula on
flat families of smooth sections.
