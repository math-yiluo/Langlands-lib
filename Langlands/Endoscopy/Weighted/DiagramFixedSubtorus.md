# The neutral fixed torus in an unramified diagram

Waldspurger, *L’endoscopie tordue n’est pas si tordue*, manuscript §3.2, p. 26, condition
(2), requires a maximal torus \(T^\natural\) of \(G_\eta\) with
\(T=Z_G(T^\natural)\). In §5.9(ii), pp. 69–70, the construction takes
\(T=T_0\) and \(T^\natural=(T_0^{\theta^*})^\circ\). This is the case
used at the start of §5.4, pp. 151–152, of *A propos du lemme fondamental
pondéré tordu*. `DiagramFixedSubtorusStatement` isolates
the fixed torus step and records its integral consequences.

Let \(G\) be connected reductive over a nonarchimedean local field of
characteristic zero, subject to `WaldspurgerGroupBound`, with reductive
model \(M\). The automorphism \(\alpha\) has finite order prime to the
residue characteristic and extends to \(M\). Write \(D=(G^\alpha)^\circ\)
and let \(S\) be an \(\alpha\)-stable maximal torus with induced automorphism
\(\beta\). Both subgroups come with reductive models cut out by intersection
with \(M\).

`HasFixedRegularDirection` asks for a cocharacter over the separable
closure fixed by \(\beta\) whose scheme centralizer in \(G\) is \(S\).
For a pinned action the sum of positive coroots is the motivating
example. The condition permits a geometric cocharacter even when the
torus has no rational regular cocharacter.

`DiagramFixedSubtorus` records \(W=(S^\beta)^\circ\) as a maximal
torus of \(D\), its inclusion in \(S\), the commutative square in \(G\)
and \(Z_G(W)=S\). Indeed the fixed direction factors through \(W\)
geometrically. Hence any larger torus of \(D\) centralizing \(W\)
lies in \(S\) and by connectedness lies in \(W\). The integral assertion
asks for one reductive model of \(W\) realizing intersection in \(S,D,G\)
on rational points and on unramified points, and for splitting of \(W\)
over the inertia fixed field. It reflects the tame fixed group construction
on the torus model and the compatibility of schematic closure with closed
inclusions. This file states the result.
