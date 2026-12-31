# The connected centralizer chart for stable unit descent

`StableChartStatement` supplies the geometric input to `StableUnitSumStatement`
for Waldspurger, *L’endoscopie tordue n’est pas si tordue*, §5.4 (2)–(4)
and the restriction of the individual orbital integrals. Work over a
characteristic-zero nonarchimedean local field with a connected reductive
$H$, a reductive integral model $M$ and `WaldspurgerGroupBound F H`.
Take $\epsilon$ in the unramified unit of $M$ of finite order prime to the
residue characteristic, with $z_\sigma=\sigma(\epsilon)\epsilon^{-1}$
central. Conjugation descends to an automorphism with a connected fixed
group. For each presentation $i:D\to H$ of that neutral fixed group we
obtain a connected reductive $D$, a model $N$ realizing the rational and
unramified intersections, the inherited bound and a closed embedding on
rational points.

Write $C(w)=\epsilon i(w)$ using extension of rational points to the
separable closure. Take a topologically unipotent $v\in D(F)$ such that
the full geometric centralizer of $C(v)$ lies in the geometric image of
$D$. There is a topologically nilpotent logarithm $Y$ with an exponential
function $g$ on the rational points $S$ of its geometric adjoint class.
In particular $g(Y)=v$. The set $B$ consists of the points of the geometric
class of $C(v)$ in the unramified unit satisfying $\sigma(b)=z_\sigma b$.

The map $C\circ g$ satisfies `StableUnitChart` for $S$, $B$, the model
lattice of $N$ and the integral subgroup of $M$. This includes coverage
up to integral conjugation, the rational transporter test, support in
$i(D(F))M(\mathcal O_F)$, and the unit test on restriction. These
conditions follow by combining the group Jordan comparison with the
geometric exponential on the connected centralizer and its integral
criterion. This step assumes the stated centralizer inclusion and begins
with the two Jordan coordinates. It precedes the central projection.
