# Full reductions at positions with tame root values

`TameCommonModelStatement` asks for `CommonModel f b t v` for two normalized charts
realizing the same transport at a fixed position $v$. The prime and rank
bounds are those of `CommonModelStatement`. The additional hypothesis says
that every $\alpha(v)$ for a root of the chart has denominator prime to the
residue characteristic $p$. The two coordinate systems are arbitrary and the
fields can have different characteristics and universes.

The conclusion gives the same finite group acting on the common grades at
all rational depths, with surjective reductions from both full compact
fixers, open kernels and equivariant quotient identifications. The root
hypothesis also applies directly to `CommonModel.graded`, giving one
reductive realization with nilpotent support on both sides and the split
comparison when the first chart contains a maximal split torus.

Waldspurger, *Endoscopie et changement de caractéristique*, §§2.2–2.3,
2.6–2.7, uses positions in $V_{(p)}$ for the fixed group and the reduction
map, with depth in $\mathbb Z_{(p)}$ for the graded Lie space. See also
§§2.8–2.10 and Lemma 3.3 for the grading and orbit conditions, and
*Changement de caractéristique et intégrales orbitales pondérées*, §3.3,
for the full fixer. The formulation here uses only the values on roots
because the position enters the split Lie filtration through the cuts
$d-\alpha(v)$. In particular it imposes no denominator condition along
central directions invisible to all roots.

`Transport.Admissible.tame_roots` evaluates the defining condition of a
prime-integral point on each root, including those of a subsystem. Thus the
statement covers all admissible pairs. `CommonModelStatement.tame` drops the
extra premise when a model for every rational position is already given.
Neither lemma proves existence from the chart hypotheses alone.
