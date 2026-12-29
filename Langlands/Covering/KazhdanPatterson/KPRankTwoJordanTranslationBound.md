# Small adèlic translations with an archimedean bound

`JordanTranslationBound` requires a constant $L\ge 0$ such that for all
sufficiently small adèles $b$ and all $R\ge 0$ with $|b_w|\le R$ at every
infinite place,

$$
\lvert g(y-b)-g(y)\rvert\le LR
$$

uniformly in $y$. Taking $R=0$ for pure finite translations gives invariance
under sufficiently small such translations. A uniform version for a continuous
family on a compact parameter space passes to the integral against a finite
Borel measure, multiplying $L$ by the total mass.

`eventually_bounded_adele_representatives` refines the small representatives
of `KPRankTwoJordanAdeleReduction`. For any neighborhood $U$ of zero and
sufficiently small idèle norm $|t|$, every $x$ admits $q\in F$ with
$b=t(q+x)\in U$ and $|b_w|\le B|t|^{1/[F:\mathbb Q]}$ for every infinite
place. The constant $B$ is independent of $t$ and $x$.

By compactness of the unit interval, choose a smaller neighborhood whose
images under `jordanContraction` for every parameter in that interval lie in
$U$. Also bound all infinite coordinates there by one. Pick a fixed positive
norm $a$ small enough for the qualitative representative theorem in this
smaller neighborhood. Factor $t$ into an idèle of norm $a$ and the norm
section at $|t|/a$. The first factor supplies the representative and the
second multiplies every infinite coordinate by $(|t|/a)^{1/[F:\mathbb Q]}$.
