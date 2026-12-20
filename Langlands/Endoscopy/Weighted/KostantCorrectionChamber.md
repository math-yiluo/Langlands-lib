# Negative roots for adjacent chambers

The subgroup `common` consists of points in the negative unipotent subgroup whose
conjugates by the inverse corrected representative also belong to it. Two linear
forms on the character lattice give sufficient conditions for root groups to lie
there.

Fix a simple root $a$. For the simple step of `KostantCorrectionStatement`,
write $m=a^\vee(t)n_a$, where $n_a$ is the simple representative. The
intersection used here is $U^-\cap mU^-m^{-1}$. To detect root subgroups
in it, the proof sets
$$
d(\chi)=\langle\chi,-\lambda\rangle,\qquad
\ell(\chi)=d(\chi)+d(s_a\chi),
$$
where $\lambda$ is `positiveCocharacter` for the pinning.
For a positive root $i$ we have $d(-i)>0$. The reflection $s_a$ preserves
positivity of all such roots except $a$, so $d(s_a(-i))>0$ for $i\ne a$.
In particular $\ell(-a)=0$ and $\ell(-b)>0$ for every other simple root $b$.
Conversely, if a root $\alpha$ has both $d(\alpha)>0$ and $\ell(\alpha)>0$,
write it as $-i$. The first inequality makes $i$ positive and the second
excludes $i=a$, giving $d(s_a\alpha)>0$.

`RelativeRoot.subgroup_le_dynamicUnipotent` puts the root subgroup of
$\alpha$ in $U^-$ when $d(\alpha)>0$. Conjugation by $m^{-1}$ acts first by
a torus point, which preserves this subgroup, then by the inverse normalizer
representative, which takes it into the root subgroup of $s_a\alpha$.
The two inequalities therefore give `root_common`. For `positive_point` and
`negative_point`, equivariance places the image of each simple root map
inside its relative root subgroup, and the corresponding cocharacter test
puts the point in $U^+$ or $U^-$.
