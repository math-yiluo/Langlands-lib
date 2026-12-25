# Projecting compact supports

`Epsilon.epsilonExterior` proves `EpsilonExteriorStatement`, combining
the link subtraction with the local construction of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.4.4,
pp. 976–977. The statements named as hypotheses of `ExteriorStatement`
remain hypotheses; the proof only combines them.

For identical inputs `regularDefect` is zero, since $I-I=0$, and its image
under the linear left inverse in the definition of `epsilon` is zero. This
proves `diagonal`.

For `exterior`, the weighted difference statement applied to the compact
class statement gives `LinkPair.DefectFormula` for the link pair. For a
fixed input take the two compact sets witnessing compact support modulo
the group action for the ordinary and endoscopic compact forms. The union
of their images under the continuous semisimple invariant is compact. If
the parameter of a regular index lies outside the image of one of the
sets, its support misses the saturation of that set: otherwise a point of
the support would be a translate of a point of the set, and invariance
of the parameter under the action and the fibre condition would put the
parameter in the image. This is `RegularLinks.disjoint`.

Consequently both compact forms vanish at the regular indices whose
parameter is outside the union. Substitution in the defect formula leaves
the bottom ordinary functional on the difference of the theta maps, and
the bottom and top identifications of `RegularLinks` turn this into the
regular identity `Away` for $\theta={}^c\theta-{}^c\theta^{\mathcal E}$
(`RegularLinks.away`).

The second conclusion `Realizes` follows from the construction statement
`EpsilonMapStatement`, a hypothesis of `ExteriorStatement`, applied to
this `Away`. Its own hypotheses come from the other named statements: the
local defect statement from the germ statement with the ordinary Shalika
laws at both levels, patching from the patch statement with the Shalika
laws on the Levi, detection from the patch statement with orbital
separation, and the two evaluation statements from the evaluation
statement, the second with the Shalika laws on the Levi.
