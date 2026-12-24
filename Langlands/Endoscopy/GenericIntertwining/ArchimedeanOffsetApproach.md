# Approaching a regular value at a nonzero wall coordinate

For individual steps of the reduction in AGIKMS v3, §2.1, pp. 36–38, the product of the local coefficient and normalizing scalar need only have nonzero limit. Its value can cancel against those of other steps. The lemmas here implement this form of specialization on the smooth induced models in Theorem 1.8.1, p. 27.

Fix a meromorphic Weyl family $A$ based at $x$ and $H\ne 0$. `OffsetApproach` records a complex affine line $\nu$ through $x$ with $\nu(z)(H)=z+x(H)$ and a sequence $t_n\to 0$ having positive real parts and $\nu(t_n)$ regular for $A$. Given any further open dense set $D$, `exists_offset` constructs such a line with every sample in $D$. Pull back the intersection of $D$ and the regular domain by translation by $x$. Apply `exists_approach` at zero with the identically zero family, whose regular domain is the whole space, and translate the resulting line. The original family is used on the translated line, so no change of the compact model of $A$ is needed.

`RegularAt.scale_const` proves regularity of the family scaled by a constant using smooth continuity of scalar multiplication and multiplication of each compact-picture test. In `whittaker_at_ratio`, let $c(t_n)\to a\ne0$ and assume the eventual identity on compact-finite vectors transported along the line,

$$c(t_n)\,\Omega'_{t_n}(A(\nu(t_n))f_{t_n})=\Omega_{t_n}(f_{t_n}).$$

Under the unitarity, admissibility, line continuity, `LineForms` and regularity assumptions of `whittaker_of_limit`, apply that lemma to $aA$ and $c/a$. This yields $\Omega'_0\circ(aA(\nu(0)))=\Omega_0$ on the entire smooth model.
