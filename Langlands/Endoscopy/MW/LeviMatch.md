# Correspondence at a fixed semisimple endoscopic Levi point

`Langlands.Endoscopy.MW.LeviMatchStatement` gives a corrected form of the
correspondence implications in Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.3.3 after (1), p. 60. It uses
the domain of $D$ in I.1.8, p. 12, and the rational coset principle of
I.3.1, proof of (8), p. 55.

Work over a characteristic-zero field $F$. Let $L$ be a twisted Levi of a
connected reductive group $G$ with twist $\alpha$ of finite geometric outer
order. Write $M$ for its group and $j$ for its twisted inclusion. On the
endoscopic side take an `Inclusion` $R$ from the chart of $(J,\varphi)$
to that of $(H,\theta)$, with $J,H$ affine. Assume the Levi and ambient
geometric norm charts $n,N$ satisfy Weyl compatibility and `Aligned` for
$j,R$, and $n$ satisfies `Descends`. These are the torus and Galois
conditions in `LeviNorm`. The statement assumes these data are given.

Fix a rational semisimple point $\delta$ of the endoscopic Levi chart.
For every rational ambient point $q$,
$$
 D_N(R(\delta),q)\quad\Longleftrightarrow\quad
 q\text{ is strongly regular in the ambient chart and }
 \exists g\in G(F),\ m\in M(F),\quad
 g^{-1}q\alpha(g)=j(m)\ \text{and}\ D_n(\delta,m).
$$
Here $D$ means rational membership in the geometric norm relation together
with strong regularity of the source. In particular $\delta$ stays fixed,
and $q$ need not start in the Levi. The explicit ambient regularity condition
and the use of the full rational group for conjugation account for the two
obstructions exhibited in `BlockCorrespondence`. No ellipticity hypothesis
is imposed.
