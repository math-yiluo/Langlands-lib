# Geometric transporters with unramified integral defect

Let $F$ be a nonarchimedean local field of characteristic zero and
$F^{\rm nr}$ the inertia fixed field in $F^{\rm sep}$. For an integral
model $\mathcal G$ of a group $G$, `unramifiedUnit` is the image of
$\mathcal G(\mathcal O_{F^{\rm nr}})$ inside $G(F^{\rm sep})$. It uses
the generic fibre identification of the model and the actual inclusion
of coefficient fields.

Suppose $G$ is connected reductive with reductive model $\mathcal G$.
An automorphism $\alpha$ of order dividing a positive integer prime to
the residue characteristic extends to the model. Let $D$ be its neutral
fixed group with a reductive model $\mathcal D$ embedded as a closed
subgroup of $\mathcal G$ compatibly with the inclusion $i$.
`GeometricFixedCosetStatement` asserts

$$
\begin{aligned}
\mathcal D(\mathcal O_{F^{\rm nr}})
 &= i^{-1}\big(\mathcal G(\mathcal O_{F^{\rm nr}})\big),\\
x^{-1}\alpha(x)\in\mathcal G(\mathcal O_{F^{\rm nr}})
 &\ \Longrightarrow\
x\in i(D(F^{\rm sep}))\,\mathcal G(\mathcal O_{F^{\rm nr}})
\quad (x\in G(F^{\rm sep})).
\end{aligned}
$$

The first assertion is the intersection property of a closed model.
The second generalizes the geometric step (1) in the proof of Lemma 5.7(i)
of Waldspurger, *L’endoscopie tordue n’est pas si tordue*, manuscript
p. 66. For $\alpha=\operatorname{Ad}(\xi)$ the defect tests whether
$x^{-1}\xi x$ is in the unramified integral coset of $\xi$. Taking
$x=a^{-1}$ gives the order of factors used for transport by $a$ in the
surviving classes of *À propos du lemme fondamental pondéré tordu*,
§5.4, pp. 152–153.

The reason to expect the stronger integral-defect formulation is that
one can first factor over a finite extension of $F^{\rm nr}$ using
the strictly Henselian fixed-coset argument. For a prescribed defect
$c=x^{-1}\alpha(x)$, the integral factors solve $\alpha(k)=kc$.
This is a fixed-point equation for a tame cyclic action on the smooth
model. Smooth lifting of the same residue point back over the unramified
integers permits changing the integral factor by a fixed element
specializing to the identity, hence in the neutral component.
The statement takes the closed reductive model of $D$ as input.
