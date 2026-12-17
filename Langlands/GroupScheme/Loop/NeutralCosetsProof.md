# Proof of the finite kernel sequence on geometric Picard points

The theorem `neutralCosets` proves `NeutralCosetsStatement`. Let $K$ be
algebraically closed, $R=K[[t]]$ and $F=K((t))$. Let $i:H\to G$ be the
relative identity component of $G$ over $R$, with both models smooth,
affine and commutative and $G_F$ connected. Write $P_J(K)$ for the
framed torsor classes of $J=H,G$ with the multiplication given by the
supplied `TwistedTorsorStatement`.

Completeness at $(t)$ makes $R$ Henselian, and taking the constant
coefficient gives the residue map. Apply `henselianComponents` to get
a finite special-fibre component quotient $C$, surjective reduction
$r:G(R)\to C$ with kernel the image of $H(R)$, and an isomorphism on
the generic fibre. By `bijective_loops` the latter induces a bijection
$f:H(F)\to G(F)$.

Write $a_0:H(R)\to H(F)$ and $a:G(R)\to G(F)$ for restriction.
`targetLoop_sectionLoop` uses naturality on affine points to show that
$f a_0=a\,i_R$. The map $a$ is injective by `integrality`. For each
model, `fieldCosetComparison` gives a loop representative for every
framed torsor class. Thus the maps `picardLoop`
$$
q_0:H(F)\longrightarrow P_H(K),\qquad q:G(F)\longrightarrow P_G(K)
$$
are surjective. Applying `ofLoop_rel_iff` with the identity loop shows
that their kernels are the images of $a_0$ and $a$, respectively.

In `compareQuotients` the composite $d=q_0 f^{-1}a$ has kernel
$\ker r$. Indeed $d(y)=1$ exactly when $a(y)=f(a_0(z))$ for some
$z\in H(R)$, and injectivity of $a$ makes this equivalent to
$y\in i_R(H(R))$. Hence $d$ descends along $r$ to an injection
$\delta:C\to P_H(K)$ with $\delta(r(y))=q_0(x)$ whenever $f(x)=a(y)$.

For the prescribed change of structure group $p$, `extendClass_ofLoop`
gives $p q_0=q f$. Surjectivity of $q_0$ lets us check multiplication
on representatives, making $p$ a homomorphism. Surjectivity of $q$ and
$f$ makes $p$ surjective. If $p(q_0(x))=1$, then $f(x)=a(y)$ for some
$y\in G(R)$, so $q_0(x)=\delta(r(y))$. Conversely,
$p(\delta(r(y)))=q(a(y))=1$. Since $r$ is surjective, this proves
$\operatorname{im}\delta=\ker p$.
