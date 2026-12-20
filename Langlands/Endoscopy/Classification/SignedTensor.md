# Signed permutations of the GL tensor factors

`Langlands.Endoscopy.Classification.SignedTensor.SignedTensorStatement` isolates
the tensor algebra of the signed block permutations of [AGIKMS, §1.10,
pp. 29–30 and §6.2, pp. 104–105](#source). The formula below derives from
permuting equal models and using a single chosen involution for each block
label. It applies before introducing the residual factor or taking parabolic
induction.

Let $d:I\to B$ label a finite set of positions, with complex vector spaces
$V_b$ and automorphisms $T_b$ for $b\in B$. Assume $T_{d(j)}^2=1$ for every
$j$. For a permutation $\sigma$ preserving $d$ and $\varepsilon:I\to\mathbf
Z/2$, `action` is the linear equivalence $A(\sigma,\varepsilon)$ of
$\bigotimes_{j\in I}V_{d(j)}$ with pure tensor formula

$$
 \bigotimes_j x_j\longmapsto
 \bigotimes_j T_{d(j)}^{\varepsilon_j} x_{\sigma^{-1}j}.
$$

Here `source` supplies the equality of labels, `slot` transports the vector
along this equality and then applies the indicated power. The sign belongs
to the **destination**. Thus $A(1,0)$ acts identically and

$$
 A(\sigma,\varepsilon)A(\tau,\delta)=
 A(\sigma\tau,\varepsilon+\delta\circ\sigma^{-1}).
$$

Suppose $H_b$ are groups, $\pi_b$ are their representations on $V_b$, and
$\theta_b:H_b\to H_b$ are functions. At each occurring label require
$T_b\pi_b(g)=\pi_b(\theta_b(g))T_b$ for every $g$. Then for the external
tensor product $\Pi$ given by `FiniteTensor.external` we have

$$
 A(\sigma,\varepsilon)\Pi(m) = \Pi(m')A(\sigma,\varepsilon),\qquad
 m'_j = \theta_{d(j)}^{\varepsilon_j}(m_{\sigma^{-1}j}).
$$

`entry` implements this formula with the same label transport. Exponent zero
means identity and exponent one means application once. This last identity
requires no group law for the functions $\theta_b$. In a representation
theoretic application the individual normalized twists, their involutivity,
and the equality of the transformed tuple with the desired conjugation must
be justified separately.

## Source

AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §§1.10 and 6.2, for the block
coordinates and the action they motivate. The dependent tensor formulation
and assertions above are internal algebraic consequences of the displayed
hypotheses.
