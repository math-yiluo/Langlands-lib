# Separating an additive change of heights by faces

In Arthur, *The local behaviour of weighted orbital integrals*, §6,
(6.1)–(6.2), pp. 250–251, the change from an inner variable to a product
with an outer variable requires coefficients local to each parabolic.
The underlying heights here also allow the additive logarithms from
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–195. `FaceExpansionStatement` states a Euclidean
separation formula for this purpose. It does not evaluate the orbital
integral or identify the coefficients with a separate spectral limit.

For a signed height $K$, `FaceValuesStatement` asserts that there exist
values $k_Q$ satisfying `ProjectsOnFaces`. For every chamber $P$ above
$Q$ the orthogonal projection of $K_P$ onto the face space equals $k_Q$.
This follows from `sub_mem_faceOrthogonal` in `WeightProjectionProof`
applied to both parts of the signed height.

Write $R_Q$ for the Levi roots of $Q$ and $d_Q$ for the relative rank of
$R$ minus that of $R_Q$, both at the same Levi space $a$. For fixed $R,a$
the second clause asks for continuous functions $c_Q:E\to\mathbb C$ with
$c_\varnothing=1$ satisfying `SeparateHeights`. For all signed heights
$H,K$, all such projected values and all real $t$ the formula is

$$
 w_R(H+tK)=\sum_{Q\in\mathrm{faces}(R,a)}
 t^{d_Q} c_Q(k_Q)\,w_{R_Q}(S\mapsto H_{Q\cup S}).
$$

Here $w$ is `twistedWeight` and the last factor is `onFace`. The same
functions work for all $H,K$. This permits evaluating a coefficient with
only the projected change at its own face.

The formula is obtained by integrating the identity in `WeightVariation`
inductively in the relative rank. At rank zero only the empty face occurs.
For a ray $B$, expand its Levi weight in the derivative by induction.
Each Levi face $T$ gives the ambient face $Q=B\cup T$, as can be seen by
a small perturbation of a point of $B$ towards one representing $T$.
The new Levi roots are $R_Q$ and the Levi face space for $T$ is the
ambient face space for $Q$. Consequently $k_Q$ supplies the projected
value in the smaller expansion, and $k_B$ is its projection onto the
space of $B$. The unit ray vector $N_B$ in the derivative formula lies in the
space of $B$, so its pairing with $k_B$ equals its pairing with $k_Q$. A pair $(B,T)$ contributes to $c_Q(x)$ the continuous function

$$
 -\langle N_B,x\rangle c^{B}_T(x)/d_Q,
$$

where $c^{B}$ denotes the smaller expansion. Indeed the power of $t$ in
the derivative is $d_Q-1$. Sum over all such pairs and take the constant
term from the empty face. The module states the result without proof.
