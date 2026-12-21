# Geometric hypotheses for adelic orbits

The comparison uses the argument of Langlands and Shelstad, *On the definition
of transfer factors*, `langlands-shelstad-1987-definition-transfer-factors`,
SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`,
§§1.3, 3.4, 6.3, especially the discussion between (6.3.1) and (6.3.2)
and Lemma 6.3.B. The hypotheses in `Langlands.Endoscopy.TransferFactor.Global`
spell out the pointwise geometry used with the second description of $\mu$.
They are a formulation for this construction, not additional assertions of LS.

Write $K=\bar F$, $B=K\otimes_F\mathbb A_F$, and $C=G^*_{sc}$.
`scOver` and `Maximal.over` are the inclusions of $T_{sc}(B)$ and $T(B)$
in $C(B)$ and $G^*(B)$ respectively. `Maximal.target` is the diagonal
image of a rational torus point. `IsAdelicTwist` expresses the inner twist
identity on adelic points and centrality of `LiftedTwist.defect`, the factor set
$u(\sigma)\sigma(u(\tau))u(\sigma\tau)^{-1}$ on the diagonal. It also
requires locally constant cochains, as for lifts chosen over a common finite
Galois extension.

`OrbitGeometry p a t` specifies the following properties for the rational
point $t$ of the maximal torus $a$.

* The two inclusions are injective, and an element of $T_{sc}(B)$ with
  diagonal image in $C(B)$ is diagonal.
* Every element of $G^*(B)$ centralizing the target comes from $T(B)$.
  Every element of $C(B)$ acting trivially on it comes from $T_{sc}(B)$.
* If $\psi(\delta)$ can be conjugated to the target by $G^*(B)$, some
  conjugator comes from $C(B)$. For rational $\delta$ the conjugator in
  $C(B)$ can be chosen on the diagonal from $C(K)$. These are explicit
  lifting and specialization inputs. The first uses only existence of a
  conjugator in the cover and does not require lifting a specified element.

`OrbitTransport` compares two such rational torus points by $k\in C(K)$
conjugating one target to the other and an $F$-isomorphism of their preimage
tori inducing that conjugation on $B$-points. This isolates the torus map
needed to compare cocycles modulo diagonal points. None of these conditions
refers to a pairing value or to the numerical transfer factor.
