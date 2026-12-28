# The Kottwitz group at a full finite place

In James Arthur, *A stable trace formula III. Proof of the main theorems*,
§7, proof of Lemma 7.2, p. 101, the identification of the global and local
groups $K(T^*)$ at a full place permits correction of the embedding
obstruction. `FullKottwitzStatement` states this identification and the
corresponding character calculation. The ambient group $G$ in the module
plays the role of Arthur's $M^*$.

Let $T$ be the elliptic maximal torus of `a : Choice F G` and $T_1$ its
preimage in the simply connected cover of the derived group. The map
$u:X_*(T_1)\to X_*(T)$ has image $Y$. Suppose the Galois extension of
number fields $E/F$ splits $T$ and has a unique place over the finite
place $v$. Use the standard place embedding to let the local absolute
Galois group act on $X_*(T)$ via the decomposition map $d$. Write $D$
for this local action and $\Gamma$ for the absolute global action.

The group `Elliptic.kottwitzGroup a` consists of elements of
$\widehat T_1^\Gamma$ admitting local fixed lifts to $\widehat T$ at
every finite and real place. The statement asserts that each has a
**globally fixed** lift. Moreover, restriction along $u$ induces the
isomorphism

$$
  \pi_0\bigl(\widehat T^D/Z(\widehat G)^D\bigr)
  \xrightarrow{\ e\ } K(T).
$$

Here `FibreLabel.Kappa` computes the left side by dividing the fixed
dual torus first by the characters trivial on $Y$, then by the identity
component. The formula on representatives specifies $e$ independently
of the choice of a lift.

For any obstruction character $\chi$ on $K(T)$ there is consequently a
unique character $\psi$ of the local group with
$\chi(\kappa)\psi(e^{-1}\kappa)=1$ for every $\kappa$. This is the
character needed at the spare full place. The assertion concerns the
dual groups. It does not assert the action on admissible embeddings or
prove the global embedding criterion.
