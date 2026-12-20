# The tempered normalization from the Jacquet comparison: the proof

`Langlands.Endoscopy.TwistedGL.temperedFromJacquet` proves
`TemperedFromJacquetStatement`. It is the reduction in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, §3.2, pp. 65–66
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`): the
left square (pinned change of variables) and the middle square (the
normalized intertwiner at zero) combine into the Whittaker equation for
the full twisted operator at zero.

The main step is `temperedFromJacquet_of_pinnedJacquet`. It derives the
statement from `PinnedJacquetStatement`, taken at the block universe
`max u v`. `temperedFromJacquet` applies it to `pinnedJacquet`, the proof of
`PinnedJacquetStatement` in the module `PinnedJacquetProof`.

## Notation

Fix the data of `HasTemperedComparison`: a block shape $D$, blocks
$\pi'$ and $\pi$ with block equivalences $e_i:\pi'_i\to\pi_i$, a
permutation $w$, and a twisted value $W$ at zero. Write $D^r$ for the
reversed shape and $\delta$ for `thetaBlocks`, so that $\delta_i$ is the
pullback of $\pi_{i^r}$ along the pinned twist $\theta$ (`glTwist`). Let
$T$ be `thetaTensor`, $\iota$ the reindexing `tensorReindex` of the
$\delta$-tensor by $w$, and $E=\bigotimes_i e_i$. The hypothesis
`IsLeviNormalized` supplies equalities $h$ and $h_\delta$ identifying the
permuted shape and blocks $(wD^r,w\delta)$ with $(D,\pi')$. Write $\kappa$
for the induced identification `blockTensorCast` of tensors. It also
supplies a nonzero Whittaker functional $\omega$ on the $\pi$-tensor with
$\omega(E\kappa\iota T x)=\omega(x)$. The hypothesis `IsTwistedValue` supplies a
pinned pullback $P$ at zero, a normalized value $R_0$ at the parameter
$\theta 0$ for $(D^r,\delta,w)$ and the cast `inducedCast` with
$W f = I(e)\bigl(\mathrm{cast}(R_0(Pf))\bigr)$. Fix the Borel
σ-algebras on $F$ and $\mathrm{GL}_n(F)$ and the additive Haar measure
$\mu$ of the self-dual $\nu$.

## The functionals on the inducing tensors

1. `thetaBlocks_irreducible_tempered`: each $\delta_i$ is irreducible and
   tempered. It is the composite of $\pi_{i^r}$ with the continuous
   automorphism `glTwistContinuous`. Irreducibility and temperedness are
   preserved by `isIrreducible_comp_continuousMulEquiv_iff` and
   `isTempered_comp_continuousMulEquiv`.
2. `thetaFunctional_mem`: $\omega_\theta=\omega\circ T^{-1}$ is a Whittaker
   functional on the $\delta$-tensor for the reversed Levi at exponent
   zero. Write `reversedLeviTwist` for the map sending $u$ in the reversed
   Levi to the element whose block at $j^r$ is $\theta(u_j)$.
   `leviTensor_thetaTensor` shows that $T$ intertwines $u$ with
   `reversedLeviTwist` $u$. That element lies in the Levi upper unipotent
   subgroup (`reversedLeviTwist_mem`). It has the same Levi Whittaker
   character because $\psi\circ c=\psi$
   (`leviWhittakerCharacter_reversedLeviTwist`, through
   `entrywiseCharacter_upperTwist`). At exponent zero the twisted blocks
   act as the original ones (`twistedBlocks_zero_apply`,
   `leviTensor_zero_tprod`). Since $T$ is bijective, $\omega_\theta\ne0$.
3. $\omega'=\omega_\theta\circ\iota^{-1}$ is the functional that
   `TwistedWhittaker` attaches to $\omega_\theta$. Evaluating the identity
   from `IsLeviNormalized` at $x=T^{-1}\iota^{-1}y$ gives
   $\omega'=\omega\circ E\circ\kappa$. The map $E$ intertwines the Levi
   actions at zero (`blockEquivalences_leviTensor`). After the equalities
   $h,h_\delta$ are substituted, $\kappa$ is the identity. Hence $\omega'$ is
   a Whittaker functional (`functional_comp_blockEquivalences`,
   `functional_comp_blockTensorCast`). It is nonzero because
   $\omega_\theta\ne0$.

## The Jacquet families and the middle square

4. `JacquetExistence`, applied to $(D^r,\delta,\omega_\theta)$ and to
   $(wD^r,w\delta,\omega')$ with the measure $\mu$, gives Jacquet families
   $\Omega_\theta$ and $\Omega_E$.
5. `TwistedWhittaker` requires $\delta_i\cong\theta^*\delta_{(w i)^r}$ up to
   rank. The chain is
   $\delta_i=(w\delta)_{w i}\cong\pi'_{w i}\cong\pi_{w i}=\pi_{(w i)^{rr}}$,
   using `blockRankIso_of_index_eq`, `blockRankIso_of_heq` with
   $h,h_\delta$, and $e_{w i}$. Then
   $\theta^*\theta^*\pi_j\cong\pi_j$ through the identity map because
   $\theta$ is an involution (`rankIso_pullback_pullback`, `glTwist_glTwist`).
6. `TwistedWhittaker` then gives, for every normalized value $R$ at zero
   and every section $f$,
   $\Omega_E(0)(\mathrm{source}(Rf))=\Omega_\theta(0)(\mathrm{source}\,f)$.
   Since `thetaParameter` $0=0$, this applies to $R_0$ at the parameter
   $\theta 0$.

## The left square

7. `jacquetFamily_cast` transports $\Omega_E$ along $h,h_\delta$. It gives a
   Jacquet family $\Omega_2$ for $(D,\pi',\omega'\circ\kappa^{-1})$ with
   $\Omega_2(t)(\mathrm{source}(\mathrm{cast}\,f))=\Omega_E(s)(\mathrm{source}\,f)$
   whenever the parameters $s$ and $t$ correspond. Here
   $\omega'\circ\kappa^{-1}=\omega\circ E$ and
   $\omega_\theta(T(Ex))=\omega(Ex)$. Thus `PinnedJacquetStatement`, with
   $\omega_\theta$ and $\omega\circ E$, gives
   $\Omega_\theta(\theta 0)(\mathrm{source}(P\,I(e)f'))=\Omega_2(0)(\mathrm{source}\,f')$.

## The Whittaker functional on the induction at zero

8. Put $\Omega=\Omega_\theta(\theta 0)\circ\mathrm{source}\circ P$ on the
   induction of $\pi$ at zero. Let $u$ be upper unipotent. Then $P$ carries
   the action of $\theta\theta u=u$ to the action of $\theta u$
   (`PinnedPullback.equiv` is an equivalence from the composite with
   `glTwist`). Next, `source` intertwines, and $\theta u$ is upper
   unipotent with $\chi(\theta u)=\chi(u)$ (`upperTwist`,
   `entrywiseCharacter_upperTwist`). Hence $\Omega$ is a Whittaker
   functional. It is nonzero because `source` and $P$ are bijective and
   $\Omega_\theta(\theta 0)\ne0$ (`JacquetFamily.nonzero`). For a section
   $f$, steps 7 and 6 give

   $$
   \Omega(Wf)=\Omega_2(0)\bigl(\mathrm{source}(\mathrm{cast}(R_0(Pf)))\bigr)
   =\Omega_E\bigl(\mathrm{source}(R_0(Pf))\bigr)
   =\Omega_\theta(\theta 0)\bigl(\mathrm{source}(Pf)\bigr)=\Omega(f).
   $$

   On the left, $\Omega_E$ is evaluated at the permuted parameter of
   $\theta 0$. This is the equation required by `WhittakerAtZero`.

The proof needs only the bijectivity of `source` and of the pinned
pullback $P$. It does not use any property of the induced block map $I(e)$
beyond the identity of the left square.
