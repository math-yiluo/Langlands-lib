# Invariant functions on the twisted Cartan

`Langlands.Ngo.toralTwistInvariants` proves
[`ToralTwistInvariantsStatement`](ToralTwistInvariants.md). For a toral
twist `A` and twisted Weyl action `W`, write $\pi_T$ for the pullback of
`A.cover` along $T\to S$. Pullback of functions gives a bijection

$$
\Gamma(\mathfrak c_T,\mathcal O) \longrightarrow
\{x\in\Gamma(\mathfrak t_T,\mathcal O)\mid
  \operatorname{act}_T^*x=\operatorname{pr}_{2,T}^*x\}.
$$

The equation holds on the full product of the group scheme with the
Cartan over $T$. Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de
Lie*, Publ. Math. IHÉS **111** (2010), §1.3.3, printed p. 11, describes the
twisted quotient in the sense of invariants. The statement here quantifies
over every further base change and takes the twist and its Weyl action as
given. It retains the good characteristic and root datum hypotheses of
the statement. The argument uses finiteness of the Weyl group and flatness
over the field, so it needs no averaging by the group order.

## Split coordinates

Put $B_k=\texttt{toralAlgebra}\ k\ X$ and $C_k=B_k^W$. For any $k$-algebra
$R$, [`toralScalarExtension`](ToralScalarExtensionProof.md) gives
isomorphisms $R\otimes_k B_k\simeq B_R$ and $R\otimes_k C_k\simeq C_R$.
`fixedTensor` checks on pure tensors that the first intertwines all Weyl
operators and that the two isomorphisms commute with the inclusions. Thus a
fixed tensor maps to an element of $C_R$, which has a unique preimage in
$R\otimes_k C_k$.

`coords_map` uses `HopfMorphismBaseChange.tensorSpecIso_naturality` and
naturality of `Scheme.ΓSpecIso` to identify pullback of functions for each
base-changed affine morphism with its tensor map. In `splitAffine` the
translation by $w^{-1}$ induces `toralAction k P w` on functions because
`toralSpaceTransport_hom` uses the inverse before taking spectra.
`Over.pullbackComp` transfers the calculation to the iterated pullback
along $\operatorname{Spec} R\to S\to\operatorname{Spec} k$.

## From a frame to an arbitrary test

Given a frame, `evalInvariant` uses the slice adjunction to evaluate the
equalizer equation at any pair of group and Cartan points. In `fixedChart`
the test is the split Cartan over the domain of the frame. The points are
a constant Weyl element and the image of the universal point under the
chart. `W.action_chart` and `TwistedSpace.chartIso_apply` give the split
fixed equations. The chart square for `A.cover_chart` then transfers the
unique preimage from split coordinates. In the other direction,
`W.cover_mem_invariants` already supplies the equation for the entire
group. Its input [`W.invariant`](ToralTwistWeyl.md) uses the coproduct
of constant group components, so the argument includes disconnected tests.

For each $S$-scheme $B$, `functionsSheaf` shows that
$U\mapsto\Gamma(B\times_S U,\mathcal O)$ is a sheaf on the big étale site
of $S$. Global functions are represented by the affine line over the
integers. The functor sending $U$ to the underlying scheme of $B\times_S U$
is continuous by pullback symmetry and the continuity of base change and
forgetting the structure map. `pullFunctions` verifies naturality by
checking the two pullback projections.

Pulling back a frame cover and refining by affine opens gives `framedCover`.
The lemma `descend` first proves injectivity on every test by local
uniqueness and separatedness. For a function in the equalizer, the local
preimages now agree on every test over an overlap by injectivity there.
They glue to a function on the quotient. Separatedness on the Cartan
identifies its pullback with the given function. This proves existence and
uniqueness without a global frame.

The published PDF is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
