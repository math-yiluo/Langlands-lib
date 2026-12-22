# Matrix realizations retaining the block character

For a local geometric Weil–Deligne pair $D$ over $K$,
`BlockLift.Model K D n f` records a matrix L-representation of dimension
$n$, an equivalence of its pair with $D$, and equality of its trace with
$f$ on all of $W_K\times\mathrm{SL}_2(\mathbb C)$. This is a derived
construction for computing ordinary GL labels in the mixed comparison
of AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, Corollary 4.5.3 and §7.6.

For a continuous irreducible Weil representation $A$ and $d>0$,
`BlockLift.special` supplies such a model of the **uncentered** block
$A\otimes\mathrm{Sp}(d)$. With the geometric norm $\nu_G$, its character is

$$
 (w,b)\longmapsto
 \operatorname{tr} A(w)\,\sqrt{\nu_G(w)}^{\,d-1}
 \operatorname{tr}\bigl(\operatorname{Sym}^{d-1}(b)\bigr).
$$

The coordinate argument extends `DeligneExtension.exists_preimage` by
starting with a specified action on the pair that realizes its graph and
upper-root derivative. Open inertia kernel gives continuity on the Weil
factor. Transport by a basis gives the desired matrix parameter. The
coefficient derivatives identify its monodromy, while invariance of trace
under linear conjugation preserves the specified character.

As in `DeligneExtension.realizes_block`, the action is the tensor product
of $A$ and `specialLift`. Its semisimplicity follows by the tensor product
lemma, its graph by `specialLift_graph`, and the derivative follows on
pure tensors from `specialAction_coeff` and then by addition. The divided
basis conjugates `specialAction` to `GlobalGL.arthurHom`. Taking the
trace of the tensor product proves the displayed formula, including the
half-norm shift.
