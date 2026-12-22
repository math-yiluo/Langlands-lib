# Finite-level coefficients for the transfer of a semi-finite representation

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
volume II, X.5.7, pp. 1215–1216, use the endoscopic basis at a finite set
of places to transfer the summands at individual pairs of labels. These
auxiliary definitions separate the local inputs from the assembly of the
adelic representation. The source spectrum $S'$ is on the group $J$ of the
auxiliary datum and $S$ is on the original twisted space.

For each level $V$, `TransferRows.coeff` gives the coefficient of a target
constituent $i$ in the proposed local transfer of the source part at
$(\nu',c'^V)$. The labels use `InfinitesimalRestriction` and `HeckeTransfer`
as in `AdelicLabelTransfer`. The function `dest` records the target of the
infinitesimal character. Its value away from the active rows is immaterial.
The set `column V j` bounds the constituents arising from the source
constituent $j$ after local changes of basis. The data alone impose no
trace identity.

`row` sums the coefficients over $c'^V$ for fixed $\nu'$. `Coherent` is the
compatibility of these sums for $V\subseteq W$ on indices unramified outside
$V$. `block` uses one admissible level for each index, with zero at an
index unramified at no admissible level. `total` sums the resulting blocks
over $\nu'$. These definitions use Lean's totalized sums. To study finiteness,
`incidence` records all pairs of source labels together with a contributing
target index in a specified set, at a prescribed target infinitesimal character.

## Local hypotheses

`Controls` concerns coefficients for a particular source combination $a$.
It asks for the following inputs.

* The target lower bound on places contains the source bound. Each local
  column is finite. Every nonzero coefficient comes from a nonzero source
  part, with both labels transferred and a target spherical fixed vector.
* Infinitesimal transfer preserves Hermitian characters, takes sets bounded
  in real size to sets bounded in real size, and has bounded preimages for
  imaginary size.
* Infinite test types can be controlled by fixed source infinite test types.
  At each level one can also bound the source infinite types and compact
  open level for a target infinite type and compact open level. For target
  displayed types, one may choose source bounds of this kind together with
  source displayed types and a contributing column. In each case the bound
  is uniform in the spectral labels. The source witnesses can vary with
  the nonzero coefficient.

These are explicit local spectral transfer and parameter hypotheses from
the endoscopy side of the argument. The type requirements specify the
control used in X.5.7 on p. 1216, which refers to the first lemma of
[XI] §6. Coherence expresses the compatibility needed when applying the
spherical fundamental lemma at additional places. The definitions do not
prove these inputs or postulate semi-finiteness of the output.
