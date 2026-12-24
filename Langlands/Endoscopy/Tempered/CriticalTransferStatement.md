# The proper Levi parameter and the transferred joint fibre of a critical row

Let $s$ be the inducing GL sum of a critical row, $r$ its residual sum and $\phi$ its assembled global parameter. Fix a simple datum in the Hecke system for the ambient degree. Write $D$ for the ambient parameter coordinates and $T$ for the transfer belonging to that datum.

`CriticalTransferStatement` gives `Separated` for its ordinary Hecke data at every place. It also gives `LeviBlocks` at $(D.t(\phi),D.c(\phi))$ for the pair $(s,r)$. In particular $s$ has positive degree, $2\deg s+\deg r=N$, and $r$ is self-dual. The statement allows an empty residual sum.

Assume that the ambient standard summands separate Frobenius classes almost everywhere. For any level $S$ and compatible source family $b$, transfer of its class is $D.c(\phi)$ exactly when `CriticalRow.BlockMatch` holds. At almost all places $v$ outside $S$ and the transfer exceptions, this asks for a single element of the endoscopic subgroup above Frobenius. Its auxiliary image represents $b_v$. For every $w$ above $v$, take the inertia-degree power of its ambient matrix and the standard summand indexed by $w$. The characteristic polynomial there must be

$$D.\mathrm{poly}(s,w)\,D.\mathrm{poly}(s^\vee,w)\,D.\mathrm{poly}(r,w).$$

At a level containing the required bad places, membership in the transferred `HeckeJoint.fibre` is equivalent to this test on the family of the joint label and the radius test on the union of the three shifted coordinate multisets. The radius uses one split-centre projection for the whole sum. The result characterizes the fibre without asserting that a particular local or global lift occurs in it.

## Mathematical origin

This is a derived consequence of `WeakAssembly`, `CriticalDegree`, the definitions in `HeckeBlocks` and `HeckeJoint`, and the graph of `HeckeTransfer.transfer`. The two series motivate the same use of the inducing and residual sums in the restricted comparison.

* J. Arthur, *The Endoscopic Classification of Representations*, §6.4 pp. 330–332, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, §7.4 pp. 201–204, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
