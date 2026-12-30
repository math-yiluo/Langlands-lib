# Reduction of the regular κ-expansion to three inputs

This module proves

`regularExpansion_of_inputs : RegularInnerFormStatement → RegularFibreCountStatement → GlobalObstructionStatement → RegularExpansionStatement`.

The three hypotheses are the statements of [RegularInnerForm](RegularInnerForm.md), [RegularFibreCount](RegularFibreCount.md) and [GlobalObstruction](GlobalObstruction.md). The conclusion is [`RegularExpansionStatement`](RegularExpansion.md), the unstarred strongly regular analogue of Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), (9.6.1)–(9.6.5), pp. 394–395. The two torus dualities `GlobalTorusTateNakayamaStatement` and `TorusShaDualityStatement` are hypotheses of `RegularExpansionStatement` itself and are passed to the global obstruction and fibre count statements. The proof also uses [`regularOrbitFiniteness`](RegularOrbitFinitenessProof.md) and [`adelicRegrouping`](AdelicRegroupingProof.md).

## Notation

Fix a `RegularSetting` $S$ with quasi-split inner form $J$, a `RegularOrbitalData` $m$ and a continuous compactly supported $f$ on $G(\mathbb A_F)$. For a strong class $z$ of $J$ write $T_z$ for the torus of its reference representative, $\mathfrak K_z$ for `kottwitzGroup z.rep.a`, $d_z$ for the order of the dual cokernel `S.Cokernel z` and $n_z$ for the order of $\mathfrak K_z$. Write $\tau_1(G)$ for `groupTau S.a` and $\tau_1(T_z)$ for the factor `Coefficient.tauOne (torusAction z.rep.a) _` appearing in `RegularOrbitalData.normalized`.

## The obstruction character

For each $z$, the regularity part of `RegularInnerFormStatement` says that `S.datum z` is regular elliptic. `GlobalObstructionStatement` then gives, for every adelic class $a$ above $z$, a unique character satisfying `HasObstruction a`. `RegularSetting.obs` chooses a character by `Classical.epsilon` from this predicate, so the existence part shows that the chosen character satisfies it (the first conjunct of the conclusion). The same statement shows that this character is trivial exactly when $a$ lies in the image of `localize`.

## Finite fibres and the centralizer count

`finite_fibre` proves that every localization fibre `S.Fibre z a` is finite. An empty fibre is finite. If the fibre contains $c$, choose a rational representative $x$ of $c$. The transport part of `RegularInnerFormStatement` gives a `StrongRepresentative` $r$ with element $x$. The fibre count statement, applied to $a$ and $r$, makes the fibre finite.

`centralizerCount` proves `CentralizerCount` for the geometric class of $z$ with scalars $1$ and $d_z/n_z$ and with $k=n_z$. At a rational point $x$ of the geometric class, the inner form statement again gives a strong representative $r$ with element $x$. Its torus represents the centralizer of $x$ (`r.centralizer`), and is smooth and geometrically connected because it is a maximal torus. The fibre count statement, applied to the localization of the class of $x$, gives an equivalence of that fibre with the relative Hasse kernel of the torus and the order $d_z$ of the fibre. So the kernel is finite of order $d_z$, and $1\cdot d_z=(d_z/n_z)\,n_z$.

## Finite support

In `orbit_support`, a nonzero orbital integral `orbitalValue` at a point $x$ forces some conjugate of $x$ into the support of $f$ (`SL2.NormalizationProof.exists_conj_mem_support`). By `regularOrbitFiniteness`, only finitely many pairs $(z,a)$ of a strong class and an adelic class meet the compact topological support of $f$. This finite set contains every pair with nonzero `RegularOrbitalData.orbital`. It also contains the localization of every pair $(z,c)$ with nonzero `rationalValue`, by the same argument applied to the diagonal point of $c$.

`finite_support` deduces the two finiteness assertions of the statement. The rational pairs map into the finite set above by localization, with finite fibres by `finite_fibre`. The triples $((z,\kappa),a)$ with nonzero `weighted` map into the finite set of pairs $(z,a)$ with nonzero orbital integral by forgetting $\kappa$, and these fibres are finite because $\mathfrak K_z$ is finite (by the fibre count statement).

## The classwise identity

`class_expansion` fixes $z$. The integrability part of `regularOrbitFiniteness` gives integrability of the orbital functions. `adelicRegrouping` is applied with the chosen obstruction characters, the sign $e=1$ and the count of `centralizerCount`. Its last conjunct reads
$$1\cdot\sum_c R(c)=\frac{d_z}{n_z}\sum_a\sum_{\kappa\in\mathfrak K_z}\langle\operatorname{obs}(a),\kappa\rangle\,O_a,$$
with $R(c)$ the orbital integral at the diagonal point of $c$ and $O_a$ the orbital integral at the chosen adelic representative. The ratio identity of `RegularFibreCountStatement` replaces $d_z/n_z$ by $\tau_1(G)/\tau_1(T_z)$. `scale_regrouped` multiplies both sides by the covolume $v_{T_z}$ of `m.dt z`, exchanges the finite sum over $\kappa$ with the finitely supported sum over $a$ (`finsum_sum_comm`) and moves $v_{T_z}/\tau_1(T_z)$ inside. The result is
$$\sum_c v_{T_z}R(c)=\tau_1(G)\sum_{\kappa}\sum_a\langle\operatorname{obs}(a),\kappa\rangle\,\frac{v_{T_z}O_a}{\tau_1(T_z)},$$
which is the classwise identity in terms of `rationalValue`, `normalized` and `kappaOrbital`.

## The global identity

The support of `kappaOrbital` lies in the image under the first projection of the finite support of `weighted`, so it is finite. `finsum_sigma_of_finite` writes a finitely supported sum over a dependent pair type as an iterated sum (through `Summable.tsum_sigma`). Hence $\sum_p O^\kappa_p=\sum_z\sum_\kappa O^\kappa_{(z,\kappa)}$. Summing the classwise identities over $z$ gives `regularTerm` $=\tau_1(G)\sum_pO^\kappa_p$.
