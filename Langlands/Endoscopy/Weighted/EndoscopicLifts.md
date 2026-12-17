# The parameter of an induced elliptic datum

Work in a common complex dual torus $T$ containing the centres, with the
semisimple Levi parameter written $s$ (the torus part in the twisted case).
Only the commutative group of points is used. In
`Langlands.Endoscopy.Weighted.LiftCoset` put
$A=Z(\widehat G)^{\widehat\theta,\Gamma}$ and
$B=Z(\widehat M)^{\widehat\theta,\Gamma}$ for `fixedG` and `fixedM`.
`Lift` is the subset of $T/A$ represented by $s z$ for $z\in B$.
`base` is the class of $s$. The inclusion $A\le B$ ensures that the coset
is stable under the translations being divided out. An isomorphism between
two induced groups does not itself identify the two parameters.

For `EndoscopicLifts` write $P=$ `M'` for the fixed dual centre of the
endoscopic Levi and $Q_t=$ `induced t` for the fixed dual centre of the
induced group at a lift $t$. These use the respective **endoscopic**
Galois actions. The function on the quotient requires that the centre be
independent of the representative. In the twisted application `M` and `G`
are the full dual centres $Z_M=Z(\widehat M)$ and $Z_G=Z(\widehat G)$.
`centerIndex Z P` is `Z.relIndex P`, which counts cosets in $P$ modulo
$Z\cap P$, with zero for infinite index. Thus `levi_elliptic` imposes
finiteness of the first index, and `inducedElliptic` takes precisely the
lifts with finite second index. On these lifts `coefficient` is

$$
 i(t)=\frac{[P:P\cap Z_M]}{[Q_t:Q_t\cap Z_G]}.
$$

For the algebraic centres over $\mathbb C$ this finiteness test expresses
ellipticity. A closed subgroup has finite index if it contains the identity
component, since the group of components is finite. Conversely a finite
union of disjoint closed cosets makes each coset open, so the identity
component is in the subgroup. This is the reason to test the index in the
**fixed** endoscopic centre. The construction accepts the centre subgroups
as inputs. It does not construct the induced embeddings, verify the
algebraic hypotheses on abstract groups or prove finiteness of the set of
elliptic parameters. Finite sums require that last fact separately.

For the ordinary formula one may take `G = fixedG` and `M = fixedM`
with identity twist. The inclusions $A\le Q_t$ and $B\le P$ in this
application give $[P:B]/[Q_t:A]$. With $s=1$, $P=B$ and $Q_1=A$,
`trivialLift` picks out the term of coefficient one. In general `base`
in `EndoscopicLifts` requires the ellipticity test at the chosen parameter.

## Sources

* J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
  `waldspurger-2009-twisted-weighted-fl`, SHA-256
  `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
  §§3.1–3.2 pp. 135–137 and §3.4 p. 138. These give the quotient,
  intersection indices, ellipticity and distinguished parameter.
* C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
  tordue*, vol. 1, `moeglin-waldspurger-2016-twisted-stabilization-1`,
  SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`,
  II.1.12 p. 229 and II.4.3(1) p. 304. Nonelliptic parameters have zero
  coefficient there and are omitted here.
* C. Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
  `halleck-dube-2611-26750-v1`, SHA-256
  `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`,
  Definition 14.18 p. 128, local convention p. 151, Definition 16.5 and
  (16.1.1) p. 152. The ordinary specialization uses Arthur's parameter
  set, without either the coarse or the fine refinement.
