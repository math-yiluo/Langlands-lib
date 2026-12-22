# Gluing locally orbital data: the local maps of Arthur's Proposition 3.1

Source: J. Arthur, *A stable trace formula III. Proof of the main
theorems*, §3, pp. 28–39: the statement of Proposition 3.1, its proof
(the expansions (3.4) and (3.7), the auxiliary function
\(c\varepsilon_M\) on pp. 32–33), and the singular values
(3.8)–(3.9) of Corollary 3.2.

This module isolates the linear-algebra and gluing step of that proof.
The step turns the local germ expansions of a difference of weighted
orbital integrals into one class of orbital integrals. The module proves
it for an abstract test space. The germ expansions, the bounded support
and the cuspidality are hypotheses or are not treated here; see
"Scope" below.

## Setting

`A : Tests` is the abstract space of orbital integrals from
`Langlands.Endoscopy.SimultaneousTransfer.Tests`. Its index set
`A.Index` plays the strongly \(G\)-regular elements \(\gamma_v\), its
quotient `A.Q` the space \(I(M_v,\zeta_v)\) (or \(SI\) in the stable
case), and `A.eval i` is evaluation at \(\gamma_v=i\). A map
`p : A.Index → Y` to a totally disconnected, locally compact Hausdorff
space `Y` sends a regular element to its semisimple class.
`OrbitalSpace A p` (from `Langlands.Endoscopy.Weighted.OrbitalSupport`)
presents `A.Q` as a quotient of Schwartz–Bruhat functions on a space
over `Y`. A function vanishing on the fibre over `p i` has zero value at
`i`.

Near a class `c : Y` the regular indices form the filter
`classFilter p c` (pull-back of the neighbourhood filter of `c`). From
`Langlands.Endoscopy.Weighted.OrbitalGerm`:

- `vanishing A L` is the space of classes whose regular values vanish
  eventually along `L`.
- `LocalTests A L` is the quotient by it, the germs of classes at `c`.
- `geometricAt A L` is its dual annihilator, the *local dual*: the
  distributions that only see germs. In Arthur's setting it is spanned by
  the orbital integrals at the elements \(\rho_v\in R_{c_v}(M_v,\zeta_v)\)
  (or the stable distributions in \(\Gamma_{c_v}\)).
- `IsGerm A L g` says that `g` maps into the local dual and that
  `g (A.eval i)` agrees with `A.eval i` on every class for `i` near
  `c`. This is the abstract Shalika germ expansion
  \(f(\gamma)=\sum_\rho g(\gamma,\rho)f(\rho)\).

## Results

**Cutting by clopen sets of classes.** `exists_orbitalCut`,
`orbitalCut` and `eval_orbitalCut` multiply a class by the
characteristic function of the inverse image of a clopen set `W ⊆ Y`.
The result is a linear map `A.Q →ₗ[ℂ] A.Q` with value
`if p i ∈ W then A.eval i x else 0` at `i`. It is built from
`Whittaker.BruhatCompatibleSupport.clopenCutoff` on a presenting
Schwartz–Bruhat function.

**Gluing (`glue`).** Let `φ : A.Index → ℂ` have support over a compact
set of classes and agree near every class with the values of some class.
Then `φ` is the family of values of exactly one class. This is the
"finite partition of unity" of p. 33. The proof applies
`glueEvaluations` from `Langlands.Endoscopy.SimultaneousTransfer.SourcePatching`
with the cutoffs above. Uniqueness comes from `orbitalQuotient`: a class
is determined by its regular values.

**Local representatives.** `germAt hg i` is the element `g (A.eval i)`
of the local dual. `geometricAt_apply_eq` says that a local dual element
takes equal values on two classes with the same germ. Suppose
`LocalTests A L` is finite-dimensional, which holds by Shalika germ
theory in the application. `exists_localRepresentative` then shows that
every linear form `δ` on the local dual is evaluation at some class
`e`, and that `A.eval i e = δ (germAt hg i)` for `i` near `c`. This is
the step "since \(g^M_M(\gamma_v,\rho_v)\) is an ordinary Shalika
germ, the right hand side of (3.4) represents an invariant orbital
integral" (p. 31). The proof uses the duality `A.Q ⧸ W ≃ (dual of the
local dual)` (`Submodule.dualQuotEquivDualAnnihilator` and
`Module.evalEquiv` in finite dimension).

**The construction (`epsilon_construction`).** Fix a domain `H`, the
space \(\mathcal H(G_v,\zeta_v)^0\) or \(\mathcal H^{\rm uns}(G_v,\zeta_v)^0\)
in the application, and linear maps `Φ κ : H →ₗ[ℂ] (A.Index → ℂ)`:

- `Φ f i` is the regular difference, \(I^{\mathcal E}_M(\gamma_v,f_v)-I_M(\gamma_v,f_v)\)
  for (3.1). For (3.2) and (3.2′) it is the stable distribution
  \(S^G_M(\gamma_v,f_v)\) or \(S^G_M(M'_v,\delta'_v,f_v)\).
- `κ f i` is the regular value of the almost compact correction,
  \(c^{\mathcal E}_M(f_v,\gamma_v)-c_M(f_v,\gamma_v)\) on p. 32.

Assume:

- `hfin`: the local tests at every class are finite-dimensional, with
  germ maps `g c` satisfying `IsGerm`.
- `expansion`: for every class `c` there is a linear form
  `δ c f` on the local dual at `c` (the singular difference) with
  `Φ f i = δ c f (germAt (hg c) i)` for `i` near `c`. This is the
  germ expansion (3.4), and (3.7) in the stable case. Arthur derives it
  from the comparison of germs in [A11].
- `compact`: near every class, `κ f` agrees with the values of a class.
  For a function in \(I_{ac}(M_v,\zeta_v)\) this holds because a
  neighbourhood of a class lies over finitely many fibres of the height
  map \(H_{M_v}\), and cutting a function in \(\mathcal H_{ac}\) to them
  gives a compactly supported function.
- `bounded`: `Φ f + κ f`, the auxiliary function
  \(c\varepsilon_M(f_v,\gamma_v)\), is supported over a compact set of
  classes. Arthur deduces this from [A1, Lemma 4.4] and its endoscopic
  analogue in [A12].

The theorem then gives two conclusions:

1. There is a unique linear map `cε : H →ₗ[ℂ] A.Q` with
   `A.eval i (cε f) = Φ f i + κ f i`. This is
   \(c\varepsilon_M(f_v)\) of p. 33. Arthur's
   \(\varepsilon_M(f_v)=c\varepsilon_M(f_v)-(c^{\mathcal E}_M(f_v)-c_M(f_v))\)
   in \(I_{ac}\) then has regular values `Φ f`, which is (3.1) at
   regular elements.
2. Let a class `e` agree with `Φ f` near `c`. Then every element `τ` of
   the local dual at `c` has `τ.1 e = δ c f τ`. So the singular values of
   \(\varepsilon_M(f_v)\) near `c` are the singular differences. This is
   the consequence of the linear independence of the germs on p. 33, and
   the form of (3.1) at singular elements used in (3.8)–(3.9).

**Coordinates (`apply_germAt_eq_sum`).** For a finite basis `b` of the
local dual (the bases \(R_{c_v}\) or \(\Gamma_{c_v}\)),
`δ (germAt hg i) = ∑ k, shalikaCoord b hg i k * δ (b k)`. Here
`Ordinary.Local.shalikaCoord` is the germ \(g(\gamma_v,\rho_v)\) and
`δ (b k)` is the singular difference at the basis element \(\rho_v\).
This turns `expansion` into the literal form of (3.4) and (3.7).

## Scope

This module does not prove the germ expansions (3.4) and (3.7), the
local finiteness of germs, the bounded support of
\(c\varepsilon_M\), or that \(c^{\mathcal E}_M-c_M\) is almost compact.
They enter as the hypotheses above. It does not treat cuspidality of
\(\varepsilon_M\). Cuspidality is the vanishing of `Φ f` and of the
singular differences at induced arguments, which Arthur derives from
descent and the induction hypotheses. Its conclusions concern one place
\(v\). The global products (3.10)–(3.12′) are formed in
`Langlands.Stabilization.Geometric.EpsilonProducts`.
