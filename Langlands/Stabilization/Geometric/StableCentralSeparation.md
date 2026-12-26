# Stable class functions separating central translates of the unipotent set

`StableCentralSeparationStatement` is the version of
`CentralClassSeparationStatement` (in `CentralClassSeparation.lean`) for all the
components of a multiple group at once. It asks for one function on the tagged
rational points of every component that is invariant under geometric conjugacy
across components. This file states the lemma and does not prove it.

## Origin

James Arthur, *A stable trace formula III. Proof of the main theorems*,
Ann. of Math. 158 (2003), §2, p. 16, defines the quotient
\[
  Z(\bar G)_{S,\mathfrak o}=Z(G)_{S,\mathfrak o}Z_S/Z_S
\]
with \(V=S\). Here \(Z(G)_{S,\mathfrak o}\) consists of the rational central
elements bounded outside \(S\). For each class \(z\) choose a representative
\(\tilde z\) in this subgroup. In §9, p. 130, after reduction to unipotent
elements, Arthur uses the linear independence on admissible functions of
\[
  \dot f_S \longmapsto \dot f_{S,G}(\tilde z\dot\alpha_S),\qquad
  z\in Z(\bar G)_{S,\mathfrak o},\quad
  \dot\alpha_S\in\Gamma^{\mathcal E}_{\mathrm{unip}}(G,S,\zeta).
\]
Changing the representative multiplies the form by a nonzero scalar by
central equivariance. Its support lies in \(Z_S\tilde z\mathcal U\), where
\(\mathcal U\) is the unipotent set. To isolate one of two distinct classes,
one can multiply a test function by a cutoff taking value one on one such
set and zero on the other.

For a multiple group the test functions live on the disjoint union of the rational
points of all components, and the stable forms do not distinguish geometrically
conjugate points in different components. A cutoff that keeps stable nullity must
therefore be invariant under geometric conjugacy across components, which is
defined through the frame isomorphisms (`MultipleGroup.GeometricallyConjugate`,
in `OrbitalClasses.lean`). This lemma supplies such a function at one place. The
module `UnipotentLocalization.lean` uses cutoffs of this kind.

## Statement

Let \(K\) be a topological field of characteristic zero with continuous ring
operations. Let \(M\) be a multiple group over \(K\) with centre \(C\) (`Centre`),
let \(T\) be a common central torus (`CentralTorus`) and let \(i\) be a component
index. Let \(z,y\) be rational points of the centre whose images in \(M_i(K)\)
satisfy \(y\notin T(K)\,z\). This is the hypothesis
`∀ t, C.onPoints i y ≠ rationalPoints.map (T.embed i) t * C.onPoints i z`.

The conclusion gives a function \(\varphi\) on `M.points`, the pairs \((k,x)\)
with \(x\in M_k(K)\), such that:

1. \(\varphi(i,z)\ne\varphi(i,y)\), with \(z,y\) taken in \(M_i(K)\);
2. \(\varphi(k,x)=\varphi(k',x')\) whenever \(x\in M_k(K)\) is geometrically
   conjugate to \(t\,x'\) for some rational point \(t\) of \(T\). Here \(t\) acts
   on \(M_{k'}\) through the embedding of \(T\), and the components \(k\) and
   \(k'\) may differ;
3. \(\varphi(k,cu)=\varphi(k,c)\) for every component \(k\), every rational point
   \(c\) of the centre (embedded in \(M_k\)) and every unipotent \(u\in M_k(K)\)
   (`Component.Unipotent`). So \(\varphi\) is constant on each central translate
   \(c\,\mathcal U\);
4. for each \(k\), \(x\mapsto\varphi(k,x)\) is continuous for
   `Component.pointTopology`.

## Why it holds

Fix a frame \(\psi\) of \(M\). It consists of isomorphisms
\(\psi_{ik}\colon M_k\to M_i\) over \(\bar K\) whose Galois conjugates differ from
them by inner automorphisms (`Frame.inner`). Let \(\sigma\) be a faithful
representation of \(M_i/T\) over \(K\), composed with the projection from \(M_i\).
As in `CentralClassSeparationStatement`, \(D=\sigma(z)-\sigma(y)\) is a nonzero
semisimple matrix. So \(\operatorname{tr}(D^{m+1})\ne0\) for some \(m\), and
\(B=D^m\) commutes with \(\sigma(M_i(\bar K))\). Put
\[
  \varphi(k,x)=\operatorname{tr}\bigl(B\,\sigma(\psi_{ik}(x))\bigr).
\]
The value lies in \(K\): a Galois conjugate of \(\psi_{ik}(x)\) is conjugate to
\(\psi_{ik}(x)\), \(B\) and \(\sigma\) are defined over \(K\), and \(B\) commutes
with \(\sigma(M_i(\bar K))\). The same invariance under conjugation, together with
\(\psi_{ik}\circ\psi_{kk'}=\psi_{ik'}\) (`Frame.comp`), gives property 2. The torus
needs one more fact: \(\sigma\) is trivial on \(T\), and the frame maps the
embedding of \(T\) to itself (`CentralTorus.compatible`). The frame also maps the
centre to itself (`Centre.compatible`) and unipotent elements to unipotent elements.
So property 3 reduces to the nilpotence of \(B\sigma(c)(\sigma(u)-1)\), as in the
one-component lemma. Finally, \(\varphi(k,\cdot)\) is a Galois-invariant regular
function on \(M_k\), hence defined over \(K\), and so it is continuous in the point
topology. Property 1 holds by the choice of \(m\), since \(\psi_{ii}\) is the
identity.

## Lean conventions

The hypothesis is the same as in `CentralClassSeparationStatement`. Continuity is
stated with the point topology of each component installed by `letI`, so the
statement adds no instance on `(M.component k).points`. Geometric conjugacy is
`MultipleGroup.GeometricallyConjugate` with the implicit component indices of the
two points, and the torus factor multiplies the second point on the left, as in
`GlobalCentralTorus.StableClopen` (in `UnipotentLocalization.lean`).
