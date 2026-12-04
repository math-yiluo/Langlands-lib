# Moy–Prasad groups of the fixed-point group of a finite cyclic group

`fixedPointMoyPrasad` proves `FixedPointMoyPrasadStatement`, the Library form of
Kaletha–Prasad, Proposition 12.8.5 (printed pp. 462–463), with the hypotheses as
corrected in the authors' Corrections and additions (PDF p. 48).

The proof is one application of `fixedPointMoyPrasad_of_prerequisites`, which
proves `FixedPointMoyPrasadAssemblyStatement`: the two statements

* `DepthMoyPrasadProductStatement`, the set product
  \(G(K)_{x,f}=U^-_{x,f}\,T(K)_{f(0)}\,U^+_{x,f}\) for a concave function with
  \(f(0)>0\), where the signs come from a generic cocharacter of the maximal
  split torus (Kaletha–Prasad, Proposition 7.3.12(3)–(5) and Lemma 7.3.16,
  printed pp. 250–252, PDF pp. 281–283); and
* `UnramifiedConcaveModelExistenceStatement`, the existence of an affine, flat,
  finite-type and smooth model over \(\mathcal O_K\) whose integral points are
  \(G(K)_{x,f}\), for a concave function that is finite on the relative roots
  and at zero (Kaletha–Prasad, Theorem 8.5.2, printed p. 311, PDF p. 342),

together imply `FixedPointMoyPrasadStatement`. The two premises are discharged by the
Library theorems `depthMoyPrasadProduct` (module
`Langlands.Geometry.Building.KPConcaveMoyPrasadProductProof`) and
`unramifiedConcaveModelExistence` (module
`Langlands.Geometry.Building.KPConcaveMoyPrasadModelExistenceProof`).

`Langlands/Geometry/Building/TameDescent/FixedPointMoyPrasadAssembly.md` describes
the assembly. Write `V = H(K)_{a(x),F_f}` and `Y = h V h⁻¹`. For the
supplied fixed-point embedding, the assembly compares the lower Moy–Prasad
group with the preimage of `Y` in both directions. Its stability step first
shows that `V` is stable under `Int(h)⁻¹ ∘ θ(t) ∘ Int(h)` for every `t ∈ Θ`,
then transports this to stability of `Y` under `θ(t)`. Together these give
`MaximalUnramified.IsFixedPointDescent`. At finite depths the assembly
derives `MaximalUnramified.HasFixedPointModel` from the model existence
premise.
