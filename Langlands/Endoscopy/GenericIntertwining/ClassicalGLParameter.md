# The L-parameter of a representation of a general linear block

## Source

- J. Arthur, *The endoscopic classification of representations: orthogonal and
  symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, p. 80 (PDF p. 96).
  The decompositions (2.3.4) `M = GL(N'_1) × ⋯ × GL(N'_{r'}) × G_-` and
  `φ = φ'_1 ⊕ ⋯ ⊕ φ'_{r'} ⊕ φ_-` are parallel. A representation of `M` belongs to the
  L-packet of `φ`; on the general linear factors this is the local Langlands
  correspondence for `GL(N)`. That makes the normalizing factor `r_{P'|P}(π_λ)` of
  (2.3.5) the factor `r_{P'|P}(φ_λ)` of (2.3.3).

## Definition

`IsGLParameterOf F c n ι φ τ : Prop`, for

- a p-adic field `F` and `c : Correspondence.FullMap F`, a map from the Weil–Deligne
  classes `WeilDeligneClass F n` of every positive rank `n` to the classes
  `AutomorphicClass F n` of irreducible admissible representations of `GL_n(F)`,
- `n : ℕ+`, a group `W'` with a topology, a homomorphism
  `ι : localWeilGroup F →* W'` and an L-parameter
  `φ : LRep .nonarchimedean W' n` (module `Langlands.Endoscopy.Parameter.LocalGL`),
- a representation `τ : Representation ℂ (GL (Fin n) F.Carrier) V`.

It asserts that there is an L-parameter `φ'` of the local Weil group of `F` with
`φ'(w, x) = φ(ι w, x)` for all `w ∈ W_F` and `x ∈ SL₂(ℂ)`, and an irreducible admissible
representation `A` of `GL_n(F)` (`Correspondence.AutomorphicObject F n`) such that

- the class of `A` is `GLNormalization.onLClasses F c n (lClassOf φ')`, the value of `c` at
  the Weil–Deligne class `localWDClass F n` of the L-class of `φ'` (module
  `Langlands.Endoscopy.LClassNormalization`), and
- `A` is isomorphic to `τ` (`Representation.Equiv`).

The topology on `GL_n(F)` used for `A` is `F.canonicalGeneralLinearTopology n`, as in the
module `Langlands.Correspondence.AutomorphicRelations`.

## Notes

- The predicate does not ask for `c` to be the local Langlands correspondence. A statement
  that uses it adds `Correspondence.IsFullCorrespondence F c` as a separate hypothesis.
- The homomorphism `ι` lets the parameter `φ` live on a different model of the Weil group.
  For instance `ι = baseWeilEquiv F` (module
  `Langlands.Correspondence.BaseReciprocityCoherence`) maps `localWeilGroup F` onto the
  Weil subgroup `weilSubgroup F (baseExtension F)` of the common closure. The Weil–Deligne
  pairs `LocalFactor.CommonClosureWeilDeligne.Pair F E` are defined on the Weil subgroups
  `weilSubgroup F E`, and the module `Langlands.Endoscopy.Classical.ReflectionMixed` forms
  its parameters over `weilSubgroup F (baseExtension F)`. The predicate only means what is intended when `ι` is the canonical
  identification: an arbitrary `ι` would attach `τ` to an unrelated parameter.
- For the general linear blocks `GL_n(E)` of a unitary group over `F`, apply the predicate
  to the p-adic field `E`, a map `c` for `E`, and a homomorphism from `localWeilGroup E` to
  the model of `W_E` that carries `φ`. For an intermediate extension, the Library's
  canonical identification is `intermediateWeilEquiv` (module
  `Langlands.Weil.Local.IntermediateWeil`).
- The condition on `φ'` determines it: `φ'` is the pullback `φ ∘ (ι × id)`. The predicate
  asks for `φ'` instead of forming the pullback, so that no proof is needed that the
  pullback is again an L-parameter.
