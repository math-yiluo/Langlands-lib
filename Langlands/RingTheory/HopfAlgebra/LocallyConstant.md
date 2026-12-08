# The Hopf algebra of locally constant functions on a profinite group

The module `Langlands.RingTheory.HopfAlgebra.LocallyConstant` makes the algebra
`LocallyConstant Γ R` of locally constant functions \(\Gamma \to R\) on a compact totally
disconnected topological group \(\Gamma\), with values in a commutative ring \(R\) and the
pointwise ring structure, a commutative Hopf \(R\)-algebra with

- comultiplication \(\Delta f = \bigl((\gamma_1, \gamma_2) \mapsto f(\gamma_1 \gamma_2)\bigr)\),
  read through the identification of \(\mathcal{O}(\Gamma) \otimes_R \mathcal{O}(\Gamma)\) with
  locally constant functions on \(\Gamma \times \Gamma\);
- counit \(\varepsilon(f) = f(1)\);
- antipode \(S(f) = f \circ \mathrm{inv}\), that is \(S(f)(\gamma) = f(\gamma^{-1})\).

The structure is obtained as a special case of the central double twist over a profinite group
(`Langlands.RingTheory.Coalgebra.ProfiniteDoubleTwist`).

## Conventions

\(R\) is a commutative ring (`[CommRing R]`). \(\Gamma\) is a group with a topology
(`[Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]`); from `instHopfAlgebra` on it is also
compact and totally disconnected (`[CompactSpace Γ] [TotallyDisconnectedSpace Γ]`), that is,
profinite. `Unit` is the one-element group. The declarations of the first section are in the
namespace `Langlands.RingTheory.GroupAlgebraComodule`, the others in
`Langlands.RingTheory.LocallyConstantHopf`.

## Declarations

In `Langlands.RingTheory.GroupAlgebraComodule`:

- `DoubleTwistDatum.trivial R M E : DoubleTwistDatum R M E`, for a commutative monoid \(M\) and a
  group \(E\): the twisting data with \(\sigma_m(e_1, e_2) = 1\) and \(\tau_e(a, b) = 1\) for all
  arguments.
- `isCentral_unitBialgHom R M`: the unit \(R \to R[M]\) (`Bialgebra.unitBialgHom`) is central
  (`IsCentral`), as a bialgebra homomorphism from the Hopf algebra \(R\).

In `Langlands.RingTheory.LocallyConstantHopf`:

- `isOpen_ker_one Γ`: the trivial homomorphism \(\Gamma \to \mathrm{Unit}\) has open kernel.
- `TrivialTwist R Γ` (an abbreviation): the double twist `ProfiniteDoubleTwist` of the Hopf
  algebra \(R\), graded by the trivial group through `Bialgebra.unitBialgHom R R[Unit]`, with the
  trivial data `DoubleTwistDatum.trivial R Unit Unit` and the trivial homomorphism
  \(\Gamma \to \mathrm{Unit}\). Its underlying type is `LocallyConstant Γ R`.
- `toPointwise R Γ : TrivialTwist R Γ →ₐ[R] LocallyConstant Γ R`: the identity on underlying
  functions, as an \(R\)-algebra homomorphism to the pointwise algebra (`toPointwise_apply`).
- `counit R Γ = LocallyConstant.evalₗ R 1` (\(f \mapsto f(1)\)), `antipode R Γ` (composition
  with the inversion, `LocallyConstant.comapₗ`), and `comul R Γ`: the comultiplication of
  `TrivialTwist R Γ` transported along `toPointwise` and the linear equivalence
  `ProfiniteDoubleTwist.toLocallyConstant`.
- `isHopfExhaustion R Γ`: these three maps with the one-member family `toPointwise R Γ` satisfy
  `HopfAlgebra.IsHopfExhaustion` (`Langlands.RingTheory.HopfAlgebra.Exhaustion`).
- `instHopfAlgebra : HopfAlgebra R (LocallyConstant Γ R)` is a global instance, defined as
  `HopfAlgebra.hopfAlgebraOfExhaustion (isHopfExhaustion R Γ)`.
- `comul_eq`: `Coalgebra.comul` is `comul R Γ`; `counit_apply`: \(\varepsilon(f) = f(1)\);
  `antipode_apply`: \(S(f) = f \circ \mathrm{inv}\) (`f.comap`) and `antipode_apply_apply`:
  \(S(f)(\gamma) = f(\gamma^{-1})\). All by `rfl`.
- `tensorProd R : LocallyConstant Γ R ⊗[R] LocallyConstant Γ R →ₗ[R] LocallyConstant (Γ × Γ) R`
  (for any topological space \(\Gamma\)), with `tensorProd_tmul`:
  \((f \otimes g)(\gamma_1, \gamma_2) = f(\gamma_1) g(\gamma_2)\).
- `tensorProd_injective R Γ`: `tensorProd` is injective.
- `tensorProd_comul f`: `tensorProd R (Coalgebra.comul f)` is the function
  \((\gamma_1, \gamma_2) \mapsto f(\gamma_1 \gamma_2)\) (`f.comap` of the multiplication), and
  `tensorProd_comul_apply` is its value at a pair. Together with `tensorProd_injective`, this
  determines \(\Delta f\).
- Auxiliary lemmas: `tensorProd_map_toPointwise` (on the image of \(T \otimes T\),
  `tensorProd` is `ProfiniteDoubleTwist.evalPair` followed by \(R \otimes_R R \cong R\)) and
  `map_toPointwise_surjective`.

## Proofs

- `DoubleTwistDatum.trivial`: every axiom of `DoubleTwistDatum` holds by `rfl`, except that
  the constant cocycle \(1\) is symmetric (`isSymmetricCocycle_one`) and the compatibility,
  which reduces to `mul_one`.
- `isCentral_unitBialgHom`: a linear map out of \(R \otimes_R R\) is determined by its value on
  \(1 \otimes 1\) (`LinearMap.ext_ring`), and both sides send it to \(1 \otimes 1\).
- `toPointwise` is multiplicative because the twisted product for the cocycle \(1\) is the
  ordinary product (`twistMul_one_cocycle`); it preserves \(0\), \(1\), sums and scalars by
  `rfl`.
- `isHopfExhaustion`: the compatibilities of the comultiplication and the counit hold by
  definition. For the antipode, the antipode of `TrivialTwist` at \(\gamma\) is
  \(S_R\) applied to \(F(\gamma^{-1})\) rescaled by the antipode scalars of the trivial datum;
  these scalars are \(1\) (`weightScale_one`) and \(S_R\) is the identity
  (`CommSemiring.antipode_eq_id`). Any two elements lie in the range of `toPointwise`, which is
  bijective.
- `tensorProd_injective`: `TensorProduct.map toPointwise toPointwise` is surjective (its
  composite with the map induced by the inverse equivalence is the identity). If
  `tensorProd` vanishes on the image of \(s\), then `evalPair s` vanishes by
  `tensorProd_map_toPointwise`, hence \(s = 0\) by `ProfiniteDoubleTwist.evalPair_injective`.
- `tensorProd_comul`: pointwise at \((\gamma_1, \gamma_2)\), by `tensorProd_map_toPointwise`
  and `ProfiniteDoubleTwist.evalPair_comul`; the weight rescaling by the trivial cocycle is the
  identity (`weightScale_one`) and the comultiplication of \(R\) is \(r \mapsto 1 \otimes r\)
  (`CommSemiring.comul_apply`).

## Relation to the literature

For a profinite group \(\Gamma = \varprojlim \Gamma/U\), the locally constant functions
\(\Gamma \to R\) are the direct limit of the rings of functions \(\Gamma/U \to R\) over the open
normal subgroups \(U\). M. H. Weissman, *Split metaplectic groups and their L-groups*, J. reine
angew. Math. 696 (2014), 89–141, §3.1.2, pp. 103–104, defines \(\mathcal{O}(\Gamma_F)\) for the
absolute Galois group \(\Gamma_F = \varprojlim \operatorname{Gal}(L/F)\) as the direct limit
of the rings \(\mathcal{O}(\operatorname{Gal}(L/F))\) of functions
\(\operatorname{Gal}(L/F) \to \mathbb{Z}\), a commutative Hopf algebra over \(\mathbb{Z}\),
identifies \(\mathcal{O}(\Gamma_F) \otimes_{\mathbb{Z}} \mathcal{O}(\Gamma_F)\) with
\(\mathcal{O}(\Gamma_F \times \Gamma_F)\) by
\([f \otimes g](\gamma_1, \gamma_2) = f(\gamma_1) g(\gamma_2)\), and gives the comultiplication
as \([\Delta f](\gamma_1, \gamma_2) = f(\gamma_1 \gamma_2)\). This module treats an arbitrary
profinite group and an arbitrary commutative base ring \(R\) in place of \(\mathbb{Z}\). It
does not prove that the map `tensorProd` is surjective; it uses only its injectivity, which is
enough to characterise \(\Delta\) by Weissman's formula. The counit and the antipode are the
standard ones of the coordinate ring of a finite group (evaluation at \(1\) and composition with
the inversion); §3.1.2 writes out only the comultiplication. The proofs do not follow the paper: the Hopf
axioms come from the double twist over finite quotients of \(\Gamma\)
(`Langlands.RingTheory.Coalgebra.ProfiniteDoubleTwist`), which reduces them to the axioms the
Library proves for the double twist over a finite group.
