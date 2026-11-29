# Groups without small-index subgroups acting on root data of rank at most four

Module: `Langlands.LinearAlgebra.SmallRootDatumGaloisTrivial`
(namespace `Langlands.LinearAlgebra.SmallRootDatum`).

The module states and proves `SmallRootDatumGaloisTrivialStatement` (theorem
`smallRootDatumGaloisTrivial`, through `index_fixed_or_typeA`): a group with no proper
subgroup of finite index at most `4`, acting by automorphisms on a reduced root datum with
at most four simple roots and a Cartan matrix of finite type, fixes every root, unless the
Cartan matrix is of type `A₄`.

## The statement

```lean
def SmallRootDatumGaloisTrivialStatement : Prop :=
  ∀ (ι : Type u) (X : Type v) (Y : Type w) [Finite ι] [DecidableEq ι] [AddCommGroup X]
    [AddCommGroup Y] (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base),
    b.support.card ≤ 4 →
    (Matrix.of fun u v : b.support => P.pairing u.1 v.1).IsFiniteCartan →
    ∀ (Γ : Type x) [Group Γ] (ρ : Γ →* P.Aut),
      (∀ H : Subgroup Γ, H.index ≠ 0 → H.index ≤ 4 → H = ⊤) →
      (∀ (g : Γ) (i : ι), (ρ g).indexEquiv i = i) ∨
        ∃ e : b.support ≃ Fin 4, ∀ u v : b.support,
          P.pairing u.1 v.1 = CartanMatrix.A 4 (e u) (e v)
```

Here `P` is a reduced root datum (Mathlib's `RootDatum`: a root pairing over `ℤ` between
the abelian groups `X` and `Y`, with roots indexed by the finite type `ι`), and `b` is a
base of `P` in the sense of `RootPairing.Base`, whose support `b.support` is the set of
indices of the simple roots. The hypotheses are:

* there are at most four simple roots;
* the matrix `(⟨α_u, α_v^∨⟩)` of pairings of simple roots with simple coroots is a Cartan
  matrix of finite type (`Matrix.IsFiniteCartan`: diagonal `2`, nonpositive off-diagonal
  entries, zero pattern symmetric, symmetrizable to a positive definite matrix);
* `Γ` is a group with a homomorphism `ρ` to the automorphism group `P.Aut` of the root
  datum, and every subgroup of `Γ` of finite index at most `4` is `Γ` itself
  (`Subgroup.index` is `0` exactly for the subgroups of infinite index, which the
  hypothesis leaves unconstrained).

The conclusion is that either every element of `Γ` fixes every root index (hence every
root, since `ρ g` maps the root of index `i` to the root of index `(ρ g).indexEquiv i`), or
the simple roots can be numbered by `Fin 4` so that the pairings of simple roots are the
entries of the Cartan matrix `CartanMatrix.A 4`.

The second alternative cannot be removed: the alternating group `A₅` has no proper subgroup
of index at most `4` and acts on the root datum of type `A₄` through the Weyl group `S₅`.

## Mathematical origin

The statement is an auxiliary result of the formalization, not taken from a source. It
isolates the root-datum content of a step in Section 6.8 of Platonov–Rapinchuk (printed
p. 393): over a field `E` without extensions of degree at most `4`, an anisotropic simple
group of small rank is of type `A₄`. In that situation `Γ` is the image of the Galois
group of `E` in the automorphism group of the root datum of a maximal torus; it is a finite
group whose subgroups of index at most `4` correspond to extensions of `E` of degree at
most `4`. If `Γ` fixed every root, the roots would be characters defined over `E`, which an
anisotropic group does not have. The book argues instead through the classification of
simple groups over number fields.

## Proof

Let `W = P.rootSpan ℤ` be the root lattice, free with basis the simple roots
(`RootPairing.Base.toWeightBasisInt`), so of rank at most `4`. The automorphism group
`P.Aut` acts on `W` (`rootSpanAction`), permuting the finite spanning set of roots
(`smul_rootSpanMem`). `corootEval P j` is the functional `x ↦ ⟨x, α_j^∨⟩` on `W`; it
satisfies `⟨g x, (g α_j)^∨⟩ = ⟨x, α_j^∨⟩` (`corootEval_smul`).

1. `smul_eq_of_finite_spanning`: the lattice statement `SmallLatticeGroupTrivialStatement`
   of the module `Langlands.LinearAlgebra.SmallLatticeGroupTrivial`, for a group that need
   not be finite but permutes a finite spanning set of the lattice. The image of the group
   in the linear automorphisms of the lattice is finite, because an automorphism is
   determined by the permutation it induces on the spanning set; its subgroups have
   nonzero index, so the hypothesis on subgroups passes to it.
2. `index_fixed_of_lattice`: if there are at most three simple roots, or there is a
   subgroup `K` of `W`, stable under `Γ`, with `2W ⊆ K`, `K ≠ W` and an element outside
   `2W`, then `Γ` acts trivially on `W` by step 1, so it fixes every root index
   (`P.root` is injective). The rest of the proof produces `K` when there are exactly four
   simple roots and the type is not `A₄`. Membership in `K ≠ W` and non-membership in `2W`
   are checked with integer functionals: `K ≤ evenKer φ` for a functional `φ` taking an odd
   value somewhere (`ne_top_of_le_evenKer`), and an element with an odd coordinate in the
   basis of simple roots is not in `2W` (`ne_two_smul_of_odd`).
3. Decomposable Cartan matrix (`exists_lattice_of_decomposable`). Let the simple roots be
   split into two nonempty parts with all pairings between the parts zero, and let `L₁`,
   `L₂` be the spans of the two parts. By induction along simple reflections
   (`RootPairing.Base.induction_reflect`), every root lies in `L₁` or in `L₂`, and a root
   in `L₁` pairs to zero with a root in `L₂`. Call two root indices in the same component
   when no set of indices closed under `⟨α_a, α_c^∨⟩ ≠ 0` separates them (`SameComponent`).
   Every root pairs nontrivially with some simple root (`exists_simple_pairing_ne_zero`),
   so the cosets of the stabilizer of the component of a simple root `α_{u₀}` inject into
   the set of simple roots; the stabilizer has finite index at most `4` and is all of `Γ`
   (`componentStabilizer_eq_top`). Take `K` spanned by `2W` and the roots in the component
   of `α_{u₀}`, with `u₀` in the first part. These roots lie in `L₁`, so the coordinate of
   a simple root of the second part is even on `K`, while `α_{u₀} ∈ K` has an odd
   coordinate.
4. Indecomposable Cartan matrix: by the classification `finiteCartanClassification` of
   the module `Langlands.LinearAlgebra.FiniteCartanClassification`, with four simple roots
   the matrix is `A 4`, `B 4`, `C 4`, `D 4` or `F₄` in a suitable numbering. Type `A 4` is
   the second alternative of the statement.
5. Types `B 4`, `C 4`, `D 4` (`exists_lattice_of_parity`). Take
   `K = {x ∈ W : ⟨x, α^∨⟩ even for all roots α}`. It is stable because automorphisms
   permute the coroots, contains `2W`, and is proper because some entry of the Cartan
   matrix is odd. It contains the element `Σ c_k α_k` for an integer vector `c` with
   `Σ_k c_k N_{k l}` even for all `l`, because every coroot is an integral combination of
   simple coroots (`two_dvd_corootEval_of_simple`); `c` has an odd entry, so the element is
   not in `2W`. The vectors are `(1,0,1,0)` for `B 4` and `D 4` and `(0,0,0,1)` for `C 4`,
   in Mathlib's numbering.
6. Type `F₄` (`exists_lattice_of_F4`). Take `K` spanned by `2W` and the long roots
   (`Langlands.CartanF4LongRoots.IsLong`, a condition on the pairing preserved by
   automorphisms, `isLong_equiv`). It contains the long simple root `α_0`
   (`isLong_simpleLongRoot`). The long roots lie in the lattice spanned by the four roots
   `simpleLongRoot` (`span_simpleLongRoot`), namely `α_1`, `α_0`, `s_2 α_1`, `s_3 s_2 α_1`,
   whose pairings with `α_3^∨` are `0`, `0`, `-2`, `2` (`pairing_reflectionPerm_left`).
   Hence `⟨·, α_3^∨⟩` is even on `K`, while `⟨α_2, α_3^∨⟩ = -1`.
