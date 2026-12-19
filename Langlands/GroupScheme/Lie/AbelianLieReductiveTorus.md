# Connected reductive groups with abelian Lie algebra in characteristic zero

The module `Langlands.GroupScheme.Lie.AbelianLieReductiveTorus` proves the following.

```lean
theorem IsConnectedReductive.isTorus_of_lie_eq_zero [CharZero k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) (hab : ∀ X Y : Additive (lieKernel G k), ⁅X, Y⁆ = 0) :
    IsTorus G
```

Let `k` be a field of characteristic zero and `G` a connected reductive group over `k`. If
the tangent Lie algebra `Additive (lieKernel G k)` is abelian, then `G` is a torus. The Lie
algebra is the kernel of the reduction map on dual-number points, with its bracket
`Lie.FieldLie.lieRing`. The proof goes through nilpotence over an algebraic closure. It does
not use the correspondence between connected subgroups and Lie subalgebras.

## Proof

1. **Abelian over every extension.** `Lie.lie_eq_zero_of_scalarExtension`: if the bracket
   vanishes on `lieKernel G k`, it vanishes on `lieKernel G A` for every `k`-algebra `A`.
   The Lie algebra isomorphism `kernelScalarExtensionLieEquiv G A` identifies
   `A ⊗[k] lieKernel G k` with `lieKernel G A`, and the bracket of pure tensors is
   `a ⊗ x, b ⊗ y ↦ ab ⊗ ⁅x, y⁆`.
2. **Base change to an algebraic closure.** Let `K` be the algebraic closure of `k` and `Gb`
   the base change of `G` to `K`. Then `Gb` is affine, of finite type, smooth and connected
   (`connectedSpace_baseChange_of_smooth_affine`). The Lie algebra isomorphism
   `Lie.kernelBaseChangeLieEquiv k K G` identifies `lieKernel Gb K` with `lieKernel G K`, so
   the Lie algebra of `Gb` is abelian too.
3. **Full tangent centralizers.** `Lie.mem_elementCentralizerLie_of_lie_eq_zero`: if
   `⁅X, Y⁆ = 0`, then `Y` lies in `elementCentralizerLie G X`, the tangent space of the
   centralizer of `X` under the adjoint action. Through the criterion
   `mem_elementCentralizerLie_iff_adjointDifferential_self`, this says that the differential
   of the adjoint action of `X` kills `Y`. That differential is the bracket with `X`
   (`adjointDifferentialLieHom_apply_bracket`). So, over `K`, every tangent vector has the
   whole Lie algebra as its tangent centralizer.
4. **Nilpotence.** The theorem
   `isNilpotentGroupScheme_of_semisimpleCentralizers_eq_top_of_charZero` (module
   `CharZeroCentralTorus`) applies over the algebraically closed field `K` of characteristic
   zero. It makes `Gb` nilpotent.
5. **Descent and conclusion.** Nilpotence descends along the fpqc base change
   `Spec K → Spec k` (`IsNilpotentGroupScheme.of_baseChange`), so `G` is nilpotent, hence
   solvable. A solvable connected reductive group is a torus
   (`IsConnectedReductive.isTorus_of_isSolvableGroupScheme`).
