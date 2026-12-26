# Proof of the split `SL₂` separation of the two central unipotent translates

The module `Langlands.Stabilization.Geometric.SL2CentralSeparationProof` proves

```
theorem sl2CentralSeparation ... :
    SL2CentralSeparationStatement F G Z ζ X S T D C Q hT q hq hcut
```

the statement of `Langlands.Stabilization.Geometric.SL2CentralSeparation`. This is the split
`SL₂` case of J. Arthur, *A stable trace formula III. Proof of the main theorems*, Ann. of Math.
158 (2003), §9, pp. 130–131 (Library citation `arthur-stable-trace-formula-III`), at `V = S`
with trivial central torus and trivial character, and a finite place `q ∈ S`. The proof
separates the two central translates by the trace of the standard representation at `q`. It
uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Local matrices and traces

`SplitSL2Data.localSL v i` identifies the local points of a component with
`Matrix.SpecialLinearGroup (Fin 2) (AtPlace F v)` through `SplitSL2Data.localIso` and
`SpecialLinear.Root.rationalMatrixEquiv`. So `localMatrix` is multiplicative and injective, the
trace is invariant under conjugation, and a unipotent point has trace `2`
(`trace_localMatrix_of_unipotent`). `SplitSL2Data.ltr v` is the trace of a local point of the
multiple group. It is continuous on each component (`continuous_ltr`), and geometrically
conjugate points have the same trace (`ltr_eq_of_geometricallyConjugate`, from
`trace_rationalMatrix_eq_of_isConj`: conjugation over an extension field does not change the
trace in a representation). Since the central torus has trivial points (`trivialTorus`), its
local embeddings are trivial (`embedAt_eq_one`, `localEmbed_eq_one`).

## The two central classes

A central local point has matrix `1` or `-1` (`localMatrix_of_central`), so every rational
central element `z` satisfies `z * z = 1` (`mul_self_eq_one`). Every such element is therefore
bounded at every place (`isBoundedPoint_of_mul_self`) and lies in `Q.boundedOutside S`. The torus
kernel is trivial (`eq_one_of_mem_torusKernel`), and the rational point `-1` (`globalNeg`, built
through `globalSL` and `pointsEquiv_negOne`) is central (`globalNeg_mem_center`) and gives a
central element acting by `-1` at every place (`exists_negPoint`, `localMatrix_negPoint`). This
proves `boundedQuotient_eq`, the first conjunct: there is a class `m ≠ 1` with every class equal
to `1` or `m`, and `m` acts by `-1` at `q`. `sign_cases` records the scalars: the class `1` acts
by `1 • 1` and `m` by `(-1) • 1`. The representative of the class `1` is `1` itself (`out_one`),
so the translate by `1` is the identity (`classTranslate_one`).

## A clopen trace condition

At the finite place `q`, the ball `B = {x : |x - 2|_q < |4|_q}` is clopen. It contains `2` and
not `-2`, since `4 ≠ 0` in `F_q` (`exists_clopen`, the second conjunct). For any clopen `B`, the
set `traceSet (.inr q) B` is open and closed in each component, and it is stable under central
translation by the trivial torus and under geometric conjugacy (`stableClopen_traceSet`).

## Cutting tests

`cut_apply` is the basic lemma. Let `L` be a linear form that vanishes on tests whose support
misses a set `A`, and let `R` be a clopen set of the domain. Cutting a test by `R` leaves `L`
unchanged when `R` contains every point over `A`, and makes `L` zero when `R` misses them all.
For `α ∈ D.Γunip`, the form `D.invariant α` vanishes off a set of points that are conjugate to
unipotent points, so their trace at `q` is `2` (`unipotent_support`, from `D.supported` and
`ltr_conj_unipotent`). A central element acting by the scalar `c` multiplies the trace by `c`
(`ltr_translate`). Hence the translate by `y` of the cut `g` of `f` by `traceSet (.inr q) B`
is the cut of the translate of `f` by the clopen set `{x | c · tr(x) ∈ B}`. So `cut_apply` gives
`sep`: the form sees `g` as `f` at a translate with `c * 2 ∈ B`, and as `0` when `c * 2 ∉ B`.

`cut_translates` combines this with `sign_cases`. It uses the stable cutoff hypothesis `hcut` to
make the cut a test. The cut has support inside that of `f`. On `D.Γunip` the forms at the
translate by `y` are those of `f` when `y = z₀` and zero otherwise. The same holds on
`D.ΔEunip`. There `D.endoscopic β` is an element of `D.U p` for the part `p = β.1`, hence a
combination of the basis `D.A p` of invariant forms, and all indices of `D.A p` lie in
`D.Γunip` when `p` is unipotent (`basis_apply_eq`, `basis_apply_zero`, `mem_Γunip_iff_part`). Under
`D.StableOrbitalKernels`, the cut of a stably null test is stably null (`stablyNull_cut`). With
`z₀ = 1` this is `separation`, the third conjunct. With the reflected set `-B` it isolates `m`.
`isolate` gives both cases.

## The translated unipotent forms

The forms `translateEndoscopicUnipotentForm`, `translateUnipotentForm` and
`translateStableUnipotentForm` are finite sums of coefficients times `D.invariant α` or
`D.endoscopic β` at the translate, over `C.ΓEunip`, `D.ΓellUnip` and `C.ΔEunip`. These sets lie
in `D.Γunip` and `D.ΔEunip`. So `isolate` passes to the forms through `finsum_mem_mul_ite`
(`endoscopicForm_cut`, `unipotentForm_cut`, `stableForm_cut`). The cut of an admissible test is
admissible (`Admissible.mono`). The sum over the classes of the cut is then the single term at
`z₀` (`vanish_of_isolate`, by `finsum_eq_single`). This gives the fourth conjunct
(`endoscopic_vanish`) and, on `T.adm ⊓ D.stablyNull`, the first half of the sixth
(`stable_vanish`).

## Coefficients

At the identity translate the empty unramified factor contributes `1`. The lemmas
`aUnipS_emptyUnit`, `aEndUnipS_emptyUnit` and `bUnipS_emptyUnit` of the module
`Langlands.Stabilization.Geometric.UnipotentComparison` replace the `S`-coefficients by
`C.aEll`, `C.aEndEll` and `C.bEll h`.

For the fifth conjunct (`coefficient_eq`), the elliptic inputs say that `C.aEll α ≠ 0` forces
`α ∈ D.Γell`, and `CoefficientFamilies.extended_of_elliptic` gives `D.Γell ⊆ C.ΓEell`. So the
sum over `D.ΓellUnip` equals the sum over `C.ΓEunip` (`finsum_mem_inter_support_eq'`). Then
`I^E_unip - I_unip` at the translate by `1` is
`Σ_{α ∈ Γ^E_unip} (a^{G,E}_ell(α) - a^G_ell(α)) f_G(α)`. The coefficients are finitely supported
because the unipotent part is unique (`finite_unipotentPart_support`), so the sums can be
combined (`finsum_mem_sub_mul_of_finite`). Linear independence of the evaluations on `T.adm`
(`eq_zero_of_linearIndependent`) gives `a^{G,E}_ell = a^G_ell` on `Γ^E_unip`.

For the second half of the sixth conjunct (`stable_coefficient_eq_zero`), let `f` be stably
null. If `β ∈ C.Δunip`, then `β ∈ D.Δ`, so `f^E_G(β) = 0`. Hence `S^G_unip(f)` at the translate
by `1` is the sum over `C.ΔEunip \ C.Δunip` of `b^G_ell(β) f^E_G(β)`. Linear independence over
`T.adm ⊓ D.stablyNull` then gives `b^G_ell(β) = 0` there.

`sl2CentralSeparation` assembles the six conjuncts.
