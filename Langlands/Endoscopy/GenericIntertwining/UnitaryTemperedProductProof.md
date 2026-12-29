# Proof of the quasi-split unitary tempered product statement

The module `Langlands.Endoscopy.GenericIntertwining.UnitaryTemperedProductProof` proves

```
theorem unitaryTemperedProduct :
    UnitaryTemperedProductStatement.{u,v,w,y,uP,uA,vL,wL,i,g,r,o,a,z}
```

as stated in `Langlands.Endoscopy.GenericIntertwining.UnitaryTemperedProductStatement`.
This is Proposition 1.7.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, for the
quasi-split unitary groups `QuasiSplitUnitary.points F E₀ b n` of a quadratic extension
`E₀/F` of p-adic fields. Let `π` be an irreducible admissible representation of the Levi
subgroup `M₁` and suppose its unramified twist `π_{s₀}` has a tempered Levi parameter.
The product formula uses Arthur's normalized same-Levi operators at `s₀` with the
L-normalization given by the Weil–Deligne pairs of that parameter. The proof assumes
multiplicativity of these operators on the parabolic subgroups with Levi subgroup `M₁`
(Arthur 2013, Proposition 2.3.1).

The proof applies `unitaryTemperedProduct_of_inputs` to two theorems.

- `unitaryBlockParameter` in `Langlands.Endoscopy.GenericIntertwining.UnitaryBlockParameterProof`
  produces a parameter datum `J₀` with the prescribed unitary block pairs of a tempered Levi
  parameter and the prescribed splitting quadratic over `D`. Its torus gives the action of
  the representation at the elements `y(-1)` of the split centre.
- `unitaryArthurCorrectionProduct` in
  `Langlands.Endoscopy.GenericIntertwining.UnitaryArthurCorrectionProductProof` gives the product
  formula for Arthur's normalized operators with Tits corrections for every parameter datum whose
  torus gives the action of `π` at the elements `y(-1)`.

## The reduction `unitaryTemperedProduct_of_inputs`

`unitaryTemperedProduct_of_inputs` proves `UnitaryTemperedProductStatement` from proofs `scalar`
of `UnitaryBlockParameterStatement` and `corr` of `UnitaryArthurCorrectionProductStatement`.
As the proof introduces the binders of the target, it repeats the two local algebra structures
fixed by `letI` in the target. They are `PadicClassical.baseAlgebra F F.Carrier` and the algebra
on `E₀.Carrier` over `(baseExtension F).field` induced through `F.Carrier`. Both agree
definitionally with those of the two inputs.

1. `scalar` is applied to the representation `π_{s₀}` (the unramified twist of `π` at `s₀` by the
   block valuations `unitaryBlockValuation F E₀ b c₁` and the residue cardinality of `E₀`), whose
   Levi parameter is tempered by hypothesis, with the realization `h`, the path `P` (its
   realization `hW.first` is the first component of `ClassicalWeight.Realizes`), the data `hD`,
   `σW`, `hσW`, the pairs `J.pair` with their continuity proofs `J.cont`, which are the unitary
   block pairs by hypothesis, and the splitting `J.splitting`, quadratic over `D` by hypothesis.
   It returns a parameter datum `J₀` with `J₀.splitting = J.splitting`, `J₀.pair = J.pair` and
   `π_{s₀}(y(-1)) v = J₀.torus y · v` for every element `y` of the split centre and every `v`.
2. The lemma `unramifiedTwist_eval_neg_one` from
   `Langlands.Endoscopy.GenericIntertwining.ArthurCorrectionProductInputs` gives
   `π_{s₀}(y(-1)) v = π(y(-1)) v`. Indeed, `y(-1)` squares to the identity, so its image
   under the block valuation vanishes in the torsion-free group `ℤ^k`. The twisting
   character thus takes the value `1` there. Rewriting the identity from step 1 gives
   the central hypothesis of `UnitaryArthurCorrectionProductStatement` for `π` and `J₀`.
3. `PadicClassical.Parameter.factors` reads a parameter only through its pairs,
   their continuity proofs and its splitting. Destructuring `J` and `J₀` and substituting the
   equalities of pairs and splittings of step 1 makes the two sides definitionally equal, so
   `J.factors … = J₀.factors …` holds by `rfl`.
4. Applying `corr` with `J₀` and the central identity of step 2 gives the product formula for
   `J₀.factors R C.e C.ε C.system C.μ C.Φ`. The proof unfolds `B` and rewrites the target
   with the equality of step 3, then applies this formula. The hypothesis `[Nontrivial V]`
   of the target is unused because `UnitaryArthurCorrectionProductStatement` does not assume it.

The universe assignments in `unitaryTemperedProduct_of_inputs` are
`UnitaryBlockParameterStatement.{u,w,uP,uA,vL,wL,i,g,r,o,a,y,z,v}` (the universes of `F`, `E₀`,
the correspondence `cGL`, the local system `Λ`, the space of `π`, the spaces of `τ` and `σ`, and
the pairs and constants) and `UnitaryArthurCorrectionProductStatement.{u,v,w,y}`. The theorem
`unitaryTemperedProduct` applies it to `unitaryBlockParameter` and
`unitaryArthurCorrectionProduct` at these universes.
