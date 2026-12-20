# Proof of the reduction of multiplicativity to same-Levi operators and the ℓ-cocycle

The module proves

```lean
theorem multiplicativeReduction : MultiplicativeReductionStatement.{u, v}
```

the statement `Langlands.Endoscopy.GenericIntertwining.MultiplicativeReductionStatement`
of the module of the same name, at independent universes `u` (the group `G`) and
`v` (the space `V` of `π`), with no hypotheses beyond those of the statement. It
is the operator-level computation by which Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §A.6 (p. 151), deduce Proposition 1.7.2 from the
multiplicativity of the same-Levi operators, their conjugation by \(L(\tilde w_1)\)
and Lemma A.6.1. Besides the definitions `Lift.Transports.normalized` and
`Lift.Transports.left` of the module
`Langlands.Endoscopy.GenericIntertwining.LeftNormalized`, the proof uses only
extensionality of intertwining maps and of linear maps and the laws `one_smul`
and `map_smul`; it contains no analytic input: all of the paper's analytic
content is in the three hypotheses.

## Setting

Lifts `a : Lift D E`, `b : Lift E F`, `w : Lift D F` with `p : LiftProduct a b w`;
parabolic decompositions `Q₂, Q₃` with Levi `D.M` and `Q₃'` with Levi `E.M`;
transports `h₁ : a.Transports Q₂ E.toLevi`, `h₁' : a.Transports Q₃ Q₃'`,
`h₂ : b.Transports Q₃' F.toLevi`, `h : w.Transports Q₃ F.toLevi`; scalars
`κ₁, κ₂, κ`; intertwining maps `A₁ : I_D(π) → I_{Q₂}(π)`,
`B : I_{Q₂}(π) → I_{Q₃}(π)`, `A : I_D(π) → I_{Q₃}(π)` and
`A₂ : I_E(aπ) → I_{Q₃'}(aπ)`. The hypotheses are

- `hmult : B.comp A₁ = A`;
- `hconj : (h₁'.left π 1).comp B = A₂.comp (h₁.left π 1)`, the conjugation
  \(L(\tilde a)\circ B = A_2\circ L(\tilde a)\) with the left translations taken at
  scalar `1`;
- `hcoc : p.LeftCocycle h₁' h₂ h π κ₁ κ₂ κ`, that is
  `h.left π κ = (F.toLevi.toParabolic.map (p.cast π)).comp ((h₂.left (a.act π) κ₂).comp (h₁'.left π κ₁))`,
  the relation \(\kappa L(\tilde w) = \mathrm{cast}\circ\kappa_2 L(\tilde b)\circ\kappa_1 L(\tilde a)\)
  on `I_{Q₃}(π)`.

The goal is
`h.normalized π κ A = (F.map (p.cast π)).comp ((h₂.normalized (a.act π) κ₂ A₂).comp (h₁.normalized π κ₁ A₁))`,
where `x.normalized π κ R = (x.left π κ).comp R` and `x.left π κ` is
`κ • (x.conjugator.left π).toIntertwiningMap`.

## Proof

1. Scalars. The auxiliary facts `s₁` and `s₂` say that the left translation with
   scalar `κ₁` is `κ₁` times the left translation with scalar `1`, on each section:
   `(h₁'.left π κ₁) x = κ₁ • (h₁'.left π 1) x`, and the same for `h₁`. Each is
   proved by restating both sides through the definition of
   `Lift.Transports.left` (`show`) and rewriting with `one_smul`.
2. Composition. After unfolding `Lift.Transports.normalized`, the left side
   `(h.left π κ).comp A` is rewritten by `← hmult` to
   `(h.left π κ).comp (B.comp A₁)` and then by `hcoc` to
   `cast ∘ (κ₂ L(b̃)) ∘ (κ₁ L(ã)) ∘ B ∘ A₁`.
3. Sections. Both sides are compared on each section `f` of `I_D(π)`
   (`Representation.IntertwiningMap.ext`, then `LinearMap.ext`). Applying `hconj`
   to `A₁ f` (by `congrArg`) gives
   `(h₁'.left π 1) (B (A₁ f)) = A₂ ((h₁.left π 1) (A₁ f))`. After a `show` that
   states the goal as
   `cast ((h₂.left (a.act π) κ₂) ((h₁'.left π κ₁) (B (A₁ f)))) =
   cast ((h₂.left (a.act π) κ₂) (A₂ ((h₁.left π κ₁) (A₁ f))))`,
   the rewrites `s₁`, this equality, `← map_smul` (linearity of `A₂`) and `← s₂`
   turn `(h₁'.left π κ₁) (B (A₁ f))` successively into
   `κ₁ • (h₁'.left π 1) (B (A₁ f))`, `κ₁ • A₂ ((h₁.left π 1) (A₁ f))`,
   `A₂ (κ₁ • (h₁.left π 1) (A₁ f))` and `A₂ ((h₁.left π κ₁) (A₁ f))`, so the two
   sides coincide.

The theorem depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.
