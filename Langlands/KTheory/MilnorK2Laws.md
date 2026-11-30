# Sign laws of Steinberg symbols; universal property and functoriality of symbolic Milnor K₂

The module `Langlands.KTheory.MilnorK2Laws` proves the elementary consequences
of the definitions in `Langlands.KTheory.MilnorK2` (Steinberg symbols, the
group `MilnorK2 F`, its canonical symbol `MilnorK2.symbol F` and
`MilnorK2.lift`) and `Langlands.KTheory.MilnorK2Map` (the change of field
`MilnorK2.map`). All declarations are in the namespace `Langlands.KTheory`;
all are theorems. The last, `milnorK2LawsStatement_holds`, proves the
proposition `MilnorK2LawsStatement` of the module
`Langlands.KTheory.MilnorK2LawsStatement`, whose eight clauses are the
statements of the eight named laws below.

## Setting

`F : Type u` is a field and `A : Type v` a commutative group; there is no
hypothesis on the characteristic or the size of `F`. A
`SteinbergSymbol F A` is a map `s : Fˣ → Fˣ → A` that is multiplicative in each
variable and satisfies `s a b = 1` whenever `a + b = 1` in `F`.

## Sign laws

- `SteinbergSymbol.neg_self`: `s a (-a) = 1` for every unit `a`.
  If `a = 1` this is multiplicativity in the first variable. Otherwise
  `b = 1 - a⁻¹` is a unit, the Steinberg relation gives `s a⁻¹ b = 1`, hence
  `s a b = 1` by multiplicativity, and the Steinberg relation for
  `a + (-a) b = a - a + 1 = 1` gives `s a ((-a) b) = 1`, that is
  `s a (-a) * s a b = 1`.
- `SteinbergSymbol.mul_swap`: `s a b * s b a = 1`. Expand
  `s (a b) (-(a b)) = 1` by bimultiplicativity, writing `-(a b)` as `(-a) b`
  in the factor with first argument `a` and as `a (-b)` in the factor with
  first argument `b`, and cancel `s a (-a)` and `s b (-b)`.
- `SteinbergSymbol.swap`: the same law in the form `s b a = (s a b)⁻¹`.

These are the identities `c(x, -x) = 1` and the skew symmetry
`c(x, y) = c(y, x)⁻¹` that Milnor derives from the relation `c(x, 1 - x) = 1`
after Corollary 11.3. For `a ≠ 1` the proof of `neg_self` is Milnor's: since
`-a = (1 - a) / (1 - a⁻¹)` and `(-a) b = 1 - a`, it divides `s a (1 - a) = 1`
by `s a (1 - a⁻¹) = (s a⁻¹ (1 - a⁻¹))⁻¹ = 1`. For skew symmetry Milnor multiplies
and divides by such symbols in a chain of equalities; the Lean proof instead
expands the single identity `s (a b) (-(a b)) = 1`.

## Universal property

- `MilnorK2.hom_ext`: two homomorphisms `f, g : MilnorK2 F →* A` with
  `f {a, b} = g {a, b}` for all units `a, b` are equal. The quotient map
  `MilnorK2.ofTensor` from the tensor square of the unit group is surjective
  (`MilnorK2.ofTensor_surjective`), and tensor induction reduces the equality
  to pure tensors, whose images are the symbols, and to sums.
- `MilnorK2.eq_lift`: a homomorphism `f` with `f {a, b} = s a b` for all
  `a, b` is `MilnorK2.lift s`. Since `MilnorK2.lift s` also takes `{a, b}` to
  `s a b` (`MilnorK2.lift_symbol`), this is `MilnorK2.hom_ext`.
- `MilnorK2.existsUnique_lift`: for every Steinberg symbol `s` there is exactly
  one homomorphism `f : MilnorK2 F →* A` with `f {a, b} = s a b` for all
  `a, b`. Existence is `MilnorK2.lift s` with `MilnorK2.lift_symbol`;
  uniqueness is `MilnorK2.eq_lift`. This is
  Milnor's Corollary 11.3 for the group defined by the presentation of his
  Theorem 11.1: Steinberg symbols with values in `A` correspond to
  homomorphisms `K₂F → A`.

## Functoriality

For field homomorphisms `f : F →+* G` and `g : G →+* H`, with the three fields
in independent universes:

- `MilnorK2.map_id`: `MilnorK2.map (RingHom.id F) = MonoidHom.id (MilnorK2 F)`;
- `MilnorK2.map_comp`: `MilnorK2.map (g.comp f) = (MilnorK2.map g).comp (MilnorK2.map f)`.

Both follow from `MilnorK2.hom_ext`: by the generator rule
`MilnorK2.map_symbol` the two sides take `{a, b}` to the same symbol
(`{a, b}`, respectively `{g (f a), g (f b)}`), and since that rule holds by
definition the Lean proofs close these goals by `rfl`.

## The statement

`milnorK2LawsStatement_holds : MilnorK2LawsStatement.{u, v, w, x}` is the
tuple of the eight laws in the order of the clauses of the statement:
`SteinbergSymbol.neg_self`, `SteinbergSymbol.mul_swap`,
`SteinbergSymbol.swap`, `MilnorK2.hom_ext`, `MilnorK2.eq_lift`,
`MilnorK2.existsUnique_lift`, `MilnorK2.map_id` and `MilnorK2.map_comp`, each
applied to the variables bound by its clause.

## Scope

`MilnorK2 F` is the group defined by the symbol presentation. The module does
not compare it with K₂ defined through the Steinberg group of `F` (Matsumoto's
theorem, Milnor's Theorem 11.1), and proves nothing about particular fields.

## Source

John Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics
Studies 72 (1971), §11: Theorem 11.1 (printed p. 93, PDF p. 97 of the
retained scan), Corollary 11.3 (printed p. 94, PDF p. 98) and the discussion
following it (printed pp. 94–95, PDF pp. 98–99) for `c(x, -x) = 1` and skew
symmetry. Milnor does not state the functoriality in the field on
these pages; it follows from the uniqueness in Corollary 11.3. Literature ID
`milnor-1971-introduction-algebraic-k-theory`, SHA-256
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
