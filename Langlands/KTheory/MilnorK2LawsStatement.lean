import Langlands.KTheory.MilnorK2Map

/-!
# Statement: sign laws of Steinberg symbols, universal property and functoriality of symbolic Milnor K₂

Milnor, *Introduction to Algebraic K-Theory* (1971), `milnor-1971-introduction-algebraic-k-theory`
(SHA-256 `cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`), §11:
Theorem 11.1 (printed p. 93), Corollary 11.3 (printed p. 94) and the identities
`c(x, -x) = 1` and `c(x, y) = c(y, x)⁻¹` stated after it (printed pp. 94–95). The group
`MilnorK2 F` is the group of the symbol presentation of Theorem 11.1; the change of field
`MilnorK2.map` is the homomorphism that the universal property attaches to `{a, b} ↦ {f a, f b}`.
-/

namespace Langlands.KTheory

universe u v w x

/-- The elementary laws of Steinberg symbols and of symbolic Milnor `K₂`, for fields and a
coefficient group in independent universes and with no hypothesis on the fields:

1. `s a (-a) = 1` for every Steinberg symbol `s` and unit `a`;
2. `s a b * s b a = 1`;
3. `s b a = (s a b)⁻¹`;
4. two homomorphisms `MilnorK2 F →* A` that agree on all symbols `{a, b}` are equal;
5. a homomorphism `f : MilnorK2 F →* A` with `f {a, b} = s a b` for all `a, b` is
   `MilnorK2.lift s`;
6. for every Steinberg symbol `s` there is exactly one homomorphism `f : MilnorK2 F →* A` with
   `f {a, b} = s a b` for all `a, b`;
7. `MilnorK2.map (RingHom.id F)` is the identity of `MilnorK2 F`;
8. `MilnorK2.map (g.comp f) = (MilnorK2.map g).comp (MilnorK2.map f)` for field homomorphisms
   `f : F →+* G` and `g : G →+* H`. -/
def MilnorK2LawsStatement : Prop :=
  (∀ (F : Type u) [Field F] (A : Type v) [CommGroup A] (s : SteinbergSymbol F A) (a : Fˣ),
      s a (-a) = 1) ∧
  (∀ (F : Type u) [Field F] (A : Type v) [CommGroup A] (s : SteinbergSymbol F A) (a b : Fˣ),
      s a b * s b a = 1) ∧
  (∀ (F : Type u) [Field F] (A : Type v) [CommGroup A] (s : SteinbergSymbol F A) (a b : Fˣ),
      s b a = (s a b)⁻¹) ∧
  (∀ (F : Type u) [Field F] (A : Type v) [CommGroup A] (f g : MilnorK2 F →* A),
      (∀ a b : Fˣ, f (MilnorK2.symbol F a b) = g (MilnorK2.symbol F a b)) → f = g) ∧
  (∀ (F : Type u) [Field F] (A : Type v) [CommGroup A] (s : SteinbergSymbol F A)
      (f : MilnorK2 F →* A),
      (∀ a b : Fˣ, f (MilnorK2.symbol F a b) = s a b) → f = MilnorK2.lift s) ∧
  (∀ (F : Type u) [Field F] (A : Type v) [CommGroup A] (s : SteinbergSymbol F A),
      ∃! f : MilnorK2 F →* A, ∀ a b : Fˣ, f (MilnorK2.symbol F a b) = s a b) ∧
  (∀ (F : Type u) [Field F], MilnorK2.map (RingHom.id F) = MonoidHom.id (MilnorK2 F)) ∧
  (∀ (F : Type u) [Field F] (G : Type w) [Field G] (H : Type x) [Field H]
      (f : F →+* G) (g : G →+* H),
      MilnorK2.map (g.comp f) = (MilnorK2.map g).comp (MilnorK2.map f))

end Langlands.KTheory
