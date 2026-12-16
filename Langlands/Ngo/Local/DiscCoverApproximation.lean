import Langlands.AlgebraicGeometry.DvrEquivariantApproximation
import Langlands.AlgebraicGeometry.AdicQuotientBaseChange
import Mathlib.RingTheory.LaurentSeries
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-! # Equivariant comparison over the disc after finite extension of constants -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.AlgebraicGeometry
open scoped TensorProduct MonoidalCategory

noncomputable section

namespace Langlands.Ngo.Local

/-- The entire ring of the disc after extending constants from `k` to `k'`. -/
abbrev DiscExtension (k kv k' : Type u) [Field k] [Field kv] [Field k']
    [Algebra k kv] [Algebra k k'] := PowerSeries kv ⊗[k] k'

/-- The map from the disc with extended constants to the original disc. -/
def discExtensionMap (k kv k' : Type u) [Field k] [Field kv] [Field k']
    [Algebra k kv] [Algebra k k'] :
    Spec (CommRingCat.of (DiscExtension k kv k')) ⟶ Spec (CommRingCat.of (PowerSeries kv)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries kv) (DiscExtension k kv k')))

/-- Reduction modulo the `N`th power of the image of the uniformizer. -/
def discReduction (k kv k' : Type u) [Field k] [Field kv] [Field k']
    [Algebra k kv] [Algebra k k'] (N : ℕ) :
    Spec (CommRingCat.of (DiscExtension k kv k' ⧸
      Ideal.span {algebraMap (PowerSeries kv) (DiscExtension k kv k') PowerSeries.X} ^ N)) ⟶
        Spec (CommRingCat.of (DiscExtension k kv k')) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))

/-- The approximation conclusion for a fixed family, operation and integral parameter.
The levels `N₁` and `N` are the actual exponents of the uniformizer. -/
def DiscCoverApproximation (k kv : Type u) [Field k] [Field kv] [Algebra k kv]
    {W T C : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of (PowerSeries kv))} {π : T ⟶ C}
    {c : C ⟶ Spec (CommRingCat.of (PowerSeries kv))} (μ : pullback w (π ≫ c) ⟶ T)
    (hμ : μ ≫ π = pullback.snd _ _ ≫ π) (a : Spec (CommRingCat.of (PowerSeries kv)) ⟶ C) : Prop :=
  ∀ N₁ : ℕ, 0 < N₁ → ∃ N : ℕ, N₁ < N ∧
    ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k'],
      let b := discExtensionMap k kv k'
      ∀ a' : Spec (CommRingCat.of (DiscExtension k kv k')) ⟶ C, a' ≫ c = b →
        discReduction k kv k' N ≫ a' = discReduction k kv k' N ≫ b ≫ a →
        ∃ e : pullback a' π ≅ pullback (b ≫ a) π,
          IsAdicCoverIso (Ideal.span {PowerSeries.X}) (N₁ - 1) μ hμ b e ∧
          ∀ (D : Scheme.{u}) (r : D ⟶ Spec (CommRingCat.of (DiscExtension k kv k'))),
            ∃ e' : pullback (r ≫ a') π ≅ pullback (r ≫ b ≫ a) π,
              IsAdicCoverIso (Ideal.span {PowerSeries.X}) (N₁ - 1) μ hμ (r ≫ b) e' ∧
              e'.hom ≫ restrictCover π (b ≫ a) r = restrictCover π a' r ≫ e.hom

/-- Approximation on the power series disc for every finite flat family with a
finite flat scheme operation and generically étale fibre at the original parameter. -/
def DiscCoverApproximationStatement : Prop :=
  ∀ (k kv : Type u) [Field k] [Finite k] [Field kv] [Algebra k kv] [FiniteDimensional k kv]
    (W T C : Scheme.{u}) (w : W ⟶ Spec (CommRingCat.of (PowerSeries kv))) (π : T ⟶ C)
    (c : C ⟶ Spec (CommRingCat.of (PowerSeries kv))) (μ : pullback w (π ≫ c) ⟶ T)
    (hμ : μ ≫ π = pullback.snd _ _ ≫ π) (a : Spec (CommRingCat.of (PowerSeries kv)) ⟶ C),
    IsFinite w → Flat w → IsFinite π → Flat π → a ≫ c = 𝟙 _ →
    Etale (pullback.snd (pullback.fst a π)
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries kv) (LaurentSeries kv))))) →
    DiscCoverApproximation k kv μ hμ a

attribute [local instance] Over.cartesianMonoidalCategory

/-- Express a slice operation using the structure map through `π`. -/
def overFiberOperation {S : Scheme.{u}} {W T C : Over S} (π : T ⟶ C) (μ : W ⊗ T ⟶ T) :
    pullback W.hom (π.left ≫ C.hom) ⟶ T.left :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _)
    (by rw [pullback.condition, Over.w]) ≫ μ.left

/-- A fibre-preserving operation in the slice still preserves the underlying map. -/
lemma overFiberOperation_preserves {S : Scheme.{u}} {W T C : Over S} (π : T ⟶ C) (μ : W ⊗ T ⟶ T)
    (h : μ ≫ π = CartesianMonoidalCategory.snd W T ≫ π) :
    overFiberOperation π μ ≫ π.left = pullback.snd _ _ ≫ π.left := by
  have e : μ.left ≫ π.left = pullback.snd W.hom T.hom ≫ π.left :=
    congrArg (fun f : W ⊗ T ⟶ C => f.left) h
  unfold overFiberOperation
  rw [Category.assoc, e, pullback.lift_snd_assoc]

/-- Étaleness over an open containing the generic parameter suffices. -/
lemma etale_generic_pullback {S T C F : Scheme.{u}} (π : T ⟶ C) (a : S ⟶ C) (η : F ⟶ S)
    (U : C.Opens) (e : Etale (π ∣_ U)) (u : F ⟶ U) (hu : u ≫ U.ι = η ≫ a) :
    Etale (pullback.snd (pullback.fst a π) η) := by
  have sq := (IsPullback.of_hasPullback (pullback.fst a π) η).paste_horiz
    (IsPullback.of_hasPullback a π).flip
  rw [← hu] at sq
  have t := (isPullback_morphismRestrict π U).flip
  have w := sq.w
  rw [← Category.assoc _ u U.ι] at w
  have l := t.lift_fst _ _ w
  rw [← l] at sq
  exact MorphismProperty.of_isPullback (P := @Etale) (sq.of_right (t.lift_snd _ _ w) t) e

open Langlands.AlgebraicGeometry.AdicAffinePoints Langlands.GroupScheme.HomScheme.Adic

/-- Restricting the parameter along a map forms the base change of the cover. -/
lemma isPullback_restrictCover {T C B D : Scheme.{u}} (π : T ⟶ C) (a : B ⟶ C) (r : D ⟶ B) :
    IsPullback (pullback.fst (r ≫ a) π) (restrictCover π a r) r (pullback.fst a π) := by
  refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback a π)
  · rw [restrictCover, pullback.lift_snd]
    exact IsPullback.of_hasPullback _ _
  · rw [restrictCover, pullback.lift_fst]

/-- The extended disc at exponent `j + 1` maps to the original disc at index `j`. -/
lemma discReduction_factorsModPow (k kv k' : Type u) [Field k] [Field kv] [Field k']
    [Algebra k kv] [Algebra k k'] (j : ℕ) :
    FactorsModPow (Ideal.span {PowerSeries.X}) j
      (discReduction k kv k' (j + 1) ≫ discExtensionMap k kv k') := by
  let φ := algebraMap (PowerSeries kv) (DiscExtension k kv k')
  have h : FactorsModPow (Ideal.span {PowerSeries.X}) j
      (quotientMap ((Ideal.span {PowerSeries.X}).map φ) j ≫ discExtensionMap k kv k') :=
    ⟨_, quotientSpecMap_quotientMap φ _ j⟩
  rw [Ideal.map_span, Set.image_singleton] at h
  exact h

/-- Congruence of parameters descends to every lower exponent. -/
lemma discReduction_eq_of_le {k kv k' : Type u} [Field k] [Field kv] [Field k']
    [Algebra k kv] [Algebra k k'] {C : Scheme.{u}}
    {a a' : Spec (CommRingCat.of (DiscExtension k kv k')) ⟶ C} {n N : ℕ}
    (hn : n ≤ N) (h : discReduction k kv k' N ≫ a = discReduction k kv k' N ≫ a') :
    discReduction k kv k' n ≫ a = discReduction k kv k' n ≫ a' := by
  let I : Ideal (DiscExtension k kv k') :=
    Ideal.span {algebraMap (PowerSeries kv) (DiscExtension k kv k') PowerSeries.X}
  let g := Ideal.Quotient.factor (show I ^ N ≤ I ^ n from Ideal.pow_le_pow_right hn)
  have hg : Spec.map (CommRingCat.ofHom g) ≫ discReduction k kv k' N =
      discReduction k kv k' n := by
    unfold discReduction g
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.Quotient.factor_comp_mk]
  rw [← hg, Category.assoc, h, Category.assoc]

/-- On the truncated disc, the isomorphism is the one induced by equality of parameters. -/
lemma discReduction_iso_eq {k kv k' : Type u} [Field k] [Field kv] [Field k']
    [Algebra k kv] [Algebra k k'] {j m : ℕ} (hj : j ≤ m)
    {W T C : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of (PowerSeries kv))} {π : T ⟶ C}
    {c : C ⟶ Spec (CommRingCat.of (PowerSeries kv))} {μ : pullback w (π ≫ c) ⟶ T}
    {hμ : μ ≫ π = pullback.snd _ _ ≫ π}
    {a a' : Spec (CommRingCat.of (DiscExtension k kv k' ⧸
      Ideal.span {algebraMap (PowerSeries kv) (DiscExtension k kv k') PowerSeries.X} ^ (j + 1))) ⟶ C}
    {e : pullback a π ≅ pullback a' π} (ha : a = a')
    (h : IsAdicCoverIso (Ideal.span {PowerSeries.X}) m μ hμ
      (discReduction k kv k' (j + 1) ≫ discExtensionMap k kv k') e) :
    e = pullback.congrHom ha (rfl : π = π) := by
  obtain ⟨s, hs⟩ := discReduction_factorsModPow k kv k' j
  apply Iso.ext
  apply pullback.hom_ext
  · rw [h.1, pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id]
  · have he := h.2.2 j hj _ (𝟙 _) ⟨pullback.fst a π ≫ s, by rw [Category.assoc, hs, Category.id_comp]⟩
    rw [pullback.congrHom_hom, pullback.map, pullback.lift_snd, Category.comp_id]
    simpa using he

end Langlands.Ngo.Local
