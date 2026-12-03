import Langlands.Correspondence.Laumon.LocalFourierRankSwan
import Langlands.Correspondence.Laumon.LocalFourierSlopeVanishing
import Langlands.Correspondence.Laumon.EndRingStageMaps
import Langlands.Correspondence.Laumon.EndProjectiveStalk
import Langlands.Correspondence.Laumon.CondensedLisseVanishing
import Langlands.Correspondence.Laumon.FieldMonodromyTwist
import Langlands.Correspondence.Laumon.UnramifiedLines
import WeilConjectures.SmoothPurity.TateTwistPullback
import WeilConjectures.TateTwist.LocallyFree

/-!
# The inverse of Laumon's local Fourier transform `F^(0,∞')`

Statements of Laumon 1987, Théorème (2.4.3)(i) b)–c) and (ii) b), with (2.5.4)–(2.5.6),
pp. 163–169: the two composites of `F^(0,∞')` with the exchanged transform `F^(∞',0)`, corrected
by the coordinate reflection and the Tate twist `(1)`, are the identity, the second on inputs
whose slopes are all `< 1`; every slope of `F^(0,∞')(V)` is `< 1`; and `F^(0,∞')` is an
equivalence onto the lisse sheaves with all slopes `< 1`, identifying irreducible objects.
The coordinate reflection `t ↦ -t` of the end traits is constructed from the universal property
of the end ring as a henselization.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

open LocalNumerical

section Reflection

variable (k : Type u) [Field k]

open Polynomial IsLocalRing

/-- For `z` in the maximal ideal of the end ring, the map `k[x] → endRing k`, `x ↦ z`, over the
constants pulls the maximal ideal back to `(x)`. -/
theorem comap_eval₂RingHom_endConstantHom_maximalIdeal {z : endRing k}
    (hz : endResidue k z = 0) :
    Ideal.comap (eval₂RingHom (endConstantHom k) z) (maximalIdeal (endRing k)) =
      Ideal.span {X} := by
  have hres : (endResidue k).comp (eval₂RingHom (endConstantHom k) z) = constantCoeff := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [endResidue_endConstantHom]
    · simp [hz]
  ext p
  rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_endResidue_ne_zero,
    ne_eq, not_not, ← RingHom.comp_apply, hres, Ideal.mem_span_singleton, X_dvd_iff,
    constantCoeff_apply]

/-- The local endomorphisms of the end ring fixing the constants and sending the uniformizer
`t` to `-t`: there is exactly one (`existsUnique_endRing_hom`). -/
theorem existsUnique_endRingReflection :
    ∃! f : endRing k →+* endRing k, IsLocalHom f ∧
      f.comp (endChartCoordinate k .zero) =
        eval₂RingHom (endConstantHom k) (-endUniformizer k .zero) :=
  existsUnique_endRing_hom k (comap_eval₂RingHom_endConstantHom_maximalIdeal k
    (z := -endUniformizer k .zero)
    (by rw [RingHom.map_neg, endResidue_endUniformizer, neg_zero]))

/-- The coordinate reflection of the end ring: the unique local endomorphism that fixes the
constants and sends the uniformizer `t` to `-t`. -/
def endRingReflection : endRing k →+* endRing k :=
  (existsUnique_endRingReflection k).exists.choose

theorem endRingReflection_spec :
    IsLocalHom (endRingReflection k) ∧
      (endRingReflection k).comp (endChartCoordinate k .zero) =
        eval₂RingHom (endConstantHom k) (-endUniformizer k .zero) :=
  (existsUnique_endRingReflection k).exists.choose_spec

theorem endRingReflection_endConstantHom (c : k) :
    endRingReflection k (endConstantHom k c) = endConstantHom k c := by
  simpa [endChartCoordinate] using RingHom.congr_fun (endRingReflection_spec k).2 (C c)

theorem endRingReflection_endUniformizer :
    endRingReflection k (endUniformizer k .zero) = -endUniformizer k .zero := by
  simpa [endChartCoordinate] using RingHom.congr_fun (endRingReflection_spec k).2 X

/-- The coordinate reflection of the end ring is an involution, by the uniqueness in
`existsUnique_endRing_hom` for the map `x ↦ t`. -/
theorem endRingReflection_comp_self :
    (endRingReflection k).comp (endRingReflection k) = RingHom.id _ := by
  have := (endRingReflection_spec k).1
  have hι : Ideal.comap (endChartCoordinate k .zero) (maximalIdeal (endRing k)) =
      Ideal.span {X} :=
    comap_eval₂RingHom_endConstantHom_maximalIdeal k (endResidue_endUniformizer k .zero)
  have hC (c : k) : endChartCoordinate k .zero (C c) = endConstantHom k c :=
    eval₂_C _ _
  have hX : endChartCoordinate k .zero X = endUniformizer k .zero :=
    eval₂_X _ _
  have key : ((endRingReflection k).comp (endRingReflection k)).comp
      (endChartCoordinate k .zero) = endChartCoordinate k .zero := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, hC, endRingReflection_endConstantHom,
        endRingReflection_endConstantHom]
    · rw [RingHom.comp_apply, RingHom.comp_apply, hX, endRingReflection_endUniformizer,
        RingHom.map_neg, endRingReflection_endUniformizer, neg_neg]
  exact (existsUnique_endRing_hom k hι).unique ⟨inferInstance, key⟩
    ⟨inferInstance, RingHom.id_comp _⟩

/-- The coordinate reflection of the end ring, as a ring automorphism. -/
def endRingReflectionEquiv : endRing k ≃+* endRing k :=
  RingEquiv.ofRingHom (endRingReflection k) (endRingReflection k)
    (endRingReflection_comp_self k) (endRingReflection_comp_self k)

/-- The coordinate reflection of the end field, the extension of `endRingReflectionEquiv` to the
fraction field (`isFractionRing_endRing`). -/
def endFieldReflection : endField k ≃+* endField k :=
  IsFractionRing.ringEquivOfRingEquiv (endRingReflectionEquiv k)

/-- The coordinate reflection of the punctured end at `e`. At `0` and `0'` it is the
restriction of `x ↦ -x` or `x' ↦ -x'`; at `∞` and `∞'` it is the restriction of the same maps,
since negating `x` negates `1/x`. In every case it sends the uniformizer `t` to `-t`. -/
def puncturedEndReflection (e : FourierEnd) : puncturedEnd k e ⟶ puncturedEnd k e :=
  Spec.map (CommRingCat.ofHom (endFieldReflection k).toRingHom)

end Reflection

section EndCategories

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- Arithmetic lisse sheaves on the punctured Fourier end `e`. All punctured ends are the
spectrum of `endField k`; the label `e` records which end, and so which coordinate of the
Fourier kernels, is meant. -/
abbrev LocalFourierEndLisse (e : FourierEnd) :=
  ProEtale.LisseSheaf ℓ (puncturedEnd k e)

variable [Fintype k]

/-- The full subcategory of arithmetic lisse sheaves at the dual infinity all of whose slopes,
computed on the completed trait (`localFourierInputSlopes`), are `< 1`. -/
def endLisseSlopesLessThanOne : ObjectProperty (LocalFourierEndLisse k ℓ .dualInfinity) :=
  fun W => localFourierInputSlopes (e := .dualInfinity) W ⊆ Set.Iio 1

/-- The arithmetic lisse sheaves at the dual infinity with all slopes `< 1`, as a full
subcategory. -/
abbrev LocalFourierSlopeLisse :=
  ObjectProperty.FullSubcategory (endLisseSlopesLessThanOne k ℓ)

end EndCategories

section StalkLift

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The map of degree-zero input complexes associated to a morphism of lisse sheaves. -/
abbrev localFourierLisseInputMap {e : FourierEnd} {V V' : LocalFourierEndLisse k ℓ e}
    (g : V ⟶ V') : localFourierInput ℓ V ⟶ localFourierInput ℓ V' :=
  (DerivedCategory.singleFunctor _ 0).map
    ((ProEtale.adicSheafEquivCondensedMod ℓ _).functor.map g.hom)

variable [Fintype k] [Fact (ringChar k ≠ ℓ)] (ψ : AddChar k (PadicAlgCl ℓ))
  (φ : LocalFourierPhase) (S : LocalFourierSystem k)

/-- A functor `F` lifts the local Fourier phase `φ` on the inputs given by `I` if the
arithmetic monodromy of `F X` is identified with the raw Fourier stalk of `I X`, intertwining
the arithmetic Galois actions of the system `S`, naturally for the maps of Fourier stalks
induced by the morphisms of inputs. -/
def IsLocalFourierLisseLift {e₁ e₂ : FourierEnd} {C : Type v} [Category.{w} C]
    (I : C ⥤ LocalFourierEndLisse k ℓ e₁) (F : C ⥤ LocalFourierEndLisse k ℓ e₂) : Prop :=
  ∃ θ : ∀ X : C,
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (F.obj X)) ≃ₗ[PadicAlgCl ℓ]
        (localFourierStalkScalars ℓ).obj (localFourierStalk ℓ ψ φ (localFourierInput ℓ (I.obj X))),
    (∀ X, IsLocalFourierStalkIdentification ℓ
      (localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ (I.obj X)))
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (F.obj X)) (θ X)) ∧
    ∀ (X Y : C) (g : X ⟶ Y) x,
      θ Y (lisseStalkMap ℓ (endField k) (endGenericClosure k) (F.map g) x) =
        ((localFourierStalkScalars ℓ).map
          (localFourierStalkMap ℓ ψ φ S (localFourierLisseInputMap ℓ (I.map g)))).hom (θ X x)

end StalkLift

section TateCorrection

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The arithmetic Tate line `ℚ̄_ℓ(1)` on the punctured end `e` (`ProEtale.tateTwist` with
exponent `1`), lisse because the end lies over `Spec k`, where `ℓ` is invertible. -/
def localFourierEndTateLine (e : FourierEnd) : LocalFourierEndLisse k ℓ e := by
  haveI : NeZero (ℓ : k) := ProEtale.CondensedRing.neZero_natCast_of_ringChar_ne ℓ
  exact ⟨(ProEtale.adicSheafEquivCondensedMod ℓ (puncturedEnd k e)).inverse.obj
      (ProEtale.tateTwist (puncturedEnd k e) ℓ 1),
    ProEtale.isAdicLisseSheaf_inverse_obj_of_isLocallyFree
      (ProEtale.isLocallyFree_tateTwist ℓ (puncturedEndToBase k e) 1)⟩

/-- The correction `W ↦ a^* W (1)` at the end `e`: pull back along the coordinate reflection
`puncturedEndReflection` and tensor with the Tate line `ℚ̄_ℓ(1)`. -/
def localFourierReflectionTateFunctor (e : FourierEnd) :
    LocalFourierEndLisse k ℓ e ⥤ LocalFourierEndLisse k ℓ e :=
  let a := puncturedEndReflection k e
  let line := localFourierEndTateLine (k := k) ℓ e
  let correction := ProEtale.adicUpperStar ℓ a ⋙ CategoryTheory.Mod.tensorLeft line.obj
  { obj V := fieldLisseTensor ℓ (V.upperStar ℓ a) line
    map g := ObjectProperty.homMk (correction.map g.hom)
    map_id V := by
      apply ObjectProperty.hom_ext
      exact correction.map_id V.obj
    map_comp g h := by
      apply ObjectProperty.hom_ext
      exact correction.map_comp g.hom h.hom }

end TateCorrection

/-- **Left composition with the inverse transform** (Laumon (2.5.6), p. 169).
For a nontrivial `ψ` and every compatible system `S`, `F^(0,∞')` and the exchanged transform
`F^(∞',0)` (the phase `(∞,0')` with the two lines exchanged) have lisse lifts `F` and `G` on all
arithmetic lisse inputs, and `a^* G(F(V))(1) ≅ V` naturally in `V`, where `a` is the coordinate
reflection of the punctured origin trait. -/
def LocalFourierLeftCompositionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → ∀ S : LocalFourierSystem k,
    ∃ (F : LocalFourierEndLisse k ℓ .zero ⥤ LocalFourierEndLisse k ℓ .dualInfinity)
      (G : LocalFourierEndLisse k ℓ .dualInfinity ⥤ LocalFourierEndLisse k ℓ .zero),
      IsLocalFourierLisseLift ℓ ψ .zeroInfinity S (𝟭 _) F ∧
        IsLocalFourierLisseLift ℓ ψ .infinityZero S (𝟭 _) G ∧
        Nonempty ((F ⋙ G ⋙ localFourierReflectionTateFunctor ℓ .zero) ≅ 𝟭 _)

/-- **Exchanged composition with the inverse transform** (Laumon (2.5.6), p. 169).
For a nontrivial `ψ` and every compatible system `S`, `F^(0,∞')` has a lisse lift `F` on all
arithmetic lisse inputs, the exchanged transform `F^(∞',0)` has a lisse lift `G` on the inputs
at the dual infinity with all slopes `< 1`, and `a'^* F(G(W))(1) ≅ W` naturally in such `W`,
where `a'` is the coordinate reflection of the punctured dual infinity trait. -/
def LocalFourierExchangedCompositionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → ∀ S : LocalFourierSystem k,
    ∃ (F : LocalFourierEndLisse k ℓ .zero ⥤ LocalFourierEndLisse k ℓ .dualInfinity)
      (G : LocalFourierSlopeLisse k ℓ ⥤ LocalFourierEndLisse k ℓ .zero),
      IsLocalFourierLisseLift ℓ ψ .zeroInfinity S (𝟭 _) F ∧
        IsLocalFourierLisseLift ℓ ψ .infinityZero S
          (ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ)) G ∧
        Nonempty ((G ⋙ F ⋙ localFourierReflectionTateFunctor ℓ .dualInfinity) ≅
          ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ))

/-- **Slope bound for `F^(0,∞')`** (Laumon (2.4.3)(i) b), p. 163, with (2.5.4)–(2.5.6),
pp. 167–169). For a nontrivial `ψ`, every compatible system `S` and every arithmetic lisse input
`V` at the origin, the local Fourier stalk `F^(0,∞')(V)` is the arithmetic monodromy of a lisse
sheaf at the dual infinity all of whose slopes are `< 1`. -/
def LocalFourierSlopeLessThanOneStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → ∀ S : LocalFourierSystem k,
    ∀ V : LocalFourierEndLisse k ℓ .zero,
      ∃ (W : LocalFourierEndLisse k ℓ .dualInfinity)
        (θ : (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) W) ≃ₗ[PadicAlgCl ℓ]
          (localFourierStalkScalars ℓ).obj (localFourierZeroInfinity ℓ ψ V)),
        IsLocalFourierStalkIdentification ℓ (localFourierZeroInfinityAction ℓ ψ S V)
          (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) W) θ ∧
        endLisseSlopesLessThanOne k ℓ W

/-- **`F^(0,∞')` is an equivalence onto slopes `< 1`** (Laumon (2.4.3)(i) b)–c), (ii) b),
p. 163, with (2.5.4)–(2.5.6), pp. 167–169). For a nontrivial `ψ` and every compatible system
`S`, there is an equivalence `e` from the arithmetic lisse sheaves at the origin onto those at
the dual infinity with all slopes `< 1` whose functor lifts `F^(0,∞')`; its inverse is naturally
isomorphic to `W ↦ a^* G(W)(1)` for a lisse lift `G` of `F^(∞',0)` on these inputs; and `e`
preserves and reflects irreducibility of the arithmetic monodromy. -/
def LocalFourierEquivalenceStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → ∀ S : LocalFourierSystem k,
    ∃ (e : LocalFourierEndLisse k ℓ .zero ≌ LocalFourierSlopeLisse k ℓ)
      (G : LocalFourierSlopeLisse k ℓ ⥤ LocalFourierEndLisse k ℓ .zero),
      IsLocalFourierLisseLift ℓ ψ .zeroInfinity S (𝟭 _)
          (e.functor ⋙ ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ)) ∧
        IsLocalFourierLisseLift ℓ ψ .infinityZero S
          (ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ)) G ∧
        Nonempty (e.inverse ≅ G ⋙ localFourierReflectionTateFunctor ℓ .zero) ∧
        ∀ V : LocalFourierEndLisse k ℓ .zero,
          Representation.IsIrreducible (fieldMonodromy ℓ (endField k) (endGenericClosure k) V) ↔
            Representation.IsIrreducible
              (fieldMonodromy ℓ (endField k) (endGenericClosure k) (e.functor.obj V).obj)

end Langlands.Henniart.Laumon
