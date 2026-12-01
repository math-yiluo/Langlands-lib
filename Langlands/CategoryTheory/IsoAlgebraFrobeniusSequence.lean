import Langlands.MathlibBase
import Langlands.CategoryTheory.IsoAlgebraInvariantsAcyclic
import Langlands.CategoryTheory.TriangulatedAdjunctionUnitIso
import Langlands.Cohomology.RightDerivedSequence

/-! # Extensions of objects with an exact Frobenius sequence

Let `L ⊣ R` be an adjunction between abelian categories, `T` an additive autoequivalence of the
target of `L` and `e : L ⋙ T ≅ L`. For an object `N`, the algebra `ofCompIso e N = (L N, e_N)`
of `T` gives the automorphism `ψ = transportAut e adj (ofCompIso e N)` of `R (L N)`, and the
Frobenius sequence `0 ⟶ N ⟶ R (L N) ⟶ R (L N) ⟶ 0` with second map `ψ - 𝟙`.
`Langlands.IsoAlgebra.frobeniusSequence e adj` is the property of `N` that this sequence is
exact (the unit of `ofCompIsoAdjunction e adj` is invertible at `N` and `ψ - 𝟙` is an
epimorphism) and that `L N` is `R`-acyclic. If `L` is exact, this property contains the zero
objects and is closed under isomorphisms and extensions.

The file also proves that `F`-acyclic objects are closed under extensions and the cokernel
part of the snake lemma for an endomorphism of a short exact sequence.
-/

noncomputable section

universe v u v' u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor

namespace CategoryTheory.ShortComplex.ShortExact

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [HasInjectiveResolutions C]
  [Abelian D] (F : C ⥤ D) [F.Additive] {S : ShortComplex C} (hS : S.ShortExact)

include hS in
/-- `F`-acyclic objects are closed under extensions, by exactness of
`R^q F S.X₁ ⟶ R^q F S.X₂ ⟶ R^q F S.X₃` for `q > 0`. -/
lemma rightAcyclic_X₂ (h₁ : F.rightAcyclic S.X₁) (h₃ : F.rightAcyclic S.X₃) :
    F.rightAcyclic S.X₂ := by
  have := enoughInjectives_of_hasInjectiveResolutions (C := C)
  let _ := HasDerivedCategory.standard C
  let _ := HasDerivedCategory.standard D
  exact fun q ↦ (Langlands.Cohomology.DerivedPlus.rightDerived_exact₂ F hS (q + 1)).isZero_X₂
    ((h₁ q).eq_of_src _ _) ((h₃ q).eq_of_tgt _ _)

end CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [HasInjectiveResolutions C]
  [Abelian D] (F : C ⥤ D) [F.Additive]

instance : F.rightAcyclic.IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ := hS.rightAcyclic_X₂ F h₁ h₃

end CategoryTheory.Functor

namespace Langlands.IsoAlgebra

section Snake

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **Snake lemma, cokernel part.** Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence with
endomorphisms `a₁, a₂, a₃` of its terms commuting with its maps. If `a₁` and `a₃` are
epimorphisms, then so is `a₂`. -/
lemma _root_.CategoryTheory.ShortComplex.ShortExact.epi_of_epi_of_comm {S : ShortComplex C}
    (hS : S.ShortExact) {a₁ : S.X₁ ⟶ S.X₁} {a₂ : S.X₂ ⟶ S.X₂} {a₃ : S.X₃ ⟶ S.X₃}
    (h₁₂ : S.f ≫ a₂ = a₁ ≫ S.f) (h₂₃ : S.g ≫ a₃ = a₂ ≫ S.g) [Epi a₁] [Epi a₃] : Epi a₂ := by
  have := hS.epi_g
  rw [epi_iff_surjective_up_to_refinements]
  intro A y
  obtain ⟨A₁, π₁, hπ₁, z₃, hz₃⟩ := surjective_up_to_refinements_of_epi a₃ (y ≫ S.g)
  obtain ⟨A₂, π₂, hπ₂, z₂, hz₂⟩ := surjective_up_to_refinements_of_epi S.g z₃
  have h₀ : (π₂ ≫ π₁ ≫ y - z₂ ≫ a₂) ≫ S.g = 0 := by
    calc (π₂ ≫ π₁ ≫ y - z₂ ≫ a₂) ≫ S.g = π₂ ≫ (π₁ ≫ y ≫ S.g) - z₂ ≫ (a₂ ≫ S.g) := by
          simp only [Preadditive.sub_comp, Category.assoc]
      _ = (π₂ ≫ z₃) ≫ a₃ - (z₂ ≫ S.g) ≫ a₃ := by
          rw [hz₃, ← h₂₃]
          simp only [Category.assoc]
      _ = 0 := by rw [hz₂, sub_self]
  obtain ⟨A₃, π₃, hπ₃, w₁, hw₁⟩ := hS.exact.exact_up_to_refinements _ h₀
  obtain ⟨A₄, π₄, hπ₄, v₁, hv₁⟩ := surjective_up_to_refinements_of_epi a₁ w₁
  refine ⟨A₄, π₄ ≫ π₃ ≫ π₂ ≫ π₁, inferInstance, π₄ ≫ π₃ ≫ z₂ + v₁ ≫ S.f, ?_⟩
  have h₁ : (v₁ ≫ S.f) ≫ a₂ = π₄ ≫ π₃ ≫ (π₂ ≫ π₁ ≫ y - z₂ ≫ a₂) := by
    rw [Category.assoc, h₁₂, ← Category.assoc, ← hv₁, Category.assoc, ← hw₁]
  rw [Preadditive.add_comp, h₁, Preadditive.comp_sub, Preadditive.comp_sub]
  simp only [Category.assoc]
  abel

/-- In a short exact sequence `0 ⟶ K₁ ⟶ K₂ ⟶ K₃ ⟶ 0` of algebras of the identity functor, if
`aut - 𝟙` is an epimorphism on `K₁` and on `K₃`, then it is one on `K₂`. This is the part
`coker (aut K₁ - 𝟙) ⟶ coker (aut K₂ - 𝟙) ⟶ coker (aut K₃ - 𝟙)` of the snake lemma. -/
lemma epi_aut_sub_id_X₂ {S : ShortComplex (IsoAlgebra (𝟭 C))} (hS : S.ShortExact)
    [Epi (aut S.X₁ - 𝟙 S.X₁.carrier)] [Epi (aut S.X₃ - 𝟙 S.X₃.carrier)] :
    Epi (aut S.X₂ - 𝟙 S.X₂.carrier) :=
  (shortExact_underlying hS).epi_of_epi_of_comm (comm_aut_sub_id S.f) (comm_aut_sub_id S.g)

/-- If `aut K - 𝟙` is an epimorphism and `K ≅ K'`, then `aut K' - 𝟙` is an epimorphism. -/
lemma epi_aut_sub_id_of_iso {K K' : IsoAlgebra (𝟭 C)} (φ : K ≅ K')
    [Epi (aut K - 𝟙 K.carrier)] : Epi (aut K' - 𝟙 K'.carrier) := by
  have : IsIso φ.hom.hom.f := (Endofunctor.IsoAlgebra.forget (𝟭 C)).map_isIso φ.hom
  have : Epi (φ.hom.hom.f ≫ (aut K' - 𝟙 K'.carrier)) := by
    rw [comm_aut_sub_id]
    exact epi_comp _ _
  exact epi_of_epi φ.hom.hom.f _

end Snake

section FixedStructure

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {L : C ⥤ D} {T : D ⥤ D} (e : L ⋙ T ≅ L)

/-- The functor `ofCompIso e` is additive if `L` is. -/
instance [T.Additive] [L.Additive] : (ofCompIso e).Additive where
  map_add {_ _ f g} := IsoAlgebra.hom_ext
    ((L.map_add (f := f) (g := g)).trans
      ((Endofunctor.IsoAlgebra.forget T).map_add (f := (ofCompIso e).map f)
        (g := (ofCompIso e).map g)).symm)

variable {R : D ⥤ C} (adj : L ⊣ R) [T.IsEquivalence] [T.Additive] [R.Additive]
  [HasInjectiveResolutions D]

/-- The objects `N` of `C` whose Frobenius sequence
`0 ⟶ N ⟶ R (L N) ⟶ R (L N) ⟶ 0` (second map `transportAut e adj - 𝟙`) is exact and with `L N`
acyclic for `R`: the unit `N ⟶ ofCompIsoRightAdjoint e adj (ofCompIso e N)` of
`ofCompIsoAdjunction e adj` is an isomorphism, `transportAut e adj (ofCompIso e N) - 𝟙` is an
epimorphism, and `(R.rightDerived q).obj (L N) = 0` for `q > 0`. -/
def frobeniusSequence : ObjectProperty C := fun N ↦
  Langlands.Adjunction.unitIsoLocus (ofCompIsoAdjunction e adj) N ∧
    TransportAutSubIdEpi e adj ((ofCompIso e).obj N) ∧ R.rightAcyclic (L.obj N)

omit [T.Additive] in
lemma frobeniusSequence_iff (N : C) :
    frobeniusSequence e adj N ↔
      Langlands.Adjunction.unitIsoLocus (ofCompIsoAdjunction e adj) N ∧
        TransportAutSubIdEpi e adj ((ofCompIso e).obj N) ∧ R.rightAcyclic (L.obj N) :=
  Iff.rfl

instance : (frobeniusSequence e adj).IsClosedUnderIsomorphisms where
  of_iso {N N'} i h := by
    refine ⟨(Langlands.Adjunction.unitIsoLocus _).prop_of_iso i h.1, ?_,
      R.rightAcyclic.prop_of_iso (L.mapIso i) h.2.2⟩
    let P := IsoAlgebra.mapOfNatIso (IsoAlgebra.mateIso adj (exchangeIso e))
    have : Epi (aut (P.obj ((ofCompIso e).obj N)) - 𝟙 (P.obj ((ofCompIso e).obj N)).carrier) :=
      h.2.1
    exact epi_aut_sub_id_of_iso (P.mapIso ((ofCompIso e).mapIso i))

/-- Zero objects have an exact Frobenius sequence: all its terms are zero. -/
lemma frobeniusSequence_of_isZero {N : C} (hN : IsZero N) : frobeniusSequence e adj N := by
  have : L.Additive := adj.left_adjoint_additive
  have hLN : IsZero (L.obj N) := L.map_isZero hN
  have hRLN : IsZero (R.obj (L.obj N)) := R.map_isZero hLN
  let P := IsoAlgebra.mapOfNatIso (IsoAlgebra.mateIso adj (exchangeIso e))
  let K := P.obj ((ofCompIso e).obj N)
  have hK : IsZero K.carrier := hRLN
  have hG : IsZero ((ofCompIso e ⋙ ofCompIsoRightAdjoint e adj).obj N) :=
    (ofCompIso e ⋙ ofCompIsoRightAdjoint e adj).map_isZero hN
  have hepi : Epi (aut K - 𝟙 K.carrier) := hK.epi _
  exact ⟨(Langlands.Adjunction.unitIsoLocus_iff _ _).2
    (isIso_of_source_target_iso_zero _ hN.isoZero hG.isoZero), hepi,
    R.rightAcyclic.prop_of_isZero hLN⟩

instance : (frobeniusSequence e adj).ContainsZero where
  exists_zero := ⟨_, isZero_zero C, frobeniusSequence_of_isZero e adj (isZero_zero C)⟩

variable [PreservesFiniteLimits L]

/-- **Extensions.** The objects with an exact Frobenius sequence and `R`-acyclic image under
`L` are closed under extensions: the image under `L` of a short exact sequence is short exact
(`L` is exact), `R`-acyclicity is closed under extensions, and the snake lemma for `aut - 𝟙`
together with the five lemma for the unit give the rest. -/
theorem frobeniusSequence_X₂ {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : frobeniusSequence e adj S.X₁) (h₃ : frobeniusSequence e adj S.X₃) :
    frobeniusSequence e adj S.X₂ := by
  have := adj.leftAdjoint_preservesColimits
  have := adj.rightAdjoint_preservesLimits
  have : L.Additive := adj.left_adjoint_additive
  have := hS.mono_f
  have := hS.epi_g
  have hL : (S.map L).ShortExact := hS.map L
  have hac : R.rightAcyclic (L.obj S.X₂) := hL.rightAcyclic_X₂ R h₁.2.2 h₃.2.2
  let P := IsoAlgebra.mapOfNatIso (IsoAlgebra.mateIso adj (exchangeIso e))
  let S' := (S.map (ofCompIso e)).map P
  have hS' : S'.ShortExact :=
    shortExact_of_shortExact_map_forget (hL.map_of_rightAcyclic h₁.2.2)
  have : Epi (aut S'.X₁ - 𝟙 S'.X₁.carrier) := h₁.2.1
  have : Epi (aut S'.X₃ - 𝟙 S'.X₃.carrier) := h₃.2.1
  have hepi : Epi (aut S'.X₂ - 𝟙 S'.X₂.carrier) := epi_aut_sub_id_X₂ hS'
  refine ⟨?_, hepi, hac⟩
  have : PreservesLimitsOfSize.{0, 0} (invariants C) :=
    (trivialInvariantsAdjunction C).rightAdjoint_preservesLimits
  have hinv : (S'.map (invariants C)).ShortExact := by
    have := hS'.mono_f
    have hm : Mono ((invariants C).map S'.f) := (invariants C).map_mono S'.f
    exact ShortComplex.ShortExact.mk'
      (hS'.exact.map_of_mono_of_preservesKernel _ inferInstance inferInstance) hm
      (epi_invariants_map_g hS')
  let φ : S ⟶ S'.map (invariants C) :=
    { τ₁ := (ofCompIsoAdjunction e adj).unit.app S.X₁
      τ₂ := (ofCompIsoAdjunction e adj).unit.app S.X₂
      τ₃ := (ofCompIsoAdjunction e adj).unit.app S.X₃
      comm₁₂ := ((ofCompIsoAdjunction e adj).unit.naturality S.f).symm
      comm₂₃ := ((ofCompIsoAdjunction e adj).unit.naturality S.g).symm }
  have : IsIso φ.τ₁ := (Langlands.Adjunction.unitIsoLocus_iff _ _).1 h₁.1
  have : IsIso φ.τ₃ := (Langlands.Adjunction.unitIsoLocus_iff _ _).1 h₃.1
  exact (Langlands.Adjunction.unitIsoLocus_iff _ _).2
    (ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ hS hinv)

instance : (frobeniusSequence e adj).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ := frobeniusSequence_X₂ e adj hS h₁ h₃

end FixedStructure

end Langlands.IsoAlgebra
