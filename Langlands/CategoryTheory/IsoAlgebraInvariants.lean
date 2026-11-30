import Langlands.MathlibBase
import WeilConjectures.Mathlib.CategoryTheory.Preadditive.EndoFunctor
import WeilConjectures.CategoryTheory.Endofunctor.IsoAlgebraAdjunction
import WeilConjectures.CategoryTheory.Endofunctor.IsoAlgebraTwist

/-! # Invariants of algebras with invertible structure morphism and a right adjoint -/

noncomputable section

universe v u v' u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor

namespace Langlands.IsoAlgebra

section Invariants

variable (C : Type u) [Category.{v} C]

/-- An object `N` with the identity as structure isomorphism, an algebra of the identity
functor. -/
def trivial : C ⥤ IsoAlgebra (𝟭 C) where
  obj N := IsoAlgebra.mk N (Iso.refl N)
  map f := ObjectProperty.homMk ⟨f, (Category.comp_id _).trans (Category.id_comp _).symm⟩

variable {C}

/-- The automorphism of the underlying object of an algebra of the identity functor. -/
def aut (K : IsoAlgebra (𝟭 C)) : K.carrier ⟶ K.carrier :=
  K.obj.str

/-- Morphisms of algebras of the identity functor commute with the automorphisms `aut`. -/
@[reassoc]
lemma comm_aut {K K' : IsoAlgebra (𝟭 C)} (φ : K ⟶ K') : φ.hom.f ≫ aut K' = aut K ≫ φ.hom.f :=
  φ.hom.h

@[simp]
lemma trivial_obj_carrier (N : C) : ((trivial C).obj N).carrier = N :=
  rfl

@[simp]
lemma aut_trivial_obj (N : C) : aut ((trivial C).obj N) = 𝟙 N :=
  rfl

@[simp]
lemma trivial_map_hom_f {N N' : C} (f : N ⟶ N') : ((trivial C).map f).hom.f = f :=
  rfl

/-- The functor `trivial` is additive. -/
instance [Preadditive C] : (trivial C).Additive where
  map_add := IsoAlgebra.hom_ext rfl

variable (C) [HasEqualizers C]

/-- The invariants of an automorphism: an algebra `(N, α : N ≅ N)` of the identity functor is sent
to the equalizer of `α` and the identity of `N`. -/
def invariants : IsoAlgebra (𝟭 C) ⥤ C where
  obj K := equalizer (aut K) (𝟙 K.carrier)
  map {K K'} φ := equalizer.lift (equalizer.ι _ _ ≫ φ.hom.f) (by
    rw [Category.assoc, comm_aut, ← Category.assoc, equalizer.condition]
    simp)
  map_id K := equalizer.hom_ext (by simp)
  map_comp φ ψ := equalizer.hom_ext (by simp)

variable {C}

@[simp]
lemma invariants_obj (K : IsoAlgebra (𝟭 C)) :
    (invariants C).obj K = equalizer (aut K) (𝟙 K.carrier) :=
  rfl

/-- The morphism of invariants induced by a morphism of algebras, composed with the inclusion. -/
@[reassoc (attr := simp)]
lemma invariants_map_ι {K K' : IsoAlgebra (𝟭 C)} (φ : K ⟶ K') :
    (invariants C).map φ ≫ equalizer.ι _ _ = equalizer.ι _ _ ≫ φ.hom.f :=
  equalizer.lift_ι _ _

/-- Morphisms from a trivial algebra `(N, 𝟙)` to `(M, α)` are the morphisms `f : N ⟶ M` with
`f ≫ α = f`, that is the morphisms `N ⟶ equalizer α 𝟙`. -/
def trivialHomEquiv (N : C) (K : IsoAlgebra (𝟭 C)) :
    ((trivial C).obj N ⟶ K) ≃ (N ⟶ equalizer (aut K) (𝟙 K.carrier)) where
  toFun φ := equalizer.lift φ.hom.f
    ((comm_aut φ).trans ((Category.id_comp _).trans (Category.comp_id _).symm))
  invFun g := ObjectProperty.homMk ⟨g ≫ equalizer.ι _ _,
    ((Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) (equalizer.condition (aut K) (𝟙 K.carrier))).trans
        ((congrArg (g ≫ ·) (Category.comp_id _)).trans (Category.id_comp _).symm)))⟩
  left_inv _ := IsoAlgebra.hom_ext (equalizer.lift_ι _ _)
  right_inv _ := equalizer.hom_ext (equalizer.lift_ι _ _)

@[reassoc (attr := simp)]
lemma trivialHomEquiv_apply_ι (N : C) (K : IsoAlgebra (𝟭 C)) (φ : (trivial C).obj N ⟶ K) :
    trivialHomEquiv N K φ ≫ equalizer.ι _ _ = φ.hom.f :=
  equalizer.lift_ι _ _

@[simp]
lemma trivialHomEquiv_symm_apply_hom_f (N : C) (K : IsoAlgebra (𝟭 C))
    (g : N ⟶ equalizer (aut K) (𝟙 K.carrier)) :
    ((trivialHomEquiv N K).symm g).hom.f = g ≫ equalizer.ι _ _ :=
  rfl

variable (C)

/-- The functor `trivial` is left adjoint to the invariants, by `trivialHomEquiv`. -/
def trivialInvariantsAdjunction : trivial C ⊣ invariants C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := trivialHomEquiv
      homEquiv_naturality_left_symm f g := IsoAlgebra.hom_ext (Category.assoc _ _ _)
      homEquiv_naturality_right {N K K'} f g := equalizer.hom_ext (by
        refine (trivialHomEquiv_apply_ι N K' (f ≫ g)).trans ?_
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine Eq.trans ?_ (congrArg (trivialHomEquiv N K f ≫ ·) (invariants_map_ι g).symm)
        exact (congrArg (· ≫ g.hom.f) (trivialHomEquiv_apply_ι N K f).symm).trans
          (Category.assoc _ _ _)) }

/-- The invariants are additive, as a right adjoint of the additive functor `trivial`. -/
instance [Preadditive C] : (invariants C).Additive :=
  (trivialInvariantsAdjunction C).right_adjoint_additive

end Invariants

section FixedStructure

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {L : C ⥤ D} {T : D ⥤ D} (e : L ⋙ T ≅ L)

/-- The algebras `(L N, e_N : T (L N) ≅ L N)` of `T` given by a functor `L` and an isomorphism
`e : L ⋙ T ≅ L`. -/
def ofCompIso : C ⥤ IsoAlgebra T where
  obj N := IsoAlgebra.mk (L.obj N) (e.app N)
  map f := ObjectProperty.homMk ⟨L.map f, e.hom.naturality f⟩

@[simp]
lemma ofCompIso_obj_carrier (N : C) : ((ofCompIso e).obj N).carrier = L.obj N :=
  rfl

@[simp]
lemma ofCompIso_obj_obj_str (N : C) : ((ofCompIso e).obj N).obj.str = e.hom.app N :=
  rfl

@[simp]
lemma ofCompIso_map_hom_f {N N' : C} (f : N ⟶ N') : ((ofCompIso e).map f).hom.f = L.map f :=
  rfl

/-- The isomorphism `e : L ⋙ T ≅ L` as an exchange isomorphism `L ⋙ T ≅ 𝟭 C ⋙ L` of `L` between
the identity functor of `C` and `T`. -/
def exchangeIso : L ⋙ T ≅ 𝟭 C ⋙ L :=
  e ≪≫ L.leftUnitor.symm

/-- `ofCompIso e` is the functor `trivial` followed by the transport `IsoAlgebra.mapOfNatIso`
along `L` and `exchangeIso e`. -/
def ofCompIsoIso : ofCompIso e ≅ trivial C ⋙ IsoAlgebra.mapOfNatIso (exchangeIso e) :=
  NatIso.ofComponents
    (fun N ↦ IsoAlgebra.isoMk (Iso.refl _) (by
      change T.map (𝟙 _) ≫ ((e.hom.app N ≫ 𝟙 _) ≫ L.map (𝟙 N)) = e.hom.app N ≫ 𝟙 _
      simp))
    (fun f ↦ IsoAlgebra.hom_ext (by
      change L.map f ≫ 𝟙 _ = 𝟙 _ ≫ L.map f
      simp))

variable {R : D ⥤ C} (adj : L ⊣ R) [T.IsEquivalence] [HasEqualizers C]

/-- A right adjoint of `ofCompIso e`, for an adjunction `L ⊣ R` and an autoequivalence `T`: an
algebra `(M, φ)` of `T` is sent to the invariants of the automorphism of `R M` obtained from `φ`
and the mate `R ⋙ 𝟭 C ≅ T ⋙ R` of the inverse of `exchangeIso e`. -/
def ofCompIsoRightAdjoint : IsoAlgebra T ⥤ C :=
  IsoAlgebra.mapOfNatIso (IsoAlgebra.mateIso adj (exchangeIso e)) ⋙ invariants C

/-- The adjunction `ofCompIso e ⊣ ofCompIsoRightAdjoint e adj`, composed of
`trivialInvariantsAdjunction` and the lift `IsoAlgebra.mapOfNatIsoAdjunction` of `L ⊣ R`. -/
def ofCompIsoAdjunction : ofCompIso e ⊣ ofCompIsoRightAdjoint e adj :=
  ((trivialInvariantsAdjunction C).comp
    (IsoAlgebra.mapOfNatIsoAdjunction adj (exchangeIso e) (IsoAlgebra.mateIso adj (exchangeIso e))
      (IsoAlgebra.mateEquiv_natTrans_eq_mateIso_hom adj (exchangeIso e)))).ofNatIsoLeft
    (ofCompIsoIso e).symm

/-- The right adjoint `ofCompIsoRightAdjoint e adj` is additive. -/
instance [Preadditive C] [Preadditive D] [T.Additive] [R.Additive] :
    (ofCompIsoRightAdjoint e adj).Additive := by
  dsimp only [ofCompIsoRightAdjoint]
  infer_instance

end FixedStructure

end Langlands.IsoAlgebra
