import Langlands.MathlibBase
import Langlands.CategoryTheory.IsoAlgebraFrobeniusSequenceTransfer

/-! # Transfer of the Frobenius sequence along a lifted adjunction

Let `adj : L ⊣ R` with `e : L ⋙ T ≅ L` and `adj' : L' ⊣ R'` with `e' : L' ⋙ T' ≅ L'` be two
data as in `Langlands.IsoAlgebra.frobeniusSequence`, and let `I ⊣ Iₛ` and `J ⊣ Jₛ` be adjunctions
between their sources and their targets. Suppose `J ⊣ Jₛ` lifts to algebras along exchange
isomorphisms `γ'` and `γ`, and `ζ : I ⋙ L' ≅ L ⋙ J` is compatible with `e`, `e'` and `γ'`.
`Langlands.IsoAlgebra.frobeniusSequence_map_of_lift` then transfers `frobeniusSequence e' adj'`
from `N` to `frobeniusSequence e adj` at `Iₛ N`. It needs `Iₛ` exact, the unit of `J ⊣ Jₛ`
invertible at `L (Iₛ N)`, the counit of `I ⊣ Iₛ` invertible at `N`, and the transfer of
acyclicity.

The comparison `R (L (Iₛ N)) ≅ Iₛ (R' (L' N))` is the underlying isomorphism of a morphism of
automorphisms, `Langlands.IsoAlgebra.liftMap`. That morphism is built from the conjugate of the
lift of `ζ` along the composite adjunctions
`(exchLift e ⊣ exchLiftRight e adj) ∘ (mapOfNatIso γ' ⊣ mapOfNatIso γ)` and
`(liftId I ⊣ liftIdRight adjI) ∘ (exchLift e' ⊣ exchLiftRight e' adj')`.
So it intertwines the Frobenius automorphisms. Its compatibility with the units
(`Langlands.IsoAlgebra.unit_liftMap`) follows from the defining property of conjugates and a
triangle identity.
-/

noncomputable section

universe v u v' u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor

namespace Langlands.IsoAlgebra

lemma mapOfNatIso_obj_str_hom {C : Type*} [Category* C] {D : Type*} [Category* D] {F : C ⥤ C}
    {G : D ⥤ D} {L : C ⥤ D} (e : L ⋙ G ≅ F ⋙ L) (K : IsoAlgebra F) :
    ((IsoAlgebra.mapOfNatIso e).obj K).str.hom = e.hom.app K.carrier ≫ L.map K.str.hom := by
  rw [IsoAlgebra.mapOfNatIso_obj_str]
  rfl

lemma ofCompIso_obj_str_hom {C : Type*} [Category* C] {D : Type*} [Category* D] {L : C ⥤ D}
    {T : D ⥤ D} (e : L ⋙ T ≅ L) (N : C) : ((ofCompIso e).obj N).str.hom = e.hom.app N :=
  rfl

section IdLift

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {F : C ⥤ D} {G : D ⥤ C}
  (adj : F ⊣ G)

/-- The exchange isomorphism `F ⋙ 𝟭 ≅ 𝟭 ⋙ F` given by the unitors. -/
def idExchange (F : C ⥤ D) : F ⋙ 𝟭 D ≅ 𝟭 C ⋙ F :=
  F.rightUnitor ≪≫ F.leftUnitor.symm

lemma mateIso_idExchange_hom_app (M : D) :
    (IsoAlgebra.mateIso adj (idExchange F)).hom.app M = 𝟙 _ := by
  simp [IsoAlgebra.mateIso, idExchange, mateEquiv]

/-- The lift `IsoAlgebra (𝟭 C) ⥤ IsoAlgebra (𝟭 D)` of `F`, applying `F` to an automorphism. -/
abbrev liftId (F : C ⥤ D) : IsoAlgebra (𝟭 C) ⥤ IsoAlgebra (𝟭 D) :=
  IsoAlgebra.mapOfNatIso (idExchange F)

/-- The lift of `G` along `adj`. -/
abbrev liftIdRight : IsoAlgebra (𝟭 D) ⥤ IsoAlgebra (𝟭 C) :=
  IsoAlgebra.mapOfNatIso (IsoAlgebra.mateIso adj (idExchange F))

/-- The lift of `adj` to automorphisms. -/
def liftIdAdjunction : liftId F ⊣ liftIdRight adj :=
  IsoAlgebra.mapOfNatIsoAdjunction adj (idExchange F) (IsoAlgebra.mateIso adj (idExchange F))
    (IsoAlgebra.mateEquiv_natTrans_eq_mateIso_hom adj (idExchange F))

lemma aut_liftIdRight_obj [Preadditive C] (K : IsoAlgebra (𝟭 D)) :
    aut ((liftIdRight adj).obj K) = G.map (aut K) := by
  rw [aut_eq_str_hom, aut_eq_str_hom, IsoAlgebra.mapOfNatIso_obj_str]
  simp [mateIso_idExchange_hom_app]

end IdLift

section ExchLift

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {L : C ⥤ D} {T : D ⥤ D} (e : L ⋙ T ≅ L) {R : D ⥤ C} (adj : L ⊣ R) [T.IsEquivalence]

/-- The transport `IsoAlgebra (𝟭 C) ⥤ IsoAlgebra T` along `L` and `exchangeIso e`. -/
abbrev exchLift : IsoAlgebra (𝟭 C) ⥤ IsoAlgebra T :=
  IsoAlgebra.mapOfNatIso (exchangeIso e)

/-- The transport `IsoAlgebra T ⥤ IsoAlgebra (𝟭 C)` along `R`, whose composite with the
invariants is `ofCompIsoRightAdjoint e adj`. -/
abbrev exchLiftRight : IsoAlgebra T ⥤ IsoAlgebra (𝟭 C) :=
  IsoAlgebra.mapOfNatIso (IsoAlgebra.mateIso adj (exchangeIso e))

/-- The lift of `adj` along `exchangeIso e`. -/
def exchLiftAdjunction : exchLift e ⊣ exchLiftRight e adj :=
  IsoAlgebra.mapOfNatIsoAdjunction adj (exchangeIso e) (IsoAlgebra.mateIso adj (exchangeIso e))
    (IsoAlgebra.mateEquiv_natTrans_eq_mateIso_hom adj (exchangeIso e))

lemma transportAut_eq [Preadditive C] (K : IsoAlgebra T) :
    transportAut e adj K =
      (IsoAlgebra.mateIso adj (exchangeIso e)).hom.app K.carrier ≫ R.map K.str.hom := by
  rw [transportAut, aut_eq_str_hom, IsoAlgebra.mapOfNatIso_obj_str]
  rfl

end ExchLift

section Lift

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {L : C ⥤ D} {T : D ⥤ D} (e : L ⋙ T ≅ L) {R : D ⥤ C} (adj : L ⊣ R) [T.IsEquivalence]
  {C' : Type*} [Category* C'] {D' : Type*} [Category* D']
  {L' : C' ⥤ D'} {T' : D' ⥤ D'} (e' : L' ⋙ T' ≅ L') {R' : D' ⥤ C'} (adj' : L' ⊣ R')
  [T'.IsEquivalence]
  {I : C ⥤ C'} {Iₛ : C' ⥤ C} (adjI : I ⊣ Iₛ) {J : D ⥤ D'} {Jₛ : D' ⥤ D} (adjJ : J ⊣ Jₛ)
  (γ : Jₛ ⋙ T ≅ T' ⋙ Jₛ) (γ' : J ⋙ T' ≅ T ⋙ J)
  (hγ : mateEquiv adjJ adjJ (TwoSquare.mk _ _ _ _ γ'.inv) = γ.hom)
  (ζ : I ⋙ L' ≅ L ⋙ J)

/-- The lifted adjunction `mapOfNatIso γ' ⊣ mapOfNatIso γ` of `J ⊣ Jₛ`. -/
def weilLiftAdjunction : IsoAlgebra.mapOfNatIso γ' ⊣ IsoAlgebra.mapOfNatIso γ :=
  IsoAlgebra.mapOfNatIsoAdjunction adjJ γ' γ hγ

variable {e e' γ' ζ} in
/-- The comparison `ζ : I ⋙ L' ≅ L ⋙ J` as an isomorphism of functors to algebras of `T'`, given
its compatibility with the structures. -/
def liftComparison
    (hζ : ∀ N : C, T'.map (ζ.hom.app N) ≫
        ((IsoAlgebra.mapOfNatIso γ').obj ((ofCompIso e).obj N)).str.hom =
      ((ofCompIso e').obj (I.obj N)).str.hom ≫ ζ.hom.app N) :
    liftId I ⋙ exchLift e' ≅ exchLift e ⋙ IsoAlgebra.mapOfNatIso γ' :=
  NatIso.ofComponents (fun b ↦ ObjectProperty.isoMk _ (Algebra.isoMk (ζ.app b.carrier) (by
      have h1 := hζ b.carrier
      simp only [mapOfNatIso_obj_str_hom, ofCompIso_obj_str_hom] at h1
      have h1' : T'.map (ζ.hom.app b.carrier) ≫ γ'.hom.app (L.obj b.carrier) ≫
          J.map (e.hom.app b.carrier) = e'.hom.app (I.obj b.carrier) ≫ ζ.hom.app b.carrier := h1
      have h2' : L'.map (I.map b.str.hom) ≫ ζ.hom.app b.carrier =
          ζ.hom.app b.carrier ≫ J.map (L.map b.str.hom) := ζ.hom.naturality b.str.hom
      have key : T'.map (ζ.hom.app b.carrier) ≫ γ'.hom.app (L.obj b.carrier) ≫
          J.map (e.hom.app b.carrier ≫ L.map b.str.hom) =
          (e'.hom.app (I.obj b.carrier) ≫ L'.map (𝟙 (I.obj b.carrier) ≫ I.map b.str.hom)) ≫
            ζ.hom.app b.carrier := by
        rw [Category.id_comp, J.map_comp, ← Category.assoc (γ'.hom.app _), ← Category.assoc,
          h1']
        simp only [Category.assoc]
        rw [← h2']
      rw [← IsoAlgebra.str_hom, ← IsoAlgebra.str_hom]
      simp only [Functor.comp_obj, mapOfNatIso_obj_str_hom, exchangeIso, idExchange,
        Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.leftUnitor_inv_app,
        Functor.rightUnitor_hom_app, Category.comp_id, Iso.app_hom]
      exact key)))
    (fun f ↦ ObjectProperty.hom_ext _ (Algebra.Hom.ext (ζ.hom.naturality f.hom.f)))

variable {e e' γ' ζ} in
/-- The conjugate of `liftComparison` along the composite adjunctions: an isomorphism
`mapOfNatIso γ ⋙ exchLiftRight e adj ≅ exchLiftRight e' adj' ⋙ liftIdRight adjI` of functors
to automorphisms. -/
def liftComparisonRight
    (hζ : ∀ N : C, T'.map (ζ.hom.app N) ≫
        ((IsoAlgebra.mapOfNatIso γ').obj ((ofCompIso e).obj N)).str.hom =
      ((ofCompIso e').obj (I.obj N)).str.hom ≫ ζ.hom.app N) :
    IsoAlgebra.mapOfNatIso γ ⋙ exchLiftRight e adj ≅ exchLiftRight e' adj' ⋙ liftIdRight adjI :=
  conjugateIsoEquiv ((exchLiftAdjunction e adj).comp (weilLiftAdjunction adjJ γ γ' hγ))
    ((liftIdAdjunction adjI).comp (exchLiftAdjunction e' adj')) (liftComparison hζ)

variable {e e' γ' ζ} in
/-- The comparison morphism `R (L (Iₛ N)) ⟶ Iₛ (R' (L' N))` as a morphism of automorphisms. -/
def liftMap
    (hζ : ∀ N : C, T'.map (ζ.hom.app N) ≫
        ((IsoAlgebra.mapOfNatIso γ').obj ((ofCompIso e).obj N)).str.hom =
      ((ofCompIso e').obj (I.obj N)).str.hom ≫ ζ.hom.app N) (N : C') :
    (exchLiftRight e adj).obj ((exchLift e).obj ((liftIdRight adjI).obj ((trivial C').obj N))) ⟶
      (liftIdRight adjI).obj ((exchLiftRight e' adj').obj ((exchLift e').obj ((trivial C').obj N))) :=
  (exchLiftRight e adj).map ((weilLiftAdjunction adjJ γ γ' hγ).unit.app
      ((exchLift e).obj ((liftIdRight adjI).obj ((trivial C').obj N)))) ≫
    (liftComparisonRight adj adj' adjI adjJ γ hγ hζ).hom.app
      ((IsoAlgebra.mapOfNatIso γ').obj ((exchLift e).obj ((liftIdRight adjI).obj
        ((trivial C').obj N)))) ≫
    (liftIdRight adjI).map ((exchLiftRight e' adj').map
      ((liftComparison hζ).inv.app ((liftIdRight adjI).obj ((trivial C').obj N)) ≫
        (exchLift e').map ((liftIdAdjunction adjI).counit.app ((trivial C').obj N))))

variable {e e' γ' ζ} in
lemma unit_liftMap
    (hζ : ∀ N : C, T'.map (ζ.hom.app N) ≫
        ((IsoAlgebra.mapOfNatIso γ').obj ((ofCompIso e).obj N)).str.hom =
      ((ofCompIso e').obj (I.obj N)).str.hom ≫ ζ.hom.app N) (N : C') :
    (exchLiftAdjunction e adj).unit.app ((liftIdRight adjI).obj ((trivial C').obj N)) ≫
        liftMap adj adj' adjI adjJ γ hγ hζ N =
      (liftIdRight adjI).map ((exchLiftAdjunction e' adj').unit.app ((trivial C').obj N)) := by
  have h := unit_conjugateEquiv ((exchLiftAdjunction e adj).comp (weilLiftAdjunction adjJ γ γ' hγ))
    ((liftIdAdjunction adjI).comp (exchLiftAdjunction e' adj')) (liftComparison hζ).hom
    ((liftIdRight adjI).obj ((trivial C').obj N))
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Functor.comp_obj, Category.assoc] at h
  unfold liftMap liftComparisonRight
  rw [conjugateIsoEquiv_apply_hom, reassoc_of% h]
  simp only [← Functor.map_comp, Iso.hom_inv_id_app_assoc, Adjunction.unit_naturality]
  rw [Functor.map_comp, ← Category.assoc, Adjunction.right_triangle_components, Category.id_comp]

omit [T.IsEquivalence] in
variable {e} in
lemma exchLift_liftIdRight_trivial_str_hom (N : C') :
    ((exchLift e).obj ((liftIdRight adjI).obj ((trivial C').obj N))).str.hom =
      e.hom.app (Iₛ.obj N) := by
  rw [mapOfNatIso_obj_str_hom, mapOfNatIso_obj_str_hom, mateIso_idExchange_hom_app]
  simp [exchangeIso, trivial]

omit [T.IsEquivalence] in
variable {e} in
lemma exchLift_trivial_str_hom (N : C) :
    ((exchLift e).obj ((trivial C).obj N)).str.hom = e.hom.app N := by
  rw [mapOfNatIso_obj_str_hom]
  simp [exchangeIso, trivial]

include γ hγ in
variable {e e' γ' ζ} in
/-- **Transfer of the Frobenius sequence along a lifted adjunction.** Let `I ⊣ Iₛ` and
`J ⊣ Jₛ` be adjunctions with `Iₛ` exact, `γ'`, `γ` exchange isomorphisms of `J` and `Jₛ` with the
autoequivalences (lifting `J ⊣ Jₛ` to algebras), and `ζ : I ⋙ L' ≅ L ⋙ J` compatible with the
structures `e`, `e'` and `γ'`. If the unit of `J ⊣ Jₛ` is invertible at `L (Iₛ N)`, the counit
of `I ⊣ Iₛ` is invertible at `N`, and `R`-acyclicity of `L (Iₛ N)` follows from
`R'`-acyclicity of `L' N`, then the Frobenius sequence of `N` passes to `Iₛ N`. -/
theorem frobeniusSequence_map_of_lift [Abelian C] [Abelian D] [Abelian C'] [Abelian D']
    [R.Additive] [R'.Additive] [HasInjectiveResolutions D] [HasInjectiveResolutions D']
    [Iₛ.Additive] [PreservesFiniteLimits Iₛ] [PreservesFiniteColimits Iₛ]
    (hζ : ∀ N : C, T'.map (ζ.hom.app N) ≫
        ((IsoAlgebra.mapOfNatIso γ').obj ((ofCompIso e).obj N)).str.hom =
      ((ofCompIso e').obj (I.obj N)).str.hom ≫ ζ.hom.app N) (N : C')
    (hJ : IsIso (adjJ.unit.app (L.obj (Iₛ.obj N)))) (hI : IsIso (adjI.counit.app N))
    (hacyc : R'.rightAcyclic (L'.obj N) → R.rightAcyclic (L.obj (Iₛ.obj N)))
    (h : frobeniusSequence e' adj' N) : frobeniusSequence e adj (Iₛ.obj N) := by
  have h₁ : IsIso ((weilLiftAdjunction adjJ γ γ' hγ).unit.app
      ((exchLift e).obj ((liftIdRight adjI).obj ((trivial C').obj N)))) := by
    have : IsIso ((IsoAlgebra.forget T).map ((weilLiftAdjunction adjJ γ γ' hγ).unit.app
        ((exchLift e).obj ((liftIdRight adjI).obj ((trivial C').obj N))))) := hJ
    exact isIso_of_reflects_iso _ (IsoAlgebra.forget T)
  have h₂ : IsIso ((liftIdAdjunction adjI).counit.app ((trivial C').obj N)) := by
    have : IsIso ((IsoAlgebra.forget (𝟭 C')).map
        ((liftIdAdjunction adjI).counit.app ((trivial C').obj N))) := hI
    exact isIso_of_reflects_iso _ (IsoAlgebra.forget (𝟭 C'))
  have hΩ : IsIso (liftMap adj adj' adjI adjJ γ hγ hζ N) := by
    unfold liftMap
    infer_instance
  let θ : R.obj (L.obj (Iₛ.obj N)) ≅ Iₛ.obj (R'.obj (L'.obj N)) :=
    (IsoAlgebra.forget (𝟭 C)).mapIso (asIso (liftMap adj adj' adjI adjJ γ hγ hζ N))
  refine frobeniusSequence_map_of_iso e adj e' adj' Iₛ N θ ?_ ?_ hacyc h
  · exact congrArg (fun φ ↦ φ.hom.f) (unit_liftMap adj adj' adjI adjJ γ hγ hζ N)
  · have hc := comm_aut (liftMap adj adj' adjI adjJ γ hγ hζ N)
    have hs : aut ((exchLiftRight e adj).obj ((exchLift e).obj ((liftIdRight adjI).obj
        ((trivial C').obj N)))) = frobAut e adj (Iₛ.obj N) := by
      change transportAut e adj ((exchLift e).obj ((liftIdRight adjI).obj ((trivial C').obj N))) =
        transportAut e adj ((ofCompIso e).obj (Iₛ.obj N))
      rw [transportAut_eq, transportAut_eq, exchLift_liftIdRight_trivial_str_hom]
      rfl
    have ht : aut ((liftIdRight adjI).obj ((exchLiftRight e' adj').obj ((exchLift e').obj
        ((trivial C').obj N)))) = Iₛ.map (frobAut e' adj' N) := by
      rw [aut_liftIdRight_obj]
      change Iₛ.map (transportAut e' adj' ((exchLift e').obj ((trivial C').obj N))) =
        Iₛ.map (transportAut e' adj' ((ofCompIso e').obj N))
      rw [transportAut_eq, transportAut_eq, exchLift_trivial_str_hom]
      rfl
    rw [hs, ht] at hc
    exact hc.symm

end Lift

end Langlands.IsoAlgebra
