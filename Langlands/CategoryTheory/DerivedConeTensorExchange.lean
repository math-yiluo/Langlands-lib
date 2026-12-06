import Langlands.CategoryTheory.DerivedConeTensor
import Langlands.CategoryTheory.DerivedUnitConeTensor
import Langlands.CategoryTheory.DerivedConeExchangeWithUnit
import Langlands.CategoryTheory.DerivedConeTriangle

/-!
# Derived cone tensor comparisons and exchanges of derived cone triangles

Let `T = DerivedCone.derivedConeTriangle τ` and `T' = DerivedCone.derivedConeTriangle τ'` be the
derived cone triangles of natural transformations `τ : F ⟶ G` and `τ' : F' ⟶ G'`, related by a
square of additive functors `t`, `s` (module `Langlands.CategoryTheory.DerivedConeExchange`), and
let `d : T(X) ⊗ Λ(Y) ⟶ T(X ⊗ Y)` and `d' : T'(X') ⊗ Λ'(Y') ⟶ T'(X' ⊗ Y')` be the tensor
comparisons `derivedConeTensorHom` built from chain tensor data (module
`Langlands.CategoryTheory.DerivedConeTensor`). The main result,
`derivedConeTensorHom_exchange_hom₃`, states that on third vertices the exchange morphism of
derived cone triangles carries `d` to `d'`, when the derived comparison functors `Ls` and `Lt` are
lax monoidal compatibly with `s`, `t` and the localization functors, and the chain tensor data are
compatible with the exchange on mapping cones.
-/

noncomputable section

universe v u v' u' v₂ u₂ v₃ u₃

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedCategory

namespace Langlands.DerivedTensorCone

open DerivedCone

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [IsGrothendieckAbelian.{v'} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  {C' : Type u₂} [Category.{v₂} C'] [Abelian C'] [IsGrothendieckAbelian.{v₂} C']
  [MonoidalCategory C'] [MonoidalPreadditive C'] [MonoidalClosed C'] [BraidedCategory C']
  {D' : Type u₃} [Category.{v₃} D'] [Abelian D'] [IsGrothendieckAbelian.{v₃} D']
  [MonoidalCategory D'] [MonoidalPreadditive D'] [MonoidalClosed D'] [BraidedCategory D']

local instance hasColimitsOfSize_derivedConeTensorExchange_C : HasColimitsOfSize.{0, 0} C :=
  hasColimitsOfSizeShrink C

local instance hasColimitsOfSize_derivedConeTensorExchange_D : HasColimitsOfSize.{0, 0} D :=
  hasColimitsOfSizeShrink D

local instance hasColimitsOfSize_derivedConeTensorExchange_C' : HasColimitsOfSize.{0, 0} C' :=
  hasColimitsOfSizeShrink C'

local instance hasColimitsOfSize_derivedConeTensorExchange_D' : HasColimitsOfSize.{0, 0} D' :=
  hasColimitsOfSizeShrink D'

variable [HasDerivedCategory.{v} C] [HasDerivedCategory.{v'} D]
  [HasDerivedCategory.{v₂} C'] [HasDerivedCategory.{v₃} D']
  [Abelian.HasFunctorialFlatResolution C] [Abelian.HasFunctorialFlatResolution D]
  [Abelian.HasFunctorialFlatResolution C'] [Abelian.HasFunctorialFlatResolution D']
  {F G : C ⥤ D} [F.Additive] [G.Additive] {τ : F ⟶ G} (tt : ChainTensorData τ)
  (Λ : DerivedCategory C ⥤ DerivedCategory D)
  (e : CochainComplex.ιKFlat C ⋙ Q ⋙ Λ ≅
    CochainComplex.ιKFlat C ⋙ F.mapHomologicalComplex (.up ℤ) ⋙ Q)
  {F' G' : C' ⥤ D'} [F'.Additive] [G'.Additive] {τ' : F' ⟶ G'} (tt' : ChainTensorData τ')
  (Λ' : DerivedCategory C' ⥤ DerivedCategory D')
  (e' : CochainComplex.ιKFlat C' ⋙ Q ⋙ Λ' ≅
    CochainComplex.ιKFlat C' ⋙ F'.mapHomologicalComplex (.up ℤ) ⋙ Q)
  (t : C ⥤ C') [t.Additive] (s : D ⥤ D') [s.Additive]
  (a : F ⋙ s ⟶ t ⋙ F') (b : G ⋙ s ⟶ t ⋙ G')
  (comm : Functor.whiskerRight τ s ≫ b = a ≫ Functor.whiskerLeft t τ')
  [t.PreservesKInjectiveComplexes]
  {Lt : DerivedCategory C ⥤ DerivedCategory C'}
  (γt : Q ⋙ Lt ≅ t.mapHomologicalComplex (.up ℤ) ⋙ Q)
  {Ls : DerivedCategory D ⥤ DerivedCategory D'} [Ls.CommShift ℤ]
  (γs : Q ⋙ Ls ≅ s.mapHomologicalComplex (.up ℤ) ⋙ Q) [NatTrans.CommShift γs.hom ℤ]
  [(s.mapHomologicalComplex (.up ℤ)).LaxMonoidal] [(t.mapHomologicalComplex (.up ℤ)).LaxMonoidal]
  [Ls.LaxMonoidal] [Lt.LaxMonoidal]
  (e_ex : Λ ⋙ Ls ⟶ Lt ⋙ Λ')


section Algebra

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟]

/-- Bookkeeping for the source side of the exchange of tensor comparisons. -/
theorem exchange_lhs_aux (L : 𝒞 ⥤ 𝒟)
    {X₀ X₀' X₁ X₂ X₂' X₃ X₄ X₅ : 𝒞} {Y₀ Y₁ Y₁' Y₂ Y₂' Y₃ Y₃' Y₄ Y₅ Y₇ : 𝒟}
    {dd : X₀ ⟶ X₅} {w₁ : X₀ ⟶ X₀'} {w₂ : X₀' ⟶ X₁} {m : X₁ ⟶ X₂} {q₁ : X₂ ⟶ X₂'}
    {q₂ : X₂' ⟶ X₃} {u : X₃ ⟶ X₄} {v : X₄ ⟶ X₅}
    {μL : Y₀ ⟶ L.obj X₀} {ex : L.obj X₅ ⟶ Y₅} {z₁ : Y₅ ⟶ Y₄} {z₂ : Y₄ ⟶ Y₇}
    {ex' : L.obj X₄ ⟶ Y₄} {y : Y₄ ⟶ Y₅}
    {γ₃ : L.obj X₃ ⟶ Y₃} {r : Y₃ ⟶ Y₃'} {cu : Y₃' ⟶ Y₇}
    {γ₂ : L.obj X₂ ⟶ Y₂} {sq : Y₂ ⟶ Y₃}
    {lf : Y₀ ⟶ Y₁} {μL' : Y₁ ⟶ L.obj X₁}
    {gg : Y₁ ⟶ Y₁'} {μQ : Y₁' ⟶ Y₂'} {qμ : Y₂' ⟶ Y₂} {qall : Y₂' ⟶ Y₃'}
    (hdd : dd = w₁ ≫ w₂ ≫ (m ≫ q₁ ≫ q₂ ≫ u) ≫ v)
    (hc : L.map v ≫ ex = ex' ≫ y) (hd : y ≫ z₁ = 𝟙 _)
    (he : L.map u ≫ ex' ≫ z₂ = γ₃ ≫ r ≫ cu)
    (hf : L.map q₁ ≫ L.map q₂ ≫ γ₃ = γ₂ ≫ sq)
    (hg : μL ≫ L.map w₁ ≫ L.map w₂ = lf ≫ μL')
    (hh : μL' ≫ L.map m ≫ γ₂ = gg ≫ μQ ≫ qμ)
    (hk : qμ ≫ sq ≫ r = qall) :
    (μL ≫ L.map dd ≫ ex) ≫ z₁ ≫ z₂ = lf ≫ gg ≫ μQ ≫ qall ≫ cu := by
  have hd' : y ≫ z₁ ≫ z₂ = z₂ := by rw [← Category.assoc, hd, Category.id_comp]
  subst hdd
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hc, hd', he, reassoc_of% hf, reassoc_of% hg, reassoc_of% hh,
    reassoc_of% hk]


/-- A functor applied to a composite of three morphisms. -/
theorem map_comp₃_eq (H : 𝒞 ⥤ 𝒟) {X₀ X₁ X₂ X₃ : 𝒞} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃) :
    H.map f ≫ H.map g ≫ H.map h = H.map (f ≫ g ≫ h) := by
  rw [H.map_comp, H.map_comp]

/-- A functor applied to a composite of four morphisms. -/
theorem map_comp₄_eq (H : 𝒞 ⥤ 𝒟) {X₀ X₁ X₂ X₃ X₄ : 𝒞} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂)
    (h : X₂ ⟶ X₃) (k : X₃ ⟶ X₄) :
    H.map f ≫ H.map g ≫ H.map h ≫ H.map k = H.map (f ≫ g ≫ h ≫ k) := by
  rw [H.map_comp, H.map_comp, H.map_comp]

/-- A functor carries a commutative square to a commutative square. -/
theorem map_comp_eq_of_eq (H : 𝒞 ⥤ 𝒟) {X₀ X₁ X₂ X₃ : 𝒞} {f : X₀ ⟶ X₁} {g : X₁ ⟶ X₃}
    {h : X₀ ⟶ X₂} {k : X₂ ⟶ X₃} (w : f ≫ g = h ≫ k) : H.map f ≫ H.map g = H.map h ≫ H.map k := by
  rw [← H.map_comp, w, H.map_comp]

/-- Naturality of the third components of a natural transformation between functors to
triangles. -/
theorem hom₃_naturality [HasShift 𝒟 ℤ] {Φ Ψ : 𝒞 ⥤ Triangle 𝒟} (α : Φ ⟶ Ψ) {X Y : 𝒞}
    (f : X ⟶ Y) : (Φ.map f).hom₃ ≫ (α.app Y).hom₃ = (α.app X).hom₃ ≫ (Ψ.map f).hom₃ := by
  rw [← Pretriangulated.comp_hom₃, α.naturality, Pretriangulated.comp_hom₃]

variable [MonoidalCategory 𝒟]

/-- A commutative square `a ≫ x = x' ≫ b`, tensored on the right with a morphism `e`. -/
theorem whiskerRight_tensorHom_aux {A A' B B' E E' : 𝒟} {a : A ⟶ A'} {x : A' ⟶ B'}
    {x' : A ⟶ B} {b : B ⟶ B'} {e : E ⟶ E'} (h : a ≫ x = x' ≫ b) :
    a ▷ E ≫ (x ⊗ₘ e) = (x' ⊗ₘ e) ≫ b ▷ E' := by
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
    Category.id_comp, Category.comp_id]

/-- A commutative square `a ≫ e = e' ≫ b`, tensored on the left with a morphism `x`. -/
theorem whiskerLeft_tensorHom_aux {A B E₀ E₁ E₀' E₁' : 𝒟} {x : A ⟶ B} {a : E₀ ⟶ E₀'}
    {e : E₀' ⟶ E₁'} {e' : E₀ ⟶ E₁} {b : E₁ ⟶ E₁'} (h : a ≫ e = e' ≫ b) :
    A ◁ a ≫ (x ⊗ₘ e) = (x ⊗ₘ e') ≫ B ◁ b := by
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
    Category.id_comp, Category.comp_id]

/-- Naturality of the tensorator of a lax monoidal functor, with the tensor product of
morphisms written as two whiskerings. -/
theorem μ_map_whisker_aux [MonoidalCategory 𝒞] (L : 𝒞 ⥤ 𝒟) [L.LaxMonoidal] {A A' B B' : 𝒞}
    (f : A ⟶ A') (e : B ⟶ B') :
    Functor.LaxMonoidal.μ L A B ≫ L.map (A ◁ e) ≫ L.map (f ▷ B') =
      (L.map f ⊗ₘ L.map e) ≫ Functor.LaxMonoidal.μ L A' B' := by
  rw [← L.map_comp, ← tensorHom_def', Functor.LaxMonoidal.μ_natural]

/-- Bookkeeping for the target side of the exchange of tensor comparisons. -/
theorem exchange_rhs_aux
    {A₀ A₀' A₀'' A₁ A₂ A₃ B₀ B₀' B₀'' B₁ B₂ B₃ Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ V W₁ W₂ W₃ W₄ : 𝒟}
    {ex₀ : A₀ ⟶ A₁} {ee : B₀ ⟶ B₁} {dd' : A₁ ⊗ B₁ ⟶ Z₁} {tμ : Z₁ ⟶ Z₂}
    {z₁ : Z₂ ⟶ Z₅} {z₂ : Z₅ ⟶ Z₆}
    {tγγ : Z₁ ⟶ Z₃} {tμQ : Z₃ ⟶ Z₄} {tQμ : Z₄ ⟶ Z₆}
    {tγ₃ : A₁ ⟶ A₂} {Λγ : B₁ ⟶ B₂} {dd'' : A₂ ⊗ B₂ ⟶ Z₃}
    {e' : B₂ ⟶ B₃} {fac' : A₂ ⟶ A₃} {μQ'' : A₃ ⊗ B₃ ⟶ W₁} {qi' : W₁ ⟶ W₂} {qc' : W₂ ⟶ W₃}
    {cu'' : W₃ ⟶ Z₄} {vinv' : Z₄ ⟶ Z₃} {qcμ : W₃ ⟶ W₄} {cu' : W₄ ⟶ Z₆}
    {Lfac : A₀ ⟶ A₀'} {γc : A₀' ⟶ A₀''} {qmI : A₀'' ⟶ A₃}
    {Le : B₀ ⟶ B₀'} {γFP : B₀' ⟶ B₀''} {qa : B₀'' ⟶ B₃}
    {μQ' : A₀'' ⊗ B₀'' ⟶ V} {qma : V ⟶ W₁} {qall : V ⟶ W₄}
    (hi : tμ ≫ z₁ ≫ z₂ = tγγ ≫ tμQ ≫ tQμ)
    (hii : dd' ≫ tγγ = (tγ₃ ⊗ₘ Λγ) ≫ dd'')
    (hdd'' : dd'' = A₂ ◁ e' ≫ fac' ▷ B₃ ≫ (μQ'' ≫ qi' ≫ qc' ≫ cu'') ≫ vinv')
    (hv : vinv' ≫ tμQ = 𝟙 _) (hvi : cu'' ≫ tQμ = qcμ ≫ cu')
    (hvii : ex₀ ≫ tγ₃ ≫ fac' = Lfac ≫ γc ≫ qmI)
    (hviii : ee ≫ Λγ ≫ e' = Le ≫ γFP ≫ qa)
    (hix : (qmI ⊗ₘ qa) ≫ μQ'' = μQ' ≫ qma)
    (hx : qma ≫ qi' ≫ qc' ≫ qcμ = qall) :
    ((ex₀ ⊗ₘ ee) ≫ dd' ≫ tμ) ≫ z₁ ≫ z₂ = (Lfac ⊗ₘ Le) ≫ (γc ⊗ₘ γFP) ≫ μQ' ≫ qall ≫ cu' := by
  have hw : (ex₀ ⊗ₘ ee) ≫ (tγ₃ ⊗ₘ Λγ) ≫ A₂ ◁ e' ≫ fac' ▷ B₃ =
      (Lfac ⊗ₘ Le) ≫ (γc ⊗ₘ γFP) ≫ (qmI ⊗ₘ qa) := by
    rw [← tensorHom_def', tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hvii, hviii,
      ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
  have hv' : vinv' ≫ tμQ ≫ tQμ = tQμ := by rw [← Category.assoc, hv, Category.id_comp]
  rw [Category.assoc, Category.assoc, hi, reassoc_of% hii, hdd'']
  simp only [Category.assoc]
  rw [hv', hvi, reassoc_of% hw, reassoc_of% hix, reassoc_of% hx]

end Algebra

omit [Abelian.HasFunctorialFlatResolution C] in
/-- The third component of `chainConeTensorHom`, as a composite of four morphisms. -/
theorem chainConeTensorHom_hom₃ (K P : CochainComplex C ℤ) :
    (chainConeTensorHom tt K P).hom₃ =
      Functor.LaxMonoidal.μ Q
          (CochainComplex.mappingCone ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K))
          ((F.mapHomologicalComplex (.up ℤ)).obj P) ≫
        Q.map (CochainComplex.mapBifunctorMappingCone₁Iso
          ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K)
          ((F.mapHomologicalComplex (.up ℤ)).obj P) (curriedTensor D)).hom ≫
        Q.map (CochainComplex.mappingCone.map _ _ (tt.a K P) (tt.b K P) (tt.comm K P)) ≫
        (coneUnitApp τ (K ⊗ P)).hom₃ := by
  have h := tensorMappingConeTriangleHom_hom₃
    ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K) ((F.mapHomologicalComplex (.up ℤ)).obj P)
  refine (congrArg (fun x => x ≫ Q.map (CochainComplex.mappingCone.map _ _ (tt.a K P) (tt.b K P)
    (tt.comm K P)) ≫ (coneUnitApp τ (K ⊗ P)).hom₃) h).trans ?_
  exact Category.assoc _ _ _


/-- The third component of `dChainApp`, unfolded. -/
theorem dChainApp_hom₃ (I : CochainComplex.KInjectives C) (P : CochainComplex.KFlat C) :
    (dChainApp tt Λ e I P).hom₃ =
      ((derivedConeTriangle τ).obj (Q.obj I.obj)).obj₃ ◁ eApp Λ e P ≫
        (facApp τ I).hom₃ ▷ Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj P.obj) ≫
        (chainConeTensorHom tt I.obj P.obj).hom₃ ≫
        ((derivedConeTriangle τ).map (μIsoKFlat I.obj P).inv).hom₃ :=
  rfl

/-- Naturality of the third component of a comparison `T(X) ⊗ Λ(Y) ⟶ T(X ⊗ Y)` in both
variables at once. -/
theorem sourceBifunctor_hom₃_naturality (d : sourceBifunctor τ Λ ⟶ targetBifunctor τ)
    {X X' Y Y' : DerivedCategory C} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((d.app X).app Y).hom₃ ≫ ((derivedConeTriangle τ).map (f ⊗ₘ g)).hom₃ =
      (((derivedConeTriangle τ).map f).hom₃ ⊗ₘ Λ.map g) ≫ ((d.app X').app Y').hom₃ := by
  have h₁ : ((derivedConeTriangle τ).map f).hom₃ ▷ Λ.obj Y ≫ ((d.app X').app Y).hom₃ =
      ((d.app X).app Y).hom₃ ≫ ((derivedConeTriangle τ).map (f ▷ Y)).hom₃ :=
    map_app_app_naturality_left d Triangle.π₃ f Y
  have h₂ : ((derivedConeTriangle τ).obj X').obj₃ ◁ Λ.map g ≫ ((d.app X').app Y').hom₃ =
      ((d.app X').app Y).hom₃ ≫ ((derivedConeTriangle τ).map (X' ◁ g)).hom₃ :=
    map_app_app_naturality_right d Triangle.π₃ X' g
  refine Eq.trans (b := (((d.app X).app Y).hom₃ ≫ ((derivedConeTriangle τ).map (f ▷ Y)).hom₃) ≫
      ((derivedConeTriangle τ).map (X' ◁ g)).hom₃) ?_ ?_
  · rw [MonoidalCategory.tensorHom_def, Functor.map_comp, Pretriangulated.comp_hom₃]
    exact (Category.assoc _ _ _).symm
  refine (congrArg (· ≫ ((derivedConeTriangle τ).map (X' ◁ g)).hom₃) h₁.symm).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂.symm)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ ((d.app X').app Y').hom₃) (MonoidalCategory.tensorHom_def _ _).symm)


section Exchange

variable
    (hcone : ∀ K P : CochainComplex C ℤ,
      Functor.LaxMonoidal.μ (s.mapHomologicalComplex (.up ℤ))
          (CochainComplex.mappingCone ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K))
          ((F.mapHomologicalComplex (.up ℤ)).obj P) ≫
        (s.mapHomologicalComplex (.up ℤ)).map
          ((CochainComplex.mapBifunctorMappingCone₁Iso
              ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K)
              ((F.mapHomologicalComplex (.up ℤ)).obj P) (curriedTensor D)).hom ≫
            CochainComplex.mappingCone.map _ _ (tt.a K P) (tt.b K P) (tt.comm K P)) ≫
        ((mappingConeTriangleExchange τ τ' t s a b comm).app (K ⊗ P)).hom₃ =
      (((mappingConeTriangleExchange τ τ' t s a b comm).app K).hom₃ ⊗ₘ
          (NatTrans.mapHomologicalComplex a (.up ℤ)).app P) ≫
        (CochainComplex.mapBifunctorMappingCone₁Iso
            ((NatTrans.mapHomologicalComplex τ' (.up ℤ)).app
              ((t.mapHomologicalComplex (.up ℤ)).obj K))
            ((F'.mapHomologicalComplex (.up ℤ)).obj ((t.mapHomologicalComplex (.up ℤ)).obj P))
            (curriedTensor D')).hom ≫
        CochainComplex.mappingCone.map _ _
          (tt'.a ((t.mapHomologicalComplex (.up ℤ)).obj K) ((t.mapHomologicalComplex (.up ℤ)).obj P))
          (tt'.b ((t.mapHomologicalComplex (.up ℤ)).obj K) ((t.mapHomologicalComplex (.up ℤ)).obj P))
          (tt'.comm ((t.mapHomologicalComplex (.up ℤ)).obj K)
            ((t.mapHomologicalComplex (.up ℤ)).obj P)) ≫
        CochainComplex.mappingCone.map _ _
          ((F'.mapHomologicalComplex (.up ℤ)).map
            (Functor.LaxMonoidal.μ (t.mapHomologicalComplex (.up ℤ)) K P))
          ((G'.mapHomologicalComplex (.up ℤ)).map
            (Functor.LaxMonoidal.μ (t.mapHomologicalComplex (.up ℤ)) K P))
          ((NatTrans.mapHomologicalComplex τ' (.up ℤ)).naturality _).symm)
    (hμs : ∀ A B : CochainComplex D ℤ,
      Functor.LaxMonoidal.μ Ls (Q.obj A) (Q.obj B) ≫ Ls.map (Functor.LaxMonoidal.μ Q A B) ≫
          γs.hom.app (A ⊗ B) =
        (γs.hom.app A ⊗ₘ γs.hom.app B) ≫
          Functor.LaxMonoidal.μ Q ((s.mapHomologicalComplex (.up ℤ)).obj A)
            ((s.mapHomologicalComplex (.up ℤ)).obj B) ≫
          Q.map (Functor.LaxMonoidal.μ (s.mapHomologicalComplex (.up ℤ)) A B))
    (hμt : ∀ A B : CochainComplex C ℤ,
      Functor.LaxMonoidal.μ Lt (Q.obj A) (Q.obj B) ≫ Lt.map (Functor.LaxMonoidal.μ Q A B) ≫
          γt.hom.app (A ⊗ B) =
        (γt.hom.app A ⊗ₘ γt.hom.app B) ≫
          Functor.LaxMonoidal.μ Q ((t.mapHomologicalComplex (.up ℤ)).obj A)
            ((t.mapHomologicalComplex (.up ℤ)).obj B) ≫
          Q.map (Functor.LaxMonoidal.μ (t.mapHomologicalComplex (.up ℤ)) A B))
    (htflat : ∀ P : CochainComplex.KFlat C,
      (HomologicalComplex.quasiIso C' (.up ℤ)).kFlat ((t.mapHomologicalComplex (.up ℤ)).obj P.obj))
    (he : ∀ P : CochainComplex.KFlat C,
      e_ex.app (Q.obj P.obj) ≫ Λ'.map (γt.hom.app P.obj) ≫
          eApp Λ' e' ⟨(t.mapHomologicalComplex (.up ℤ)).obj P.obj, htflat P⟩ =
        Ls.map (eApp Λ e P) ≫ γs.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj P.obj) ≫
          Q.map ((NatTrans.mapHomologicalComplex a (.up ℤ)).app P.obj))

include hcone hμs hμt he in
set_option maxHeartbeats 1000000 in
/-- The exchange of the tensor comparisons at the images of a K-injective complex `I` and a K-flat
complex `P`. -/
theorem derivedConeTensorHom_exchange_hom₃_kInjective_kFlat (I : CochainComplex.KInjectives C)
    (P : CochainComplex.KFlat C) :
    Functor.LaxMonoidal.μ Ls ((derivedConeTriangle τ).obj (Q.obj I.obj)).obj₃
          (Λ.obj (Q.obj P.obj)) ≫
        Ls.map (((derivedConeTensorHom tt Λ e).app (Q.obj I.obj)).app (Q.obj P.obj)).hom₃ ≫
        ((derivedConeTriangleExchange τ τ' t s a b comm γt γs).app
          (Q.obj I.obj ⊗ Q.obj P.obj)).hom₃ =
      (((derivedConeTriangleExchange τ τ' t s a b comm γt γs).app (Q.obj I.obj)).hom₃ ⊗ₘ
          e_ex.app (Q.obj P.obj)) ≫
        (((derivedConeTensorHom tt' Λ' e').app (Lt.obj (Q.obj I.obj))).app
          (Lt.obj (Q.obj P.obj))).hom₃ ≫
        ((derivedConeTriangle τ').map
          (Functor.LaxMonoidal.μ Lt (Q.obj I.obj) (Q.obj P.obj))).hom₃ := by
  have : I.obj.IsKInjective := I.property
  have := isIso_μ_of_kFlat_right I.obj P.obj P.property
  let P' : CochainComplex.KFlat C' := ⟨(t.mapHomologicalComplex (.up ℤ)).obj P.obj, htflat P⟩
  let I' : CochainComplex.KInjectives C' := (kInjectivesMap t).obj I
  have h₁ : IsIso ((derivedConeTriangle τ').map
      (Lt.map (Functor.LaxMonoidal.μ Q I.obj P.obj))).hom₃ :=
    Functor.map_isIso (derivedConeTriangle τ' ⋙ Triangle.π₃) _
  have h₂ : IsIso ((derivedConeTriangle τ').map (γt.hom.app (I.obj ⊗ P.obj))).hom₃ :=
    Functor.map_isIso (derivedConeTriangle τ' ⋙ Triangle.π₃) _
  refine (cancel_mono (((derivedConeTriangle τ').map
      (Lt.map (Functor.LaxMonoidal.μ Q I.obj P.obj))).hom₃ ≫
    ((derivedConeTriangle τ').map (γt.hom.app (I.obj ⊗ P.obj))).hom₃)).1 ?_
  -- the source side
  have hdd := (congrArg TriangleMorphism.hom₃ (derivedConeTensorHom_app_app tt Λ e I P)).trans
    ((dChainApp_hom₃ tt Λ e I P).trans
      (congrArg (fun x => _ ≫ _ ≫ x ≫ _) (chainConeTensorHom_hom₃ tt I.obj P.obj)))
  have hc := hom₃_naturality (derivedConeTriangleExchange τ τ' t s a b comm γt γs)
    (μIsoKFlat I.obj P).inv
  have hd : ((Lt ⋙ derivedConeTriangle τ').map (μIsoKFlat I.obj P).inv).hom₃ ≫
      ((derivedConeTriangle τ').map (Lt.map (Functor.LaxMonoidal.μ Q I.obj P.obj))).hom₃ =
        𝟙 _ :=
    ((Lt ⋙ derivedConeTriangle τ' ⋙ Triangle.π₃).mapIso (μIsoKFlat I.obj P)).inv_hom_id
  have hu := congrArg TriangleMorphism.hom₃
    (derivedConeTriangleExchangeWithUnit_comp_unit_app τ τ' t s a b comm γt γs (I.obj ⊗ P.obj))
  rw [derivedConeTriangleExchangeWithUnit_eq] at hu
  simp only [Pretriangulated.comp_hom₃, localizedConeTriangleExchange_hom₃, Category.assoc] at hu
  have hf := γs.hom.naturality ((CochainComplex.mapBifunctorMappingCone₁Iso
      ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app I.obj)
      ((F.mapHomologicalComplex (.up ℤ)).obj P.obj) (curriedTensor D)).hom ≫
    CochainComplex.mappingCone.map _ _ (tt.a I.obj P.obj) (tt.b I.obj P.obj) (tt.comm I.obj P.obj))
  rw [Functor.comp_map, Functor.comp_map, Q.map_comp, Ls.map_comp, Category.assoc] at hf
  have hg : Functor.LaxMonoidal.μ Ls ((derivedConeTriangle τ).obj (Q.obj I.obj)).obj₃
        (Λ.obj (Q.obj P.obj)) ≫
      Ls.map (((derivedConeTriangle τ).obj (Q.obj I.obj)).obj₃ ◁ eApp Λ e P) ≫
      Ls.map ((facApp τ I).hom₃ ▷ Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj P.obj)) =
        (Ls.map (facApp τ I).hom₃ ⊗ₘ Ls.map (eApp Λ e P)) ≫
          Functor.LaxMonoidal.μ Ls
            (Q.obj (CochainComplex.mappingCone
              ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app I.obj)))
            (Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj P.obj)) :=
    μ_map_whisker_aux Ls (facApp τ I).hom₃ (eApp Λ e P)
  have hh := hμs (CochainComplex.mappingCone ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app I.obj))
    ((F.mapHomologicalComplex (.up ℤ)).obj P.obj)
  have hL := exchange_lhs_aux Ls hdd hc hd hu hf hg hh (map_comp₃_eq Q _ _ _)
  -- the target side
  have hi := congrArg (derivedConeTriangle τ' ⋙ Triangle.π₃).map (hμt I.obj P.obj)
  simp only [Functor.map_comp] at hi
  have hii := sourceBifunctor_hom₃_naturality Λ' (derivedConeTensorHom tt' Λ' e')
    (γt.hom.app I.obj) (γt.hom.app P.obj)
  have hdd' := (congrArg TriangleMorphism.hom₃ (derivedConeTensorHom_app_app tt' Λ' e' I' P')).trans
    ((dChainApp_hom₃ tt' Λ' e' I' P').trans
      (congrArg (fun x => _ ≫ _ ≫ x ≫ _) (chainConeTensorHom_hom₃ tt' I'.obj P'.obj)))
  have hv := ((derivedConeTriangle τ' ⋙ Triangle.π₃).mapIso (μIsoKFlat I'.obj P')).inv_hom_id
  have hvi := congrArg TriangleMorphism.hom₃
    (coneUnitApp_naturality τ' (Functor.LaxMonoidal.μ (t.mapHomologicalComplex (.up ℤ)) I.obj P.obj))
  simp only [Pretriangulated.comp_hom₃] at hvi
  have hvii := derivedConeTriangleExchange_app_hom₃ τ τ' t s a b comm γt γs I.obj
  have hix := Functor.LaxMonoidal.μ_natural Q
    ((mappingConeTriangleExchange τ τ' t s a b comm).app I.obj).hom₃
    ((NatTrans.mapHomologicalComplex a (.up ℤ)).app P.obj)
  have hR := exchange_rhs_aux hi hii hdd' hv hvi.symm hvii (he P) hix
    ((map_comp₄_eq Q _ _ _ _).trans (congrArg Q.map (hcone I.obj P.obj)).symm)
  exact hL.trans hR.symm

include hcone hμs hμt he in
/-- **Exchange of the tensor comparisons of derived cone triangles.** On third vertices,
`μ_Ls ≫ Ls(d(X, Y)) ≫ ex(X ⊗ Y) = (ex(X) ⊗ e_ex(Y)) ≫ d'(Lt X, Lt Y) ≫ T'(μ_Lt X Y)`, where `d`,
`d'` are the tensor comparisons `derivedConeTensorHom` and `ex` is the exchange morphism
`DerivedCone.derivedConeTriangleExchange`. -/
theorem derivedConeTensorHom_exchange_hom₃ (X Y : DerivedCategory C) :
    Functor.LaxMonoidal.μ Ls ((derivedConeTriangle τ).obj X).obj₃ (Λ.obj Y) ≫
        Ls.map (((derivedConeTensorHom tt Λ e).app X).app Y).hom₃ ≫
        ((derivedConeTriangleExchange τ τ' t s a b comm γt γs).app (X ⊗ Y)).hom₃ =
      (((derivedConeTriangleExchange τ τ' t s a b comm γt γs).app X).hom₃ ⊗ₘ e_ex.app Y) ≫
        (((derivedConeTensorHom tt' Λ' e').app (Lt.obj X)).app (Lt.obj Y)).hom₃ ≫
        ((derivedConeTriangle τ').map (Functor.LaxMonoidal.μ Lt X Y)).hom₃ := by
  have := Localization.essSurj (CochainComplex.KInjectives.ι ⋙ Q)
    (CochainComplex.KInjectives.quasiIso C)
  have : (CochainComplex.ιKFlat C ⋙ Q).IsLocalization
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).WKFlat :=
    inferInstanceAs (((HomologicalComplex.quasiIso C
      (ComplexShape.up ℤ)).localizerMorphismKFlat.functor ⋙ Q).IsLocalization _)
  have := Localization.essSurj (CochainComplex.ιKFlat C ⋙ Q)
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).WKFlat
  refine eq_of_naturality₂ (CochainComplex.KInjectives.ι ⋙ Q) (CochainComplex.ιKFlat C ⋙ Q)
    (S := (derivedConeTriangle τ ⋙ Triangle.π₃ ⋙ Ls) ⋙ curriedTensor (DerivedCategory D') ⋙
      (Functor.whiskeringLeft _ _ _).obj (Λ ⋙ Ls))
    (T := curriedTensor (DerivedCategory C) ⋙
      (Functor.whiskeringRight _ _ _).obj (Lt ⋙ derivedConeTriangle τ' ⋙ Triangle.π₃))
    (fun X Y => Functor.LaxMonoidal.μ Ls ((derivedConeTriangle τ).obj X).obj₃ (Λ.obj Y) ≫
        Ls.map (((derivedConeTensorHom tt Λ e).app X).app Y).hom₃ ≫
        ((derivedConeTriangleExchange τ τ' t s a b comm γt γs).app (X ⊗ Y)).hom₃)
    (fun X Y => (((derivedConeTriangleExchange τ τ' t s a b comm γt γs).app X).hom₃ ⊗ₘ
          e_ex.app Y) ≫
        (((derivedConeTensorHom tt' Λ' e').app (Lt.obj X)).app (Lt.obj Y)).hom₃ ≫
        ((derivedConeTriangle τ').map (Functor.LaxMonoidal.μ Lt X Y)).hom₃)
    (fun f Y => ?_) (fun X _ _ g => ?_) (fun f Y => ?_) (fun X _ _ g => ?_)
    (fun I P => derivedConeTensorHom_exchange_hom₃_kInjective_kFlat tt Λ e tt' Λ' e' t s a b comm
      γt γs e_ex hcone hμs hμt htflat he I P) X Y
  · exact Langlands.DerivedCone.paste₃ (Functor.LaxMonoidal.μ_natural_left Ls _ _)
      (map_app_app_naturality_left (derivedConeTensorHom tt Λ e) (Triangle.π₃ ⋙ Ls) f Y)
      (hom₃_naturality (derivedConeTriangleExchange τ τ' t s a b comm γt γs) (f ▷ Y))
  · exact Langlands.DerivedCone.paste₃ (Functor.LaxMonoidal.μ_natural_right Ls _ _)
      (map_app_app_naturality_right (derivedConeTensorHom tt Λ e) (Triangle.π₃ ⋙ Ls) X g)
      (hom₃_naturality (derivedConeTriangleExchange τ τ' t s a b comm γt γs) (X ◁ g))
  · exact Langlands.DerivedCone.paste₃
      (whiskerRight_tensorHom_aux
        (hom₃_naturality (derivedConeTriangleExchange τ τ' t s a b comm γt γs) f))
      (map_app_app_naturality_left (derivedConeTensorHom tt' Λ' e') Triangle.π₃ (Lt.map f)
        (Lt.obj Y))
      (map_comp_eq_of_eq (derivedConeTriangle τ' ⋙ Triangle.π₃)
        (Functor.LaxMonoidal.μ_natural_left Lt f Y))
  · exact Langlands.DerivedCone.paste₃ (whiskerLeft_tensorHom_aux (e_ex.naturality g))
      (map_app_app_naturality_right (derivedConeTensorHom tt' Λ' e') Triangle.π₃ (Lt.obj X)
        (Lt.map g))
      (map_comp_eq_of_eq (derivedConeTriangle τ' ⋙ Triangle.π₃)
        (Functor.LaxMonoidal.μ_natural_right Lt X g))

end Exchange

end Langlands.DerivedTensorCone
