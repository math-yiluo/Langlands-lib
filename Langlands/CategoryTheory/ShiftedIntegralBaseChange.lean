import Langlands.CategoryTheory.ShiftedIntegral

/-! # Base change for integration on shifted endomorphisms -/

noncomputable section

open CategoryTheory

universe u v w z u' v' w' z'

namespace Langlands.CategoryTheory

/-- Transport the identification of the trace source with a shift. -/
def pullTraceShift {D D' : Type*} [Category* D] [Category* D']
    [HasShift D ℤ] [HasShift D' ℤ] {V : D ⥤ D'} [V.CommShift ℤ]
    {B T : D} {B' T' : D'} {n : ℤ} (g : V.obj B ≅ B') (r : V.obj T ≅ T')
    (t : T ≅ B⟦n⟧) : T' ≅ B'⟦n⟧ :=
  r.symm ≪≫ V.mapIso t ≪≫ (V.commShiftIso n).app B ≪≫ (shiftFunctor D' n).mapIso g

/-- A square with compatible units and traces carries the shifted integral to
its base change. Only the two horizontal functors need to be additive. -/
def ShiftedIntegralBaseChangeStatement : Prop :=
  ∀ (C : Type u) [Category.{u'} C] [Preadditive C] [HasShift C ℤ]
    [∀ i : ℤ, (shiftFunctor C i).Additive] (A : C)
    (D : Type v) [Category.{v'} D] [Preadditive D] [HasShift D ℤ]
    [∀ i : ℤ, (shiftFunctor D i).Additive] (B T : D)
    (C' : Type w) [Category.{w'} C'] [Preadditive C'] [HasShift C' ℤ]
    [∀ i : ℤ, (shiftFunctor C' i).Additive] (A' : C')
    (D' : Type z) [Category.{z'} D'] [Preadditive D'] [HasShift D' ℤ]
    [∀ i : ℤ, (shiftFunctor D' i).Additive] (B' T' : D')
    (F : C ⥤ D) [F.CommShift ℤ] (R : D ⥤ C) (adj : F ⊣ R)
    (F' : C' ⥤ D') [F'.CommShift ℤ] (R' : D' ⥤ C') (adj' : F' ⊣ R')
    (U : C ⥤ C') [U.Additive] [U.CommShift ℤ] (V : D ⥤ D') [V.Additive] [V.CommShift ℤ]
    (β : U ⋙ F' ≅ F ⋙ V) [NatTrans.CommShift β.hom ℤ] (δ : R ⋙ U ⟶ V ⋙ R')
    (e : F.obj A ≅ B) (e' : F'.obj A' ≅ B') (f : U.obj A ≅ A') (g : V.obj B ≅ B')
    (n : ℤ) (t : T ≅ B⟦n⟧) (r : V.obj T ≅ T') (τ : R.obj T ⟶ A) (τ' : R'.obj T' ⟶ A'),
    β.hom.app A ≫ V.map e.hom ≫ g.hom = F'.map f.hom ≫ e'.hom →
    (∀ P, U.map (adj.unit.app P) ≫ δ.app (F.obj P) =
      adj'.unit.app (U.obj P) ≫ R'.map (β.hom.app P)) →
    δ.app T ≫ R'.map r.hom ≫ τ' = U.map τ ≫ f.hom →
    ∀ I I', IsShiftedIntegral adj e t τ I →
      IsShiftedIntegral adj' e' (pullTraceShift g r t) τ' I' →
      ∀ x, I' (ShiftedEnd.map V g x) = ShiftedEnd.map U f (I x)

end Langlands.CategoryTheory
