import Langlands.Correspondence.Laumon.NearbyCycleCoefficients
import Langlands.Correspondence.Laumon.LadicFiniteDiagramModels
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DerivedComplete.Constructible

/-!
# Common integral models for finite diagrams of bounded constructible `ℓ`-adic complexes

`nearbyCyclesIntegralModel` proves `NearbyCyclesIntegralModelStatement` of
`Langlands.Correspondence.Laumon.NearbyCycleCoefficients`: on a noetherian scheme, finitely many
bounded constructible `ℚ̄_ℓ`-complexes `K i` and finitely many morphisms `g r` between them have a
common model over the ring of integers `𝒪_L` of one finite subextension `L ⊆ ℚ̄_ℓ`, up to one
power of `ℓ` on the morphisms.

The diagram first descends to bounded constructible `L`-complexes
(`exists_padicSubfield_diagram_model`), which then have integral models up to `ℓ^N`
(`exists_integral_diagram_model`). The integral models are bounded constructible, hence derived
complete (`ProEtale.derivedCompleteIntegers_of_boundedConstructible`) and bounded below.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale PadicAlgCl

/-- Composing two squares that commute up to a scalar: if `u ≫ c' = c ≫ n • g'` in `D` and
`T g' ≫ e' = e ≫ g` in `E` for an additive functor `T : D ⥤ E`, then
`T u ≫ (T c' ≫ e') = (T c ≫ e) ≫ n • g`. -/
theorem map_comp_trans_hom_eq_zsmul {D E : Type*} [Category D] [Category E] [Preadditive D]
    [Preadditive E] (T : D ⥤ E) [T.Additive] {P Q A B : D} {K L : E} (u : P ⟶ Q) (c : P ≅ A)
    (c' : Q ≅ B) (g' : A ⟶ B) (e : T.obj A ≅ K) (e' : T.obj B ≅ L) (g : K ⟶ L) (n : ℤ)
    (h₀ : u ≫ c'.hom = c.hom ≫ (n • g')) (h : T.map g' ≫ e'.hom = e.hom ≫ g) :
    T.map u ≫ (T.mapIso c' ≪≫ e').hom = (T.mapIso c ≪≫ e).hom ≫ (n • g) := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, ← Functor.map_comp_assoc, h₀, Functor.map_comp,
    Functor.map_zsmul, Preadditive.zsmul_comp, Category.assoc, h, Preadditive.comp_zsmul]

/-- **Common integral models of finite diagrams** of bounded constructible `ℚ̄_ℓ`-complexes on a
noetherian scheme, by pro-étale coefficient descent and localization at `ℓ`. -/
theorem nearbyCyclesIntegralModel : NearbyCyclesIntegralModelStatement.{u} := by
  intro ℓ _ X _ _ n m K hK s t g
  refine (exists_padicSubfield_diagram_model X ℓ K hK m s t g).elim fun F h ↦ ?_
  refine h.elim fun A h ↦ h.elim fun eR h ↦ h.elim fun g' h ↦ ?_
  refine (exists_integral_diagram_model X ℓ F A h.1 s t g').elim fun K₀ h₀ ↦ ?_
  refine h₀.elim fun eC h₀ ↦ h₀.elim fun g₀ h₀ ↦ h₀.elim fun N h₀ ↦ ?_
  refine ⟨F, K₀, fun i ↦ (derivedExtendScalarsToPadicAlgCl X ℓ F).mapIso (eC i) ≪≫ eR i, g₀, N,
    fun i ↦ ⟨?_, h₀.1 i, ?_⟩, fun r ↦ ?_⟩
  · exact derivedCompleteIntegers_of_boundedConstructible (h₀.1 i)
  · obtain ⟨⟨a, b, hab⟩, -⟩ := (mem_boundedConstructible_iff _ (K₀ i)).1 (h₀.1 i)
    exact ⟨a, (DerivedCategory.isGE_iff (K₀ i) a).2 fun j hj ↦ hab j (Or.inl hj)⟩
  · exact map_comp_trans_hom_eq_zsmul (derivedExtendScalarsToPadicAlgCl X ℓ F) _ (eC (s r))
      (eC (t r)) (g' r) (eR (s r)) (eR (t r)) (g r) _ (h₀.2 r) (h.2 r)

end Langlands.Henniart.Laumon
