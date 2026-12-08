import Langlands.Correspondence.Laumon.EndConstantExtensionModel
import Langlands.Correspondence.Laumon.PointStalkPullback
import WeilConjectures.SixFunctors.NearbyCycles.ExchangeCoherence
import WeilConjectures.Tactic.FirstOrderApply
import WeilConjectures.Tactic.TransportExact

/-!
# Nearby cycles of strict charts under an extension of the constants

For a field extension `k → k₁`, charts `f : X ⟶ Spec (endRing k)`, `f₁ : X₁ ⟶ Spec (endRing k₁)`
and a map `g : X₁ ⟶ X` over `Spec (endRingMap k k₁)`, let `Φ` be the morphism of nearby-cycles
models `traitNearbyModelExtensionMap g hg` over the map `s` of special fibres. For complexes `B`
on `X`, `B₁` on `X₁` and a map `e : Lg^* B ⟶ B₁`, the map
`nearbyExtensionMap : Ls^* Ψ(B^nr) ⟶ Ψ(B₁^nr)` is the pullback exchange of `Φ` followed by
`Ψ` of the comparison `LΦ^* Lp^* B ≅ Lp₁^* Lg^* B` and of `Lp₁^*(e)`. It is an isomorphism when
`Φ` is an isomorphism on total spaces and on geometric generic fibres and `e` is an isomorphism,
and it carries the arithmetic action of `σ` on `Ψ(B^nr)` to that of `σ₁` on `Ψ(B₁^nr)` whenever
`endClosureMap k k₁` intertwines `σ` and `σ₁`. The compatibility is the square law of the
pullback exchanges (`NearbyCyclesModel.Hom.pullbackExchange_square`) for the square of morphisms
of models formed by `Φ` and the two Galois automorphisms.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Abstract

variable {𝒳 𝒳₁ 𝒯 𝒯₁ : Type*} [Category 𝒳] [Category 𝒳₁] [Category 𝒯] [Category 𝒯₁]
  {Lp : 𝒳 ⥤ 𝒯} {Lp₁ : 𝒳₁ ⥤ 𝒯₁} {Lg : 𝒳 ⥤ 𝒳₁} {LΦ : 𝒯 ⥤ 𝒯₁} {LG : 𝒯 ⥤ 𝒯} {LG₁ : 𝒯₁ ⥤ 𝒯₁}

/-- The coherence of the comparisons of a cube with faces `Φ ≫ p = p₁ ≫ g`, `G ≫ p = p` and
`G₁ ≫ p₁ = p₁`, from the associativity identities `A₁`, `A₂`, `A₃` of the composition
isomorphisms through the common composite `w = p₁ ≫ g`. -/
theorem extension_cube_coherence {LχT : 𝒯 ⥤ 𝒯₁} {LW : 𝒳 ⥤ 𝒯₁}
    (ct₀ : LχT ≅ LG ⋙ LΦ) (ct₁ : LχT ≅ LΦ ⋙ LG₁) (cG : Lp ≅ Lp ⋙ LG) (cG₁ : Lp₁ ≅ Lp₁ ⋙ LG₁)
    (pΦ : Lg ⋙ Lp₁ ≅ Lp ⋙ LΦ) (pT : LG ⋙ LΦ ≅ LΦ ⋙ LG₁) (cH : LW ≅ Lp ⋙ LχT)
    (cΦ : LW ≅ Lp ⋙ LΦ) (cw : LW ≅ Lg ⋙ Lp₁) (cG₁w : LW ≅ LW ⋙ LG₁) (B : 𝒳)
    (hpT : pT.hom.app (Lp.obj B) = ct₀.inv.app (Lp.obj B) ≫ ct₁.hom.app (Lp.obj B))
    (hpΦ : pΦ.hom.app B = cw.inv.app B ≫ cΦ.hom.app B)
    (A₁ : cH.hom.app B ≫ ct₀.hom.app (Lp.obj B) = cΦ.hom.app B ≫ LΦ.map (cG.hom.app B))
    (A₂ : cH.hom.app B ≫ ct₁.hom.app (Lp.obj B) = cG₁w.hom.app B ≫ LG₁.map (cΦ.hom.app B))
    (A₃ : cw.hom.app B ≫ cG₁.hom.app (Lg.obj B) = cG₁w.hom.app B ≫ LG₁.map (cw.hom.app B)) :
    LΦ.map (cG.inv.app B) ≫ pΦ.inv.app B =
      pT.hom.app (Lp.obj B) ≫ LG₁.map (pΦ.inv.app B) ≫ cG₁.inv.app (Lg.obj B) := by
  have hpΦ' : pΦ.inv.app B = cΦ.inv.app B ≫ cw.hom.app B := by
    rw [← cancel_epi (pΦ.hom.app B), Iso.hom_inv_id_app, hpΦ, Category.assoc,
      Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app]
  have A₁' : LΦ.map (cG.inv.app B) = ct₀.inv.app (Lp.obj B) ≫ cH.inv.app B ≫ cΦ.hom.app B := by
    rw [← cancel_epi (cH.hom.app B ≫ ct₀.hom.app (Lp.obj B))]
    conv_lhs => rw [A₁]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← CategoryTheory.Functor.map_comp,
      Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have A₂' : ct₁.hom.app (Lp.obj B) ≫ LG₁.map (cΦ.inv.app B) =
      cH.inv.app B ≫ cG₁w.hom.app B := by
    rw [← cancel_epi (cH.hom.app B), reassoc_of% A₂, Iso.hom_inv_id_app_assoc,
      ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.comp_id]
  have A₃' : cG₁w.hom.app B ≫ LG₁.map (cw.hom.app B) ≫ cG₁.inv.app (Lg.obj B) =
      cw.hom.app B := by
    rw [← reassoc_of% A₃, Iso.hom_inv_id_app, Category.comp_id]
  rw [hpT, hpΦ', A₁', CategoryTheory.Functor.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [reassoc_of% A₂', A₃']

variable {𝒴 𝒴₁ : Type*} [Category 𝒴] [Category 𝒴₁] {Ψ : 𝒯 ⥤ 𝒴} {Ψ₁ : 𝒯₁ ⥤ 𝒴₁}
  {Ls : 𝒴 ⥤ 𝒴₁} {LsG : 𝒴 ⥤ 𝒴} {LsG₁ : 𝒴₁ ⥤ 𝒴₁}

/-- The compatibility of `m = αΦ ≫ Ψ₁(pΦ⁻¹ ≫ Lp₁(e))` with the actions `αG ≫ Ψ(cG⁻¹)` and
`αG₁ ≫ Ψ₁(cG₁⁻¹)`, from the square law `SQ` of the exchanges and the coherence `BC` of the
comparisons. -/
theorem extension_exchange_action (αG : Ψ ⋙ LsG ⟶ LG ⋙ Ψ) (αG₁ : Ψ₁ ⋙ LsG₁ ⟶ LG₁ ⋙ Ψ₁)
    (αΦ : Ψ ⋙ Ls ⟶ LΦ ⋙ Ψ₁) (pS : LsG ⋙ Ls ≅ Ls ⋙ LsG₁) (pT : LG ⋙ LΦ ≅ LΦ ⋙ LG₁)
    (cG : Lp ≅ Lp ⋙ LG) (cG₁ : Lp₁ ≅ Lp₁ ⋙ LG₁) (pΦ : Lg ⋙ Lp₁ ≅ Lp ⋙ LΦ) {B : 𝒳} {B₁ : 𝒳₁}
    (e : Lg.obj B ⟶ B₁)
    (SQ : pS.hom.app (Ψ.obj (Lp.obj B)) ≫ LsG₁.map (αΦ.app (Lp.obj B)) ≫
        αG₁.app (LΦ.obj (Lp.obj B)) =
      Ls.map (αG.app (Lp.obj B)) ≫ αΦ.app (LG.obj (Lp.obj B)) ≫
        Ψ₁.map (pT.hom.app (Lp.obj B)))
    (BC : LΦ.map (cG.inv.app B) ≫ pΦ.inv.app B =
      pT.hom.app (Lp.obj B) ≫ LG₁.map (pΦ.inv.app B) ≫ cG₁.inv.app (Lg.obj B))
    (act : LsG.obj (Ψ.obj (Lp.obj B)) ⟶ Ψ.obj (Lp.obj B))
    (hact : act = αG.app (Lp.obj B) ≫ Ψ.map (cG.inv.app B))
    (act₁ : LsG₁.obj (Ψ₁.obj (Lp₁.obj B₁)) ⟶ Ψ₁.obj (Lp₁.obj B₁))
    (hact₁ : act₁ = αG₁.app (Lp₁.obj B₁) ≫ Ψ₁.map (cG₁.inv.app B₁))
    (m : Ls.obj (Ψ.obj (Lp.obj B)) ⟶ Ψ₁.obj (Lp₁.obj B₁))
    (hm : m = αΦ.app (Lp.obj B) ≫ Ψ₁.map (pΦ.inv.app B ≫ Lp₁.map e)) :
    Ls.map act ≫ m = pS.hom.app (Ψ.obj (Lp.obj B)) ≫ LsG₁.map m ≫ act₁ := by
  subst hact hact₁ hm
  have nΦ : Ls.map (Ψ.map (cG.inv.app B)) ≫ αΦ.app (Lp.obj B) =
      αΦ.app (LG.obj (Lp.obj B)) ≫ Ψ₁.map (LΦ.map (cG.inv.app B)) :=
    αΦ.naturality (cG.inv.app B)
  have nG₁ : LsG₁.map (Ψ₁.map (pΦ.inv.app B ≫ Lp₁.map e)) ≫ αG₁.app (Lp₁.obj B₁) =
      αG₁.app (LΦ.obj (Lp.obj B)) ≫ Ψ₁.map (LG₁.map (pΦ.inv.app B ≫ Lp₁.map e)) :=
    αG₁.naturality (pΦ.inv.app B ≫ Lp₁.map e)
  have nc : LG₁.map (Lp₁.map e) ≫ cG₁.inv.app B₁ = cG₁.inv.app (Lg.obj B) ≫ Lp₁.map e :=
    cG₁.inv.naturality e
  have BC' : LΦ.map (cG.inv.app B) ≫ pΦ.inv.app B ≫ Lp₁.map e =
      pT.hom.app (Lp.obj B) ≫ LG₁.map (pΦ.inv.app B ≫ Lp₁.map e) ≫ cG₁.inv.app B₁ := by
    rw [CategoryTheory.Functor.map_comp, Category.assoc, nc, reassoc_of% BC]
  calc Ls.map (αG.app (Lp.obj B) ≫ Ψ.map (cG.inv.app B)) ≫
        αΦ.app (Lp.obj B) ≫ Ψ₁.map (pΦ.inv.app B ≫ Lp₁.map e)
      = Ls.map (αG.app (Lp.obj B)) ≫ αΦ.app (LG.obj (Lp.obj B)) ≫
          Ψ₁.map (LΦ.map (cG.inv.app B) ≫ pΦ.inv.app B ≫ Lp₁.map e) := by
        rw [CategoryTheory.Functor.map_comp, Category.assoc, reassoc_of% nΦ]
        simp only [CategoryTheory.Functor.map_comp]
    _ = Ls.map (αG.app (Lp.obj B)) ≫ αΦ.app (LG.obj (Lp.obj B)) ≫
          Ψ₁.map (pT.hom.app (Lp.obj B)) ≫
            Ψ₁.map (LG₁.map (pΦ.inv.app B ≫ Lp₁.map e) ≫ cG₁.inv.app B₁) := by
        rw [BC']
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    _ = pS.hom.app (Ψ.obj (Lp.obj B)) ≫
          LsG₁.map (αΦ.app (Lp.obj B) ≫ Ψ₁.map (pΦ.inv.app B ≫ Lp₁.map e)) ≫
            αG₁.app (Lp₁.obj B₁) ≫ Ψ₁.map (cG₁.inv.app B₁) := by
        rw [CategoryTheory.Functor.map_comp LsG₁, Category.assoc, reassoc_of% nG₁,
          reassoc_of% SQ]
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]

end Abstract

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- `NearbyCyclesModel.Hom.pullbackExchange_square`, restated with the instances of this file. -/
theorem nearbyPullbackExchange_square {X X' Z Z' X₁ X₁' Z₁ Z₁' : Scheme.{u}}
    {P : NearbyCyclesModel Z Z'} {M : NearbyCyclesModel X X'} {M₁ : NearbyCyclesModel X₁ X₁'}
    {P₁ : NearbyCyclesModel Z₁ Z₁'} {g : X ⟶ X₁} {g' : X' ⟶ X₁'} {k : Z ⟶ Z₁} {k' : Z' ⟶ Z₁'}
    {e : Z₁ ⟶ X₁} {e' : Z₁' ⟶ X₁'} {f₀ : Z ⟶ X} {f₀' : Z' ⟶ X'}
    (φ₀ : P.Hom M f₀ f₀') (ψ : M.Hom M₁ g g') (ψ' : P.Hom P₁ k k') (φ₁ : P₁.Hom M₁ e e')
    (htot : φ₀.total ≫ ψ.total = ψ'.total ≫ φ₁.total)
    (hgen : φ₀.generic ≫ ψ.generic = ψ'.generic ≫ φ₁.generic) (hb : f₀ ≫ g = k ≫ e)
    (hs : f₀' ≫ g' = k' ≫ e')
    (C : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₁) Ab.{u + 1})
      (condensedRingObj Λ X₁))) :
    (pullbackSquareComparison Λ (CommSq.mk hs)).hom.app ((M₁.nearbyCycles Λ).obj C) ≫
        L((f₀')^*⟦Λ⟧).map ((ψ.pullbackExchange Λ).app C) ≫
        (φ₀.pullbackExchange Λ).app (L((g)^*⟦Λ⟧).obj C) =
      L((k')^*⟦Λ⟧).map ((φ₁.pullbackExchange Λ).app C) ≫
        (ψ'.pullbackExchange Λ).app (L((e)^*⟦Λ⟧).obj C) ≫
        (P.nearbyCycles Λ).map ((pullbackSquareComparison Λ (CommSq.mk hb)).hom.app C) := by
  transport_exact (NearbyCyclesModel.Hom.pullbackExchange_square Λ φ₀ ψ ψ' φ₁ htot hgen hb hs C)

section SchemeCube

variable {X X₁ T T₁ : Scheme.{u}} {p : T ⟶ X} {p₁ : T₁ ⟶ X₁} {g : X₁ ⟶ X} {Φt : T₁ ⟶ T}
  {Gt : T ⟶ T} {G₁t : T₁ ⟶ T₁}

/-- The coherence of the comparisons of the cube formed by a square `Φt ≫ p = p₁ ≫ g` and
endomorphisms `Gt` of `T` over `X`, `G₁t` of `T₁` over `X₁` with `G₁t ≫ Φt = Φt ≫ Gt`. -/
theorem extension_cube_coherence_schemes (hp : Gt ≫ p = p) (hp₁ : G₁t ≫ p₁ = p₁)
    (hΦ : Φt ≫ p = p₁ ≫ g) (hb : G₁t ≫ Φt = Φt ≫ Gt)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    L((Φt)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hp).inv.app B) ≫
        (pullbackSquareComparison Λ (CommSq.mk hΦ)).inv.app B =
      (pullbackSquareComparison Λ (CommSq.mk hb)).hom.app (L((p)^*⟦Λ⟧).obj B) ≫
        L((G₁t)^*⟦Λ⟧).map ((pullbackSquareComparison Λ (CommSq.mk hΦ)).inv.app B) ≫
        (leftDerivedUpperStarCompOfEq Λ hp₁).inv.app (L((g)^*⟦Λ⟧).obj B) := by
  have hH : (Φt ≫ Gt) ≫ p = p₁ ≫ g := by rw [Category.assoc, hp, hΦ]
  have hw : G₁t ≫ p₁ ≫ g = p₁ ≫ g := by rw [reassoc_of% hp₁]
  exact extension_cube_coherence (Lp := L((p)^*⟦Λ⟧)) (Lp₁ := L((p₁)^*⟦Λ⟧))
    (Lg := L((g)^*⟦Λ⟧)) (LΦ := L((Φt)^*⟦Λ⟧)) (LG := L((Gt)^*⟦Λ⟧)) (LG₁ := L((G₁t)^*⟦Λ⟧))
    (LχT := L((Φt ≫ Gt)^*⟦Λ⟧)) (LW := L((p₁ ≫ g)^*⟦Λ⟧))
    (leftDerivedUpperStarCompOfEq Λ (rfl : Φt ≫ Gt = Φt ≫ Gt))
    (leftDerivedUpperStarCompOfEq Λ hb) (leftDerivedUpperStarCompOfEq Λ hp)
    (leftDerivedUpperStarCompOfEq Λ hp₁) (pullbackSquareComparison Λ (CommSq.mk hΦ))
    (pullbackSquareComparison Λ (CommSq.mk hb)) (leftDerivedUpperStarCompOfEq Λ hH)
    (leftDerivedUpperStarCompOfEq Λ hΦ)
    (leftDerivedUpperStarCompOfEq Λ (rfl : p₁ ≫ g = p₁ ≫ g))
    (leftDerivedUpperStarCompOfEq Λ hw) B
    (pullbackSquareComparison_hom_app_eq_compOfEq Λ (CommSq.mk hb)
      (rfl : Φt ≫ Gt = Φt ≫ Gt) hb (L((p)^*⟦Λ⟧).obj B))
    (pullbackSquareComparison_hom_app_eq_compOfEq Λ (CommSq.mk hΦ)
      (rfl : p₁ ≫ g = p₁ ≫ g) hΦ B)
    (leftDerivedUpperStarCompOfEq_hom_app_assoc Λ (rfl : Φt ≫ Gt = Φt ≫ Gt) hp hH hΦ B)
    (leftDerivedUpperStarCompOfEq_hom_app_assoc Λ hb hΦ hH hw B)
    (leftDerivedUpperStarCompOfEq_hom_app_assoc Λ hp₁ (rfl : p₁ ≫ g = p₁ ≫ g)
      (rfl : p₁ ≫ g = p₁ ≫ g) hw B)

end SchemeCube

section SchemeExchange

variable {X X₁ T T₁ S S₁ : Scheme.{u}} {M : NearbyCyclesModel T S}
  {M₁ : NearbyCyclesModel T₁ S₁} {p : T ⟶ X} {p₁ : T₁ ⟶ X₁} {g : X₁ ⟶ X} {Φt : T₁ ⟶ T}
  {s : S₁ ⟶ S} {Gt : T ⟶ T} {sG : S ⟶ S} {G₁t : T₁ ⟶ T₁} {sG₁ : S₁ ⟶ S₁}

/-- For a morphism of models `Φ : M₁ ⟶ M` over `Φt ≫ p = p₁ ≫ g` and endomorphisms of models
`G` of `M` over `X` and `G₁` of `M₁` over `X₁` with `G₁ ≫ Φ = Φ ≫ G`, the comparison
`m = αΦ ≫ Ψ₁(pΦ⁻¹ ≫ Lp₁^*(e))` carries the action `αG ≫ Ψ(cG⁻¹)` of `G` on `Ψ_M(Lp^* B)` to the
action of `G₁` on `Ψ_{M₁}(Lp₁^* B₁)`. -/
theorem nearbyExchange_action (Φ : M₁.Hom M Φt s) (G : M.Hom M Gt sG)
    (G₁ : M₁.Hom M₁ G₁t sG₁) (hp : Gt ≫ p = p) (hp₁ : G₁t ≫ p₁ = p₁) (hΦ : Φt ≫ p = p₁ ≫ g)
    (htot : G₁.total ≫ Φ.total = Φ.total ≫ G.total)
    (hgen : G₁.generic ≫ Φ.generic = Φ.generic ≫ G.generic)
    (hb : G₁t ≫ Φt = Φt ≫ Gt) (hs : sG₁ ≫ s = s ≫ sG)
    {B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))}
    {B₁ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₁) Ab.{u + 1})
      (condensedRingObj Λ X₁))}
    (e : L((g)^*⟦Λ⟧).obj B ⟶ B₁)
    (act : L((sG)^*⟦Λ⟧).obj ((M.nearbyCycles Λ).obj (L((p)^*⟦Λ⟧).obj B)) ⟶
      (M.nearbyCycles Λ).obj (L((p)^*⟦Λ⟧).obj B))
    (hact : act = (G.pullbackExchange Λ).app (L((p)^*⟦Λ⟧).obj B) ≫
      (M.nearbyCycles Λ).map ((leftDerivedUpperStarCompOfEq Λ hp).inv.app B))
    (act₁ : L((sG₁)^*⟦Λ⟧).obj ((M₁.nearbyCycles Λ).obj (L((p₁)^*⟦Λ⟧).obj B₁)) ⟶
      (M₁.nearbyCycles Λ).obj (L((p₁)^*⟦Λ⟧).obj B₁))
    (hact₁ : act₁ = (G₁.pullbackExchange Λ).app (L((p₁)^*⟦Λ⟧).obj B₁) ≫
      (M₁.nearbyCycles Λ).map ((leftDerivedUpperStarCompOfEq Λ hp₁).inv.app B₁))
    (m : L((s)^*⟦Λ⟧).obj ((M.nearbyCycles Λ).obj (L((p)^*⟦Λ⟧).obj B)) ⟶
      (M₁.nearbyCycles Λ).obj (L((p₁)^*⟦Λ⟧).obj B₁))
    (hm : m = (Φ.pullbackExchange Λ).app (L((p)^*⟦Λ⟧).obj B) ≫
      (M₁.nearbyCycles Λ).map ((pullbackSquareComparison Λ (CommSq.mk hΦ)).inv.app B ≫
        L((p₁)^*⟦Λ⟧).map e)) :
    L((s)^*⟦Λ⟧).map act ≫ m =
      (pullbackSquareComparison Λ (CommSq.mk hs)).hom.app
          ((M.nearbyCycles Λ).obj (L((p)^*⟦Λ⟧).obj B)) ≫
        L((sG₁)^*⟦Λ⟧).map m ≫ act₁ :=
  by
  fo_apply extension_exchange_action using (G.pullbackExchange Λ), (G₁.pullbackExchange Λ),
    (Φ.pullbackExchange Λ), (pullbackSquareComparison Λ (CommSq.mk hs)),
    (pullbackSquareComparison Λ (CommSq.mk hb)), (leftDerivedUpperStarCompOfEq Λ hp),
    (leftDerivedUpperStarCompOfEq Λ hp₁), (pullbackSquareComparison Λ (CommSq.mk hΦ)), e,
    (nearbyPullbackExchange_square Λ G₁ Φ Φ G htot hgen hb hs (L((p)^*⟦Λ⟧).obj B)),
    (extension_cube_coherence_schemes Λ hp hp₁ hΦ hb B), act, hact, act₁, hact₁, m, hm

end SchemeExchange

section Action

variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] {ι' : A →+* endStrictRing κ}
  {Y : Scheme.{u}} {f' : Y ⟶ Spec (.of A)}

/-- The defining formula of `nearbyCyclesAction`. -/
theorem nearbyCyclesAction_eq_exchange
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y)))
    (σ : Gal(endGenericClosure κ/endField κ)) (hσ : (strictRingGalois σ).comp ι' = ι') :
    nearbyCyclesAction Λ f' B σ hσ =
      ((traitNearbyModelGalois f' σ hσ).pullbackExchange Λ).app (strictChartPullback Λ ι' f' B) ≫
        ((traitNearbyModel ι' f').nearbyCycles Λ).map
          ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app B) := by
  unfold nearbyCyclesAction
  transport_rfl

end Action

variable {k k₁ : Type u} [Field k] [Field k₁] [Algebra k k₁]
  {X X₁ : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))} {f₁ : X₁ ⟶ Spec (.of (endRing k₁))}
  (g : X₁ ⟶ X) (hg : g ≫ f = f₁ ≫ Spec.map (CommRingCat.ofHom (endRingMap k k₁)))

section Map

/-- The square `Φ ≫ p = p₁ ≫ g` of the map of strict charts and the projections. -/
theorem strictChartExtensionMap_commSq :
    CommSq (strictChartExtensionMap g hg) (strictChartProjection (endStrictRingHom k₁) f₁)
      (strictChartProjection (endStrictRingHom k) f) g :=
  CommSq.mk (strictChartExtensionMap_projection g hg)

/-- **The comparison of nearby cycles** `Ls^* Ψ(B^nr) ⟶ Ψ(B₁^nr)` along the extension of the
constants: the pullback exchange of `traitNearbyModelExtensionMap g hg`, then `Ψ` of the
comparison `LΦ^* Lp^* B ≅ Lp₁^* Lg^* B` and of `Lp₁^*(e)`. -/
def nearbyExtensionMap
    {B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))}
    {B₁ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₁) Ab.{u + 1})
      (condensedRingObj Λ X₁))}
    (e : L((g)^*⟦Λ⟧).obj B ⟶ B₁) :
    L((strictChartSpecialExtensionMap g hg)^*⟦Λ⟧).obj (chartNearbyCycles Λ (endStrictRingHom k) f B) ⟶
      chartNearbyCycles Λ (endStrictRingHom k₁) f₁ B₁ :=
  ((traitNearbyModelExtensionMap g hg).pullbackExchange Λ).app (strictChartPullback Λ (endStrictRingHom k) f B) ≫
    ((traitNearbyModel (endStrictRingHom k₁) f₁).nearbyCycles Λ).map
      ((pullbackSquareComparison Λ (strictChartExtensionMap_commSq g hg)).inv.app B ≫
        L((strictChartProjection (endStrictRingHom k₁) f₁)^*⟦Λ⟧).map e)

theorem nearbyExtensionMap_eq
    {B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))}
    {B₁ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₁) Ab.{u + 1})
      (condensedRingObj Λ X₁))}
    (e : L((g)^*⟦Λ⟧).obj B ⟶ B₁) :
    nearbyExtensionMap Λ g hg e =
      ((traitNearbyModelExtensionMap g hg).pullbackExchange Λ).app
          (strictChartPullback Λ (endStrictRingHom k) f B) ≫
        ((traitNearbyModel (endStrictRingHom k₁) f₁).nearbyCycles Λ).map
          ((pullbackSquareComparison Λ (strictChartExtensionMap_commSq g hg)).inv.app B ≫
            L((strictChartProjection (endStrictRingHom k₁) f₁)^*⟦Λ⟧).map e) := by
  unfold nearbyExtensionMap
  transport_rfl

/-- If the map of strict charts is an isomorphism and `e` is an isomorphism, so is
`nearbyExtensionMap`. -/
theorem isIso_nearbyExtensionMap [Finite k] [Finite k₁]
    [IsIso (strictChartExtensionMap g hg)]
    {B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))}
    {B₁ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₁) Ab.{u + 1})
      (condensedRingObj Λ X₁))}
    (e : L((g)^*⟦Λ⟧).obj B ⟶ B₁) [IsIso e] :
    IsIso (nearbyExtensionMap Λ g hg e) := by
  have : IsIso (traitNearbyModelExtensionMap g hg).total :=
    inferInstanceAs (IsIso (strictChartExtensionMap g hg))
  have : IsIso (traitNearbyModelExtensionMap g hg).generic :=
    isIso_traitNearbyGenericExtensionMap
  have : IsIso ((traitNearbyModelExtensionMap g hg).pullbackExchange Λ) :=
    NearbyCyclesModel.Hom.isIso_pullbackExchange_of_isIso Λ _
  unfold nearbyExtensionMap
  infer_instance

end Map

section Galois

/-- The Galois automorphisms commute with the morphism of models on total spaces. -/
theorem traitNearbyModelGalois_total_comm (σ : Gal(endGenericClosure k/endField k))
    (σ₁ : Gal(endGenericClosure k₁/endField k₁))
    (h : ∀ x, endClosureMap k k₁ (σ x) = σ₁ (endClosureMap k k₁ x))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k)
    (hσ₁ : (strictRingGalois σ₁).comp (endStrictRingHom k₁) = endStrictRingHom k₁) :
    (traitNearbyModelGalois f₁ σ₁ hσ₁).total ≫ (traitNearbyModelExtensionMap g hg).total =
      (traitNearbyModelExtensionMap g hg).total ≫ (traitNearbyModelGalois f σ hσ).total :=
  strictChartGalois_comp_strictChartExtensionMap g hg σ σ₁ h hσ hσ₁

/-- The Galois automorphisms commute with the morphism of models on geometric generic
fibres. -/
theorem traitNearbyModelGalois_generic_comm (σ : Gal(endGenericClosure k/endField k))
    (σ₁ : Gal(endGenericClosure k₁/endField k₁))
    (h : ∀ x, endClosureMap k k₁ (σ x) = σ₁ (endClosureMap k k₁ x))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k)
    (hσ₁ : (strictRingGalois σ₁).comp (endStrictRingHom k₁) = endStrictRingHom k₁) :
    (traitNearbyModelGalois f₁ σ₁ hσ₁).generic ≫ (traitNearbyModelExtensionMap g hg).generic =
      (traitNearbyModelExtensionMap g hg).generic ≫ (traitNearbyModelGalois f σ hσ).generic :=
  traitNearbyGenericGalois_comp_traitNearbyGenericExtensionMap g hg σ σ₁ h hσ hσ₁

/-- **Galois compatibility.** If `endClosureMap k k₁` intertwines `σ` and `σ₁`, the map of
stalks of nearby cycles induced by `nearbyExtensionMap` intertwines, on cohomology, the action of
`σ` at `x` with the action of `σ₁` at `x₁`. -/
theorem nearbyExtension_pointStalkAction
    (σ : Gal(endGenericClosure k/endField k)) (σ₁ : Gal(endGenericClosure k₁/endField k₁))
    (h : ∀ x, endClosureMap k k₁ (σ x) = σ₁ (endClosureMap k k₁ x))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k)
    (hσ₁ : (strictRingGalois σ₁).comp (endStrictRingHom k₁) = endStrictRingHom k₁)
    {B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))}
    {B₁ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₁) Ab.{u + 1})
      (condensedRingObj Λ X₁))}
    (e : L((g)^*⟦Λ⟧).obj B ⟶ B₁) {F F₁ : Type u} [CommRing F] [CommRing F₁]
    (x : Spec (.of F) ⟶ strictChartSpecial (endStrictRingHom k) f)
    (x₁ : Spec (.of F₁) ⟶ strictChartSpecial (endStrictRingHom k₁) f₁)
    (eF : Spec (.of F₁) ⟶ Spec (.of F)) (hx : x₁ ≫ strictChartSpecialExtensionMap g hg = eF ≫ x)
    (τ : F →+* F) (τ₁ : F₁ →+* F₁)
    (hxσ : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)
    (hxσ₁ : x₁ ≫ strictChartSpecialGalois f₁ σ₁ hσ₁ = Spec.map (CommRingCat.ofHom τ₁) ≫ x₁)
    (he : Spec.map (CommRingCat.ofHom τ₁) ≫ eF = eF ≫ Spec.map (CommRingCat.ofHom τ)) (n : ℤ)
    (y : pointStalkCohomology Λ (ι := endStrictRingHom k) f
      (chartNearbyCycles Λ (endStrictRingHom k) f B) x n) :
    ((DerivedCategory.homologyFunctor _ n).map
        (pointStalkPullback Λ (ι := endStrictRingHom k) (ι₁ := endStrictRingHom k₁)
          (strictChartSpecialExtensionMap g hg) (nearbyExtensionMap Λ g hg e) x x₁ eF hx)).hom
        (((DerivedCategory.homologyFunctor _ n).map
          (pointStalkAction Λ (ι := endStrictRingHom k) f
            (chartNearbyCycles Λ (endStrictRingHom k) f B)
            (nearbyCyclesAction (ι := endStrictRingHom k) Λ f B) x σ hσ τ hxσ)).hom y) =
      ((DerivedCategory.homologyFunctor _ n).map
          (pointStalkAction Λ (ι := endStrictRingHom k₁) f₁
            (chartNearbyCycles Λ (endStrictRingHom k₁) f₁ B₁)
            (nearbyCyclesAction (ι := endStrictRingHom k₁) Λ f₁ B₁) x₁ σ₁ hσ₁ τ₁ hxσ₁)).hom
        (((DerivedCategory.homologyFunctor _ n).map
          (pointStalkPullback Λ (ι := endStrictRingHom k) (ι₁ := endStrictRingHom k₁)
            (strictChartSpecialExtensionMap g hg) (nearbyExtensionMap Λ g hg e) x x₁ eF
            hx)).hom y) :=
  pointStalkPullback_pointStalkAction Λ (ι := endStrictRingHom k) (ι₁ := endStrictRingHom k₁)
    (strictChartSpecialExtensionMap g hg) (nearbyExtensionMap Λ g hg e) x x₁ eF hx
    (nearbyCyclesAction (ι := endStrictRingHom k) Λ f B)
    (nearbyCyclesAction (ι := endStrictRingHom k₁) Λ f₁ B₁) σ hσ σ₁ hσ₁ τ τ₁ hxσ hxσ₁
    (strictChartSpecialGalois_comp_strictChartSpecialExtensionMap g hg σ σ₁ h hσ hσ₁) he
    (by
      fo_apply nearbyExchange_action using Λ, (traitNearbyModelExtensionMap g hg),
        (traitNearbyModelGalois f σ hσ), (traitNearbyModelGalois f₁ σ₁ hσ₁),
        (strictChartGalois_projection (f := f) σ hσ),
        (strictChartGalois_projection (f := f₁) σ₁ hσ₁),
        (strictChartExtensionMap_projection g hg),
        (traitNearbyModelGalois_total_comm g hg σ σ₁ h hσ hσ₁),
        (traitNearbyModelGalois_generic_comm g hg σ σ₁ h hσ hσ₁),
        (strictChartGalois_comp_strictChartExtensionMap g hg σ σ₁ h hσ hσ₁),
        (strictChartSpecialGalois_comp_strictChartSpecialExtensionMap g hg σ σ₁ h hσ hσ₁), e,
        (nearbyCyclesAction (ι := endStrictRingHom k) Λ f B σ hσ),
        (nearbyCyclesAction_eq_exchange (ι' := endStrictRingHom k) (f' := f) Λ B σ hσ),
        (nearbyCyclesAction (ι := endStrictRingHom k₁) Λ f₁ B₁ σ₁ hσ₁),
        (nearbyCyclesAction_eq_exchange (ι' := endStrictRingHom k₁) (f' := f₁) Λ B₁ σ₁ hσ₁),
        (nearbyExtensionMap Λ g hg e), (nearbyExtensionMap_eq Λ g hg e))
    n y

end Galois

end Langlands.Henniart.Laumon
