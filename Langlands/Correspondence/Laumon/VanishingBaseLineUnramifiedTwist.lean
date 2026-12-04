import Langlands.Correspondence.Laumon.VanishingBaseLineTwistSquare
import Langlands.Correspondence.Laumon.VanishingStalkFromNearby

/-!
# The unramified twist at a rational point from a system of twists

For a functorial and equivariant system `S` of maps on the vanishing cycles of a chart over the
end trait with a system `θ` of twists by complexes from `Spec k` (`IsVanishingBaseLineSystem`),
and the facts on the unramified line of `UnramifiedStrictLineStatement`, this module proves
`IsChartUnramifiedTwist` at every rational point for every family `B' i ≅ B i ⊗ L|_X`
(`isChartUnramifiedTwist_of`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Point

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
  {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
  (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
  (τ : F →+* F) (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)

set_option maxHeartbeats 1000000 in
/-- The stalk action of maps `act σ` followed by endomorphisms `e σ` of the complex is the stalk
action of `act` followed by the stalk map of `e σ`. -/
theorem pointStalkAction_comp
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f))))
    (act : ∀ (g : Gal(endGenericClosure k/endField k)) (hg : (strictRingGalois g).comp ι = ι),
      L((strictChartSpecialGalois f g hg)^*⟦Λ⟧).obj C ⟶ C)
    (e : ∀ (g : Gal(endGenericClosure k/endField k)) (_ : (strictRingGalois g).comp ι = ι),
      C ⟶ C) :
    pointStalkAction Λ f C (fun g hg => act g hg ≫ e g hg) x σ hσ τ hx =
      pointStalkAction Λ f C act x σ hσ τ hx ≫ pointComplexMap Λ (L((x)^*⟦Λ⟧).map (e σ hσ)) := by
  rw [pointStalkAction_eq_transport, pointStalkAction_eq_transport,
    pointStalkSemilinearTransport_eq, pointStalkSemilinearTransport_eq]
  dsimp only [pointComplexMap]
  rw [← Functor.map_comp, ← Adjunction.homEquiv_naturality_right]
  simp only [Functor.map_comp, Category.assoc]

/-- A map `h : C ⟶ C'` intertwining maps `act σ` on `C` with `act' σ` followed by an
endomorphism `e σ` of `C'` intertwines the stalk actions at the lift of a rational point with the
stalk action of `act'` followed by the stalk map of `e σ`. -/
theorem rationalPointStalkAction_map_eq {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
    {C C' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f)))}
    (act : ∀ (g : Gal(endGenericClosure k/endField k))
      (hg : (strictRingGalois g).comp (endStrictRingHom k) = endStrictRingHom k),
      L((strictChartSpecialGalois f g hg)^*⟦Λ⟧).obj C ⟶ C)
    (act' : ∀ (g : Gal(endGenericClosure k/endField k))
      (hg : (strictRingGalois g).comp (endStrictRingHom k) = endStrictRingHom k),
      L((strictChartSpecialGalois f g hg)^*⟦Λ⟧).obj C' ⟶ C')
    (h : C ⟶ C')
    (e : ∀ (g : Gal(endGenericClosure k/endField k))
      (_ : (strictRingGalois g).comp (endStrictRingHom k) = endStrictRingHom k), C' ⟶ C')
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (σ : Gal(endGenericClosure k/endField k))
    (w : act σ (strictRingGalois_comp_endStrictRingHom σ) ≫ h =
      L((strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧).map h ≫
        act' σ (strictRingGalois_comp_endStrictRingHom σ) ≫
          e σ (strictRingGalois_comp_endStrictRingHom σ)) :
    rationalPointStalkAction Λ C act x₀ hx₀ σ ≫
        pointComplexMap Λ (L((rationalStrictChartPoint x₀ hx₀)^*⟦Λ⟧).map h) =
      pointComplexMap Λ (L((rationalStrictChartPoint x₀ hx₀)^*⟦Λ⟧).map h) ≫
        rationalPointStalkAction Λ C' act' x₀ hx₀ σ ≫
        pointComplexMap Λ (L((rationalStrictChartPoint x₀ hx₀)^*⟦Λ⟧).map
          (e σ (strictRingGalois_comp_endStrictRingHom σ))) := by
  have hn := pointStalkAction_naturality Λ (rationalStrictChartPoint (f := f) x₀ hx₀) σ
    (strictRingGalois_comp_endStrictRingHom σ) (strictResidueGalois (k := k) σ)
    (rationalStrictChartPoint_galois x₀ hx₀ σ) act (fun g hg => act' g hg ≫ e g hg) h w
  exact hn.trans (congrArg
    (pointComplexMap Λ (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).map h) ≫ ·)
    (pointStalkAction_comp Λ (rationalStrictChartPoint (f := f) x₀ hx₀) σ
      (strictRingGalois_comp_endStrictRingHom σ) (strictResidueGalois (k := k) σ)
      (rationalStrictChartPoint_galois x₀ hx₀ σ) C' act' e))

end Point

/-- If `a ≫ e = e ≫ b ≫ s` and `s` acts on the values of `H` as the scalar `c`, then `H e`
intertwines `H a` with `H b` up to `c`. -/
theorem isTwistedIntertwining_of_comp {𝒟 : Type*} [Category 𝒟] {R : Type*} [Ring R]
    (H : 𝒟 ⥤ ModuleCat R) {P Q : 𝒟} (a : P ⟶ P) (b : Q ⟶ Q) (e : P ⟶ Q) (s : Q ⟶ Q) (c : R)
    (h : a ≫ e = e ≫ b ≫ s) (hs : ∀ v, (H.map s).hom v = c • v) :
    IsTwistedIntertwining (H.map a) (H.map b) (H.map e) c := by
  intro v
  rw [← map_comp_apply, h, map_comp_apply, map_comp_apply, hs]

section Intertwining

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
  {Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  {W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
    Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k))))}
  {S : VanishingCyclesMaps (endStrictRingHom k) f}

/-- The map of stalk complexes `Φ(B') ⟶ Φ(B)` induced by `B' ≅ B ⊗ W₀|_X` and a trivialization
`t` of `W` intertwines in each degree the arithmetic actions at the lift of a rational point up
to the scalar by which the stalk map of `specialBaseLineActionScalar` acts. -/
theorem isTwistedIntertwining_baseLineTrivialization (hF : S.IsFunctorial)
    (hE : S.IsEquivariant) {hW : IsDualizable (strictBaseLine f Λ W₀)}
    {B B' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))} (κ : B' ≅ B ⊗ chartBaseLine f Λ W₀)
    {θB : vanishingCycles Λ (ι := endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀) ⟶
      vanishingCycles Λ (ι := endStrictRingHom k) f B ⊗
        L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀)}
    (htw : IsVanishingBaseLineTwist f Λ W₀ S hW B θB)
    (htr : IsVanishingBaseLineTrivialization f Λ W₀ S B θB)
    (t : strictBaseLine f Λ W₀ ≅ 𝟙_ _) (x₀ : Spec (.of k) ⟶ X)
    (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (σ : Gal(endGenericClosure k/endField k)) (n : ℤ) (c : MonObj.Γ Λ)
    (hc : ∀ v, ((DerivedCategory.homologyFunctor _ n).map (pointComplexMap Λ
        (L((rationalStrictChartPoint x₀ hx₀)^*⟦Λ⟧).map
          ((ρ_ (vanishingCycles Λ (ι := endStrictRingHom k) f B)).inv ≫
            vanishingCycles Λ (ι := endStrictRingHom k) f B ◁
              specialBaseLineActionScalar f Λ W₀ t σ (strictRingGalois_comp_endStrictRingHom σ) ≫
            (ρ_ (vanishingCycles Λ (ι := endStrictRingHom k) f B)).hom)))).hom v = c • v) :
    IsTwistedIntertwining
      ((DerivedCategory.homologyFunctor _ n).map
        (rationalPointStalkAction Λ (vanishingCycles Λ (ι := endStrictRingHom k) f B')
          (S.act Λ B') x₀ hx₀ σ))
      ((DerivedCategory.homologyFunctor _ n).map
        (rationalPointStalkAction Λ (vanishingCycles Λ (ι := endStrictRingHom k) f B)
          (S.act Λ B) x₀ hx₀ σ))
      ((DerivedCategory.homologyFunctor _ n).map (pointComplexMap Λ
        (L((rationalStrictChartPoint x₀ hx₀)^*⟦Λ⟧).map
          (S.map Λ (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map κ.hom ≫
            (strictBaseLineTrivialization f Λ W₀ B t).hom)))))
      c :=
  isTwistedIntertwining_of_comp _ _ _ _ _ c
    (rationalPointStalkAction_map_eq Λ (S.act Λ B') (S.act Λ B) _
      (fun g hg => (ρ_ (vanishingCycles Λ (ι := endStrictRingHom k) f B)).inv ≫
        vanishingCycles Λ (ι := endStrictRingHom k) f B ◁
          specialBaseLineActionScalar f Λ W₀ t g hg ≫
        (ρ_ (vanishingCycles Λ (ι := endStrictRingHom k) f B)).hom)
      x₀ hx₀ σ (act_comp_map_baseLineTrivialization hF hE κ htw htr t σ)) hc

end Intertwining

section Unramified

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ

/-- The unramified twist at a rational point follows from a system of twists of vanishing cycles
for a functorial and equivariant system `S` and from `UnramifiedStrictLineStatement`, for every
family of inputs `B' i ≅ B i ⊗ L|_X`. -/
theorem isChartUnramifiedTwist_of (hU : UnramifiedStrictLineStatement.{u})
    (S : VanishingCyclesMaps (endStrictRingHom k) f) (hF : S.IsFunctorial)
    (hE : S.IsEquivariant) (θ : VanishingBaseLineTwistFamily f)
    (hθ : IsVanishingBaseLineSystem f S θ)
    (χ : LocalNumerical.ladicUnramifiedCharacters (LaurentSeries k)
      (SeparableClosure (LaurentSeries k)) ℓ)
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    {I : Type*}
    (B B' : I → DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λℓ X)))
    (κ : ∀ i, B' i ≅ B i ⊗ chartBaseLine f Λℓ (unramifiedLineComplex ℓ χ)) :
    IsChartUnramifiedTwist ℓ f χ S x₀ hx₀ B B' κ := by
  obtain ⟨hdual, hchart⟩ := hU k ℓ χ
  obtain ⟨hne, hsc⟩ := hchart X f
  obtain ⟨hW, hθW⟩ := hθ.1 Λℓ (unramifiedLineComplex ℓ χ) hdual
  refine ⟨hne, fun i t => ?_⟩
  have : IsIso (S.map Λℓ (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λℓ⟧).map (κ i).hom ≫
      (strictBaseLineTrivialization f Λℓ (unramifiedLineComplex ℓ χ) (B i) t).hom)) :=
    VanishingCyclesMaps.isIso_map S hF Λℓ _
  refine ⟨by dsimp only [pointComplexMap]; infer_instance, fun n σ' => ?_⟩
  exact isTwistedIntertwining_baseLineTrivialization hF hE (κ i) (hθW (B i)).1 (hθW (B i)).2 t
    x₀ hx₀ (completionRestriction k σ') n _ (hsc x₀ hx₀ t σ' _ n)

end Unramified

end Langlands.Henniart.Laumon
