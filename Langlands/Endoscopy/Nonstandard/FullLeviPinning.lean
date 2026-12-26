import Langlands.Endoscopy.Weighted.SplittingFieldLift
import Langlands.Endoscopy.Weighted.RationalKostant
import Langlands.Endoscopy.LocalDuality.PinnedCentre

/-! # Coordinates of a Galois-stable pinning in the based datum of a rational chamber -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Endoscopy.LocalDuality

namespace Langlands.Endoscopy.Weighted.FullLevi

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Coordinates

variable {K : Type*} [Field K] {M : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom M.X.hom] {D : Nonstandard.BasedDatum}

/-- An isomorphism from the root datum of `D` to the root datum of a split pinning gives Levi
coordinates of the pinning at the full set of simple roots. -/
def leviCoordinates (p : SplitPinning M) (E : RootPairing.Equiv D.datum p.rootDatum) :
    LeviCoordinates p D Set.univ where
  weight := E.weightEquiv
  index := E.indexEquiv.symm.trans (Equiv.Set.univ D.I).symm
  root i := by
    change E.weightMap (D.datum.root (E.indexEquiv.symm i)) = _
    rw [RootPairing.Hom.root_weightMap_apply, Equiv.apply_symm_apply]
  pairing i χ := by
    change p.rootDatum.toLinearMap (E.weightEquiv χ) (p.rootDatum.coroot i) =
      D.datum.toLinearMap χ (D.datum.coroot (E.indexEquiv.symm i))
    rw [RootPairing.Equiv.toLinearMap_weightEquiv, RootPairing.Equiv.coweightEquiv_apply,
      RootPairing.Hom.coroot_coweightMap_apply]

theorem leviCoordinates_weight (p : SplitPinning M) (E : RootPairing.Equiv D.datum p.rootDatum)
    (χ : D.X) : (leviCoordinates p E).weight χ = E.weightMap χ := rfl

end Coordinates

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]

local notation "Ω" => SeparableClosure F

local instance fullLeviPinningAffine {E : Type} [Field E] [Algebra F E] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F E)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F E))
  infer_instance

open SplittingFieldLift in
/-- **Coordinates of a Galois-stable pinning.** Let `P` be a pinning of `G` over `K` whose
ordinary Galois action preserves its chamber, and let a finite action `ρ ∘ π` realize this
action after identifying `K` with the separable closure `Ω` through `φ`. For any pinning `Q` of
`G` over `Ω` whose ordinary Galois action preserves its pinning, a point `g` of `G` over `Ω`
conjugates the torus of the transported pinning of `P` onto that of `Q`, and the induced
isomorphism of root data gives Levi coordinates of `Q` compatible with `ρ ∘ π`. -/
theorem exists_compatibleCoordinates (P : GaloisPinningData F K G)
    (hc : ∀ τ : K ≃ₐ[F] K, P.galoisAction τ = (P.starAction τ).val)
    {Γ : Type*} [Group Γ] [Finite Γ] (π : UnramifiedQuotient F Γ)
    {ρ : Γ →* (pinningDatum P).datum.Aut} (φ : Ω ≃ₐ[F] K)
    (hr : ∀ τ : Gal(Ω/F), ρ (π.proj τ) = P.galoisAction ((φ.symm.trans τ).trans φ))
    (Q : GaloisPinningData F Ω G) (hQ : ∀ τ : Gal(Ω/F), KostantGalois.PreservesPinning τ Q) :
    ∃ (g : Over.mk (𝟙 (Spec (CommRingCat.of Ω))) ⟶
        ((GroupScheme.baseChange (algebraBaseMap F Ω)).obj G).X)
      (t : (sepPin φ P).toSplitPinning.torus ≅ Q.toSplitPinning.torus)
      (E : RootPairing.Equiv (pinningDatum P).datum Q.toSplitPinning.rootDatum),
      (sepPin φ P).toSplitPinning.inclusion ≫
          (((GroupScheme.baseChange (algebraBaseMap F Ω)).obj G).innerIso g).hom =
        CommGroupScheme.groupHom t.hom ≫ Q.toSplitPinning.inclusion ∧
      (∀ χ, E.weightMap χ = characterLattice.congr t ((sepDatum φ P).weightMap χ)) ∧
      RationalKostant.Compatible π ρ Q (leviCoordinates Q.toSplitPinning E) := by
  obtain ⟨g, t, e, hg, he, -, hstar⟩ :=
    StarActionIndependence.starActionIndependence F Ω G (sepPin φ P) Q
  refine ⟨g, t, e.comp (sepDatum φ P), hg, fun χ => ?_, ⟨hQ, fun τ χ => ?_⟩⟩
  · exact congrFun he ((sepDatum φ P).weightMap χ)
  · let τ' : K ≃ₐ[F] K := (φ.symm.trans τ).trans φ
    have hgal := congrArg (fun f : RootPairing.Equiv _ _ => f.weightMap χ)
      (sepDatum_comp_galoisAction φ P τ)
    have hst := congrArg (fun f : RootPairing.Equiv _ _ => f.weightMap χ)
      (sepDatum_comp_starAction φ P τ)
    have hQs := congrArg (fun f : RootPairing.Equiv _ _ => f.weightMap ((sepDatum φ P).weightMap χ))
      (hstar τ)
    have hQg := Q.starAction_eq_galoisAction τ (hQ τ).1
    beta_reduce at hgal hst hQs
    change (Q.galoisAction τ).weightEquiv (e.weightMap ((sepDatum φ P).weightMap χ)) =
      e.weightMap ((sepDatum φ P).weightMap ((ρ (π.proj τ)).weightEquiv χ))
    rw [hr τ, RootPairing.Equiv.weightEquiv_apply, RootPairing.Equiv.weightEquiv_apply, ← hQg]
    change _ = e.weightMap (((sepDatum φ P).comp (P.galoisAction τ')).weightMap χ)
    rw [hc τ']
    refine hQs.symm.trans ?_
    exact congrArg (fun x => e.toHom.weightMap x) hst.symm

end Langlands.Endoscopy.Weighted.FullLevi
