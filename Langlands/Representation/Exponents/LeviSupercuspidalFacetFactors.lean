import Langlands.Representation.Exponents.LeviSupercuspidalTwoParabolicFactors
import Langlands.Representation.Exponents.ExactFunctorJordanHolderTransport
import Langlands.Representation.Exponents.LeviSupercuspidalInductionFiniteLengthReduction
import Langlands.Representation.Exponents.LeviParabolicTransitivityProof
import Langlands.Representation.Filtration.JordanHolderTransportProof

/-! # A wall crossing between two parabolics with a common Levi

Two parabolics `P_x` and `P_y` with Levi `M`, contained in one parabolic `P_μ = S U_μ`, whose
traces `Q_x`, `Q_y` on `S` are the only parabolics of `S` with Levi `M`: the maximal-Levi
case in `S` and induction in stages through `P_μ` give equal Jordan–Hölder factors of the
inductions from `P_x` and `P_y`.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance facetPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]

/-- A finite composition series gives finite group-algebra length. -/
theorem hasFiniteLength_of_hasCompositionSeriesLength {H : Type u} [Group H] [TopologicalSpace H]
    {A : SmoothRep.{0, u, v} ℂ H} {n : ℕ}
    (h : HasCompositionSeriesLength (SmoothRep.toRep.obj A) n) : A.HasFiniteLength := by
  obtain ⟨s, hs⟩ := h
  have hlen := repLength_eq_of_hasSimpleFactors s hs
  have hne : repLength (SmoothRep.toRep.obj A).ρ ≠ ⊤ := by
    rw [hlen]
    exact ENat.natCast_ne_top n
  exact Module.length_ne_top_iff.mp hne

/-- **Wall crossing.** Let `P_x = M N_x` and `P_y = M N_y` be actual parabolics of `G` with
the same Levi embedding, both contained in an actual parabolic `P_μ = S U_μ`. Let `Q_x` and
`Q_y` be actual parabolics of `S` with Levi `M`, with the same Levi embedding into `S`,
whose images in `G` are `S ∩ P_x` and `S ∩ P_y`, and such that every actual parabolic of
`S` with that Levi embedding has the range of `Q_x` or `Q_y`. Then, for `ρ` irreducible
supercuspidal, `i_{P_x} ρ` and `i_{P_y} ρ` have the same Jordan–Hölder factors. -/
theorem haveSameJordanHolderFactors_of_facet
    (hfilt : LeviJacquetInductionSupercuspidalFiltrationStatement.{u, v})
    (hns : LeviJacquetInductionNoSupercuspidalStatement.{u, v})
    (hhom : LeviSupercuspidalAssociationHomStatement.{u, v})
    (hfl : LeviSupercuspidalInductionFiniteLengthStatement.{u, v})
    (hG : IsConnectedReductive G)
    {M Px Nx Py Ny Pμ S Uμ Qx Ux Qy Uy : GroupScheme (Spec (CommRingCat.of k))}
    (px : Px ⟶ G) (lx : M ⟶ Px) (rx : Nx ⟶ Px)
    (hpx : IsParabolicSubgroup px) (hlx : IsRationalLeviSubgroup lx)
    (hrx : LeviSubgroup.IsGeometricUnipotentRadical rx)
    (hmulx : IsIso (subgroupMultiplication lx rx))
    (py : Py ⟶ G) (ly : M ⟶ Py) (ry : Ny ⟶ Py)
    (hpy : IsParabolicSubgroup py) (hly : IsRationalLeviSubgroup ly)
    (hry : LeviSubgroup.IsGeometricUnipotentRadical ry)
    (hmuly : IsIso (subgroupMultiplication ly ry))
    (pμ : Pμ ⟶ G) (lμ : S ⟶ Pμ) (rμ : Uμ ⟶ Pμ)
    (hpμ : IsParabolicSubgroup pμ) (hlμ : IsRationalLeviSubgroup lμ)
    (hrμ : LeviSubgroup.IsGeometricUnipotentRadical rμ)
    (hmulμ : IsIso (subgroupMultiplication lμ rμ))
    (qx : Qx ⟶ S) (mx : M ⟶ Qx) (ux : Ux ⟶ Qx)
    (hqx : IsParabolicSubgroup qx) (hmx : IsRationalLeviSubgroup mx)
    (hux : LeviSubgroup.IsGeometricUnipotentRadical ux)
    (hmulqx : IsIso (subgroupMultiplication mx ux))
    (qy : Qy ⟶ S) (my : M ⟶ Qy) (uy : Uy ⟶ Qy)
    (hqy : IsParabolicSubgroup qy) (hmy : IsRationalLeviSubgroup my)
    (huy : LeviSubgroup.IsGeometricUnipotentRadical uy)
    (hmulqy : IsIso (subgroupMultiplication my uy))
    (hmxy : my ≫ qy = mx ≫ qx)
    (hcx : mx ≫ qx ≫ lμ ≫ pμ = lx ≫ px) (hcy : my ≫ qy ≫ lμ ≫ pμ = ly ≫ py)
    (hlex : pointImage px ≤ pointImage pμ) (hley : pointImage py ≤ pointImage pμ)
    (hinfx : pointImage (qx ≫ lμ ≫ pμ) = pointImage (lμ ≫ pμ) ⊓ pointImage px)
    (hinfy : pointImage (qy ≫ lμ ≫ pμ) = pointImage (lμ ≫ pμ) ⊓ pointImage py)
    (hMC : ∀ (R : GroupScheme (Spec (CommRingCat.of k))) (pR : R ⟶ S) (lR : M ⟶ R),
      IsParabolicSubgroup pR → IsRationalLeviSubgroup lR → lR ≫ pR = mx ≫ qx →
        SubgroupFunctor.range pR = SubgroupFunctor.range qx ∨
          SubgroupFunctor.range pR = SubgroupFunctor.range qy) :
    haveI := hlx.isConnectedReductive.isAffineHom
    letI : TopologicalSpace (rationalPoints M) := leviPointTopology lx hlx
    haveI : LocallyCompactSpace (rationalPoints M) := leviPoints_locallyCompactSpace px lx hpx hlx
    haveI : NonarchimedeanGroup (rationalPoints M) := leviPoints_nonarchimedeanGroup px lx hpx hlx
    ∀ ρ : SmoothRep.{0, u, v} ℂ (rationalPoints M), ρ.IsIrreducible →
      (∀ (P₁ M₁ U₁ : GroupScheme (Spec (CommRingCat.of k)))
        (p₁ : P₁ ⟶ M) (l₁ : M₁ ⟶ P₁) (r₁ : U₁ ⟶ P₁)
        (hp₁ : IsParabolicSubgroup p₁) (hl₁ : IsRationalLeviSubgroup l₁)
        (hr₁ : LeviSubgroup.IsGeometricUnipotentRadical r₁)
        (hmul₁ : IsIso (subgroupMultiplication l₁ r₁)),
        ¬ IsIso p₁ → Subsingleton ((jacquetFunctor p₁ l₁ r₁ hp₁ hr₁ hl₁ hmul₁).obj ρ)) →
      HaveSameJordanHolderFactors
        (SmoothRep.toRep.obj ((leviInductionFunctor px lx rx hpx hrx hlx hmulx).obj ρ))
        (SmoothRep.toRep.obj ((leviInductionFunctor py ly ry hpy hry hly hmuly).obj ρ)) := by
  intro ρ hρ hρsc
  have hS := hlμ.isConnectedReductive
  have := hS.isAffineHom
  have := leviPoints_locallyCompactSpace pμ lμ hpμ hlμ
  have := leviPoints_nonarchimedeanGroup pμ lμ hpμ hlμ
  have hmax := leviSupercuspidalTwoParabolicFactors_of_inputs hfilt hns hhom k S hS
    Qx M Ux Qy Uy qx mx ux hqx hmx hux hmulqx qy my uy hqy hmy huy hmulqy hmxy hMC ρ hρ hρsc
  obtain ⟨⟨Tx⟩, -⟩ := leviParabolicTransitivity.{u, v} k G hG Px M Nx Pμ S Uμ Qx Ux
    px lx rx hpx hlx hrx hmulx pμ lμ rμ hpμ hlμ hrμ hmulμ qx mx ux hqx hmx hux hmulqx
    hlex hcx hinfx
  obtain ⟨⟨Ty⟩, -⟩ := leviParabolicTransitivity.{u, v} k G hG Py M Ny Pμ S Uμ Qy Uy
    py ly ry hpy hly hry hmuly pμ lμ rμ hpμ hlμ hrμ hmulμ qy my uy hqy hmy huy hmulqy
    hley hcy hinfy
  have hJ : Derivative.Mirabolic.MapsShortExactIntertwiners
      (leviInductionFunctor.{u, max u v} pμ lμ rμ hpμ hrμ hlμ hmulμ) := by
    intro A B C a b ha hb hab
    have hx := (leviParabolicFunctorsExact.{u, max u v}
      k G hG Pμ S Uμ pμ lμ rμ hpμ hlμ hrμ hmulμ).1 a b ⟨ha, hb, hab⟩
    exact ⟨hx.1, hx.2.2, hx.2.1⟩
  obtain ⟨n, hn⟩ := hfl k G hG Px M Nx px lx rx hpx hlx hrx hmulx ρ hρ hρsc
  have hfinx : ((leviInductionFunctor px lx rx hpx hrx hlx hmulx).obj ρ).HasFiniteLength :=
    hasFiniteLength_of_hasCompositionSeriesLength hn
  have htr := haveSameJordanHolderFactors_map_of_mapsShortExactIntertwiners _ hJ hmax
    (fun X hX => hasFiniteLength_of_isSubquotient (hasFiniteLength_of_iso (Tx.app ρ) hfinx)
      (ExactSmoothTransport.map_isSubquotient _ hJ hX))
  exact haveSameJordanHolderFactors_transport htr (SmoothRep.equivOfIso (Tx.app ρ).symm)
    (SmoothRep.equivOfIso (Ty.app ρ).symm)

end Langlands.Aubert.General.RepresentedParabolic
