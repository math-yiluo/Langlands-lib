import Langlands.Representation.Exponents.RepresentedParabolicFacetGeometry
import Langlands.Representation.Exponents.LeviSupercuspidalFacetFactors
import Langlands.Representation.Exponents.LeviSupercuspidalAssociationFactorsReduction
import Langlands.Representation.Filtration.JordanHolderComparisonProof
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.ParabolicRootPresentationProof

/-! # Same-Levi Jordan–Hölder factors of supercuspidal inductions

Renard VI.5.4, (i) ⇒ (iii), for two parabolics with the same Levi: the inductions of an
irreducible supercuspidal representation from two actual parabolics with the same Levi
embedding have the same Jordan–Hölder factors. The parabolics with Levi `M` are joined by a
gallery of dynamic parabolics of cocharacters of the split component of `M`; across each wall
the maximal-Levi case in the Levi of the wall applies.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme ParabolicGallery

section WallCrossing

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance wallCrossingPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]

/-- **Crossing a wall.** Two actual parabolics with Levi embedding `e`, presented by regular
cocharacters `x` and `y` of the split component separated by the wall of `mu`, give inductions
with the same Jordan–Hölder factors. -/
theorem haveSameJordanHolderFactors_of_isFacetStep
    (hfilt : LeviJacquetInductionSupercuspidalFiltrationStatement.{u, v})
    (hns : LeviJacquetInductionNoSupercuspidalStatement.{u, v})
    (hhom : LeviSupercuspidalAssociationHomStatement.{u, v})
    (hfl : LeviSupercuspidalInductionFiniteLengthStatement.{u, v})
    (hG : IsConnectedReductive G)
    {T A : CommGroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G} {f : A ⟶ T}
    {M : GroupScheme (Spec (CommRingCat.of k))} {a : A.toGrp ⟶ M} {e : M ⟶ G}
    (hi : IsMaximalSplitTorus i) (hfin : (relativeRoots i).Finite)
    (hf : CommGroupScheme.groupHom f ≫ i = a ≫ e) (ha : IsSplitComponent a)
    (he : IsClosedSubgroup e) (hcent : torusCentralizer (a ≫ e) = SubgroupFunctor.range e)
    {x y mu : cocharacterLattice A}
    (hx : IsRegular (rootFunctionals f i hfin) x) (hy : IsRegular (rootFunctionals f i hfin) y)
    (hstep : IsFacetStep (rootFunctionals f i hfin) x y mu)
    {Px Nx Py Ny : GroupScheme (Spec (CommRingCat.of k))}
    (px : Px ⟶ G) (lx : M ⟶ Px) (rx : Nx ⟶ Px)
    (hpx : IsParabolicSubgroup px) (hlx : IsRationalLeviSubgroup lx)
    (hrx : LeviSubgroup.IsGeometricUnipotentRadical rx)
    (hmulx : IsIso (subgroupMultiplication lx rx))
    (py : Py ⟶ G) (ly : M ⟶ Py) (ry : Ny ⟶ Py)
    (hpy : IsParabolicSubgroup py) (hly : IsRationalLeviSubgroup ly)
    (hry : LeviSubgroup.IsGeometricUnipotentRadical ry)
    (hmuly : IsIso (subgroupMultiplication ly ry))
    (hlxe : lx ≫ px = e) (hlye : ly ≫ py = e)
    (hPx : SubgroupFunctor.range px = Dynamic.parabolic (rootCocharacter i f x))
    (hPy : SubgroupFunctor.range py = Dynamic.parabolic (rootCocharacter i f y)) :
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
  obtain ⟨Pmu, S, Umu, pmu, lmu, rmu, mS, hpmu, hlmu, hrmu, hmulmu, hPmu, -, hmS, hmSc⟩ :=
    exists_wallDatum hG hf he hcent mu
  have hsc : IsClosedSubgroup (lmu ≫ pmu) := hlmu.isClosedSubgroup.comp hpmu.isClosedSubgroup
  have hSred := hlmu.isConnectedReductive
  have hZx := centralizer_rootCocharacter_eq hG hf hpx hlx hlxe hPx
  have hZy := centralizer_rootCocharacter_eq hG hf hpy hly hlye hPy
  obtain ⟨Qx, Ux, qx, mx, ux, hqx, hmx, hux, hmulqx, hmxq, hQx⟩ :=
    exists_wallParabolic hf (lmu ≫ pmu) hsc hSred mS hmS hmSc x hZx
  obtain ⟨Qy, Uy, qy, my, uy, hqy, hmy, huy, hmulqy, hmyq, hQy⟩ :=
    exists_wallParabolic hf (lmu ≫ pmu) hsc hSred mS hmS hmSc y hZy
  have hMC := range_eq_or_range_eq_of_wall hG hi hfin hf ha hcent hx hy hstep pmu lmu rmu
    hpmu hlmu hrmu hmulmu hPmu mS hmS qx qy hQx hQy
  -- The two parabolics lie in the parabolic of the wall.
  have hstar : ∀ w : cocharacterLattice A, IsRegular (rootFunctionals f i hfin) w →
      (∀ g ∈ rootFunctionals f i hfin, 0 < g w → 0 ≤ g mu) →
      Dynamic.parabolic (rootCocharacter i f w) ≤ Dynamic.parabolic (rootCocharacter i f mu) :=
    fun w hw hwmu => parabolic_le_of_signs hG hi hfin w mu fun g hg h0 =>
      hwmu g hg (lt_of_le_of_ne h0 (Ne.symm (hw g hg)))
  have hlex : pointImage px ≤ pointImage pmu := by
    rw [pointImage_eq_range_carrier, pointImage_eq_range_carrier, hPx, hPmu]
    exact hstar x hx hstep.nonneg_of_pos_left _
  have hley : pointImage py ≤ pointImage pmu := by
    rw [pointImage_eq_range_carrier, pointImage_eq_range_carrier, hPy, hPmu]
    exact hstar y hy hstep.nonneg_of_pos_right _
  have hinfx : pointImage (qx ≫ lmu ≫ pmu) = pointImage (lmu ≫ pmu) ⊓ pointImage px := by
    rw [pointImage_eq_range_carrier, pointImage_eq_range_carrier, pointImage_eq_range_carrier,
      hQx, hPx]
    rfl
  have hinfy : pointImage (qy ≫ lmu ≫ pmu) = pointImage (lmu ≫ pmu) ⊓ pointImage py := by
    rw [pointImage_eq_range_carrier, pointImage_eq_range_carrier, pointImage_eq_range_carrier,
      hQy, hPy]
    rfl
  exact haveSameJordanHolderFactors_of_facet hfilt hns hhom hfl hG px lx rx hpx hlx hrx hmulx
    py ly ry hpy hly hry hmuly pmu lmu rmu hpmu hlmu hrmu hmulmu qx mx ux hqx hmx hux hmulqx
    qy my uy hqy hmy huy hmulqy (hmyq.trans hmxq.symm)
    (by rw [reassoc_of% hmxq, hmS, hlxe]) (by rw [reassoc_of% hmyq, hmS, hlye])
    hlex hley hinfx hinfy (fun R pR lR hpR hlR hRl => hMC R pR lR hpR hlR (hRl.trans hmxq))
    ρ hρ hρsc

end WallCrossing

section Assembly

/-- **Renard VI.5.4, (i) ⇒ (iii), same Levi.** From VI.5.3 (iii), VI.5.3 (ii), the implication
(i) ⇒ (ii) and the finite-length assertion. -/
theorem leviSupercuspidalSameLeviFactors_of_inputs
    (hfilt : LeviJacquetInductionSupercuspidalFiltrationStatement.{u, v})
    (hns : LeviJacquetInductionNoSupercuspidalStatement.{u, v})
    (hhom : LeviSupercuspidalAssociationHomStatement.{u, v})
    (hfl : LeviSupercuspidalInductionFiniteLengthStatement.{u, v}) :
    LeviSupercuspidalSameLeviFactorsStatement.{u, v} := by
  intro k _ _ _ _ _ G hG
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P M N P' N' p l r hp hl hr hmul p' l' r' hp' hl' hr' hmul' hll ρ hρ hρsc
  -- The split component of `M` inside a maximal split torus.
  obtain ⟨A, a, ha⟩ := (splitComponentStatement k M hl.isConnectedReductive).1
  obtain ⟨R⟩ := parabolicRootPresentationExistence k G hG P M A p l a hp hl ha
  have hi := R.isCompatible.maximalSplit
  have hf : CommGroupScheme.groupHom R.data.f ≫ R.data.i = a ≫ l ≫ p :=
    R.isCompatible.factor_comp
  have := hG.smooth
  have hfin : (relativeRoots R.data.i).Finite :=
    IsSplitTorus.finite_relativeRoots R.data.i hi.isSplitSubtorus.1
  have he : IsClosedSubgroup (l ≫ p) := hl.isClosedSubgroup.comp hp.isClosedSubgroup
  have hcent : torusCentralizer (a ≫ l ≫ p) = SubgroupFunctor.range (l ≫ p) := by
    obtain ⟨χ, hχ⟩ := (parabolicDynamic k G hG P p hp.isClosedSubgroup).mp hp
    have : IsClosedImmersion p.hom.hom.left := hp.isClosedSubgroup
    exact (hl.exists_splitComponentCocharacter_of_dynamicParabolic hG χ
      ⟨Over.mono_of_mono_left _, hχ⟩ ha).choose_spec.2.2
  -- Presenting cocharacters of `P` and `P'`.
  obtain ⟨ν, hνP, hνZ⟩ := exists_rootCocharacter_of_parabolic hG hf ha hp hl rfl
  obtain ⟨ν', hν'P, -⟩ := exists_rootCocharacter_of_parabolic hG hf ha hp' hl' hll
  have hreg : ∀ z : cocharacterLattice A,
      Dynamic.centralizer (rootCocharacter R.data.i R.data.f z) = SubgroupFunctor.range (l ≫ p) →
      IsRegular (rootFunctionals R.data.f R.data.i hfin) z := fun z hz =>
    isRegular_of_centralizer_le hG hi hfin z fun mu => by
      rw [hz]
      exact range_le_centralizer_rootCocharacter hf hcent mu
  have hν := hreg ν hνZ
  have hν' : IsRegular (rootFunctionals R.data.f R.data.i hfin) ν' :=
    hreg ν' (centralizer_rootCocharacter_eq hG hf hp' hl' hll hν'P)
  -- Composition series of inductions.
  have hseries : ∀ {Q U : GroupScheme (Spec (CommRingCat.of k))} (q : Q ⟶ G) (lQ : M ⟶ Q)
      (rQ : U ⟶ Q) (hq : IsParabolicSubgroup q) (hlQ : IsRationalLeviSubgroup lQ)
      (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
      (hmulQ : IsIso (subgroupMultiplication lQ rQ)),
      ∃ n, HasCompositionSeriesLength
        (SmoothRep.toRep.obj ((leviInductionFunctor q lQ rQ hq hrQ hlQ hmulQ).obj ρ)) n :=
    fun q lQ rQ hq hlQ hrQ hmulQ => hfl k G hG _ M _ q lQ rQ hq hlQ hrQ hmulQ ρ hρ hρsc
  -- Equal ranges give isomorphic inductions.
  have hrangeJH : ∀ {Q U Q' U' : GroupScheme (Spec (CommRingCat.of k))}
      (q : Q ⟶ G) (lQ : M ⟶ Q) (rQ : U ⟶ Q) (hq : IsParabolicSubgroup q)
      (hlQ : IsRationalLeviSubgroup lQ) (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
      (hmulQ : IsIso (subgroupMultiplication lQ rQ))
      (q' : Q' ⟶ G) (lQ' : M ⟶ Q') (rQ' : U' ⟶ Q') (hq' : IsParabolicSubgroup q')
      (hlQ' : IsRationalLeviSubgroup lQ') (hrQ' : LeviSubgroup.IsGeometricUnipotentRadical rQ')
      (hmulQ' : IsIso (subgroupMultiplication lQ' rQ')),
      SubgroupFunctor.range q' = SubgroupFunctor.range q → lQ' ≫ q' = lQ ≫ q →
      HaveSameJordanHolderFactors
        (SmoothRep.toRep.obj ((leviInductionFunctor q lQ rQ hq hrQ hlQ hmulQ).obj ρ))
        (SmoothRep.toRep.obj ((leviInductionFunctor q' lQ' rQ' hq' hrQ' hlQ' hmulQ').obj ρ)) := by
    intro Q U Q' U' q lQ rQ hq hlQ hrQ hmulQ q' lQ' rQ' hq' hlQ' hrQ' hmulQ' hrange hlevi
    exact FactorMatchingProof.haveSameJordanHolderFactors_of_equiv
      (SmoothRep.equivOfIso (leviInductionIsoOfRangeEq q lQ rQ hq hlQ hrQ hmulQ
        q' lQ' rQ' hq' hlQ' hrQ' hmulQ' hrange hlevi ρ)) (hseries q lQ rQ hq hlQ hrQ hmulQ)
  -- Induction along the gallery from `ν`.
  have key : ∀ y : cocharacterLattice A,
      Relation.ReflTransGen (GalleryStep (rootFunctionals R.data.f R.data.i hfin)) ν y →
      ∀ {Q U : GroupScheme (Spec (CommRingCat.of k))} (q : Q ⟶ G) (lQ : M ⟶ Q)
        (rQ : U ⟶ Q) (hq : IsParabolicSubgroup q) (hlQ : IsRationalLeviSubgroup lQ)
        (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
        (hmulQ : IsIso (subgroupMultiplication lQ rQ)),
        lQ ≫ q = l ≫ p →
        SubgroupFunctor.range q = Dynamic.parabolic (rootCocharacter R.data.i R.data.f y) →
        HaveSameJordanHolderFactors
          (SmoothRep.toRep.obj ((leviInductionFunctor p l r hp hr hl hmul).obj ρ))
          (SmoothRep.toRep.obj ((leviInductionFunctor q lQ rQ hq hrQ hlQ hmulQ).obj ρ)) := by
    intro y hchain
    induction hchain with
    | refl =>
      intro Q U q lQ rQ hq hlQ hrQ hmulQ hQ hQr
      exact hrangeJH p l r hp hl hr hmul q lQ rQ hq hlQ hrQ hmulQ (hQr.trans hνP.symm) hQ
    | @tail x y _ hstep ih =>
      intro Q U q lQ rQ hq hlQ hrQ hmulQ hQ hQr
      obtain ⟨hx, hy, hpat⟩ := hstep
      have hZx : Dynamic.centralizer (rootCocharacter R.data.i R.data.f x) =
          SubgroupFunctor.range (l ≫ p) :=
        (centralizer_eq_of_isRegular hG hi hfin hx hν).trans hνZ
      obtain ⟨Px, Nx, px, lx, rx, hpx, hlx, hrx, hmulx, hlxe, hPx, -⟩ :=
        exists_parabolicDatum_of_centralizer_eq hG (rootCocharacter R.data.i R.data.f x)
          (l ≫ p) he hZx.symm
      have h1 := ih px lx rx hpx hlx hrx hmulx hlxe hPx
      have h2 : HaveSameJordanHolderFactors
          (SmoothRep.toRep.obj ((leviInductionFunctor px lx rx hpx hrx hlx hmulx).obj ρ))
          (SmoothRep.toRep.obj ((leviInductionFunctor q lQ rQ hq hrQ hlQ hmulQ).obj ρ)) := by
        rcases hpat with hsame | ⟨mu, hfacet⟩
        · exact hrangeJH px lx rx hpx hlx hrx hmulx q lQ rQ hq hlQ hrQ hmulQ
            (by rw [hQr, hPx, parabolic_eq_of_samePattern hG hi hfin hx hy hsame])
            (hQ.trans hlxe.symm)
        · exact haveSameJordanHolderFactors_of_isFacetStep hfilt hns hhom hfl hG hi hfin hf ha he
            hcent hx hy hfacet px lx rx hpx hlx hrx hmulx q lQ rQ hq hlQ hrQ hmulQ hlxe hQ hPx hQr
            ρ hρ hρsc
      exact haveSameJordanHolderFactors_trans ℂ _ _ _ _ h1 h2
  exact key ν' (reflTransGen_galleryStep _ ν ν' hν hν') p' l' r' hp' hl' hr' hmul' hll hν'P

end Assembly

end Langlands.Aubert.General.RepresentedParabolic
