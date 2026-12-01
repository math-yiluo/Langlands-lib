import Langlands.Representation.Exponents.GeometricLemmaNonconjugateExponentBound
import Langlands.Representation.Exponents.CasselmanCentralDirections

/-! # Non-strict exponent bounds for induced square-integrable representations

For a representation `σ` of `M(k)` square integrable modulo the centre, every exponent of a
split component `A` of `L` on `r_Q i_P σ` has modulus at most one at `mu(t)`, where
`Q = LU` is the dynamic parabolic of a cocharacter `λ = mu` and `t^n → 0`. No hypothesis on
the relative ranks of `M` and `L` or on the conjugacy of `M` and `L` is made. Along each
piece of the geometric lemma, either the transported cocharacter `ξ` of `M` is central, and
the exponent is the unitary central character of `σ` at `ξ(t)`, or a relative root of `M`
pairs positively with `ξ`, and the strict Casselman bound applies.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

namespace GeometricLemmaIntersectionDatum

section Piece

open Langlands.BruhatTits.DynamicUnipotentContainment

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance temperedExponentBoundPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  {P M N Q L U : GroupScheme (Spec (CommRingCat.of k))}
  {p : P ⟶ G} {l : M ⟶ P} {r : N ⟶ P} {hp : IsParabolicSubgroup p}
  {hr : LeviSubgroup.IsGeometricUnipotentRadical r} {hl : IsRationalLeviSubgroup l}
  {hmul : IsIso (subgroupMultiplication l r)}
  {q : Q ⟶ G} {lQ : L ⟶ Q} {rQ : U ⟶ Q} {hq : IsParabolicSubgroup q}
  {hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ} {hlQ : IsRationalLeviSubgroup lQ}
  {hmulQ : IsIso (subgroupMultiplication lQ rQ)} {z : rationalPoints G}
  (D : GeometricLemmaIntersectionDatum p l r hp hr hl hmul q lQ rQ hq hrQ hlQ hmulQ z)

/-- **Non-strict bound on one piece of the geometric lemma.** Let `Q = LU` be the parabolic
of a cocharacter `λ` of `G` (so `L = Z_G(λ)` and `U = U_G(λ)`), and let `λ` factor through a
cocharacter `mu` of a split component `A` of `L`. Then for every representation `σ` of `M(k)`
square integrable modulo the center, every exponent `χ` of `A(k)` on the piece
`i^L_{Q'} ∘ ι ∘ r^M_{P'}` of `σ` satisfies `|χ(mu(t))| ≤ 1` for every unit `t` with
`t^n → 0`. -/
theorem norm_cocharacterPoints_le_one_of_piece
    {lam : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
    (hlamL : SubgroupFunctor.range (lQ ≫ q) = Dynamic.centralizer lam)
    (hlamU : SubgroupFunctor.range (rQ ≫ q) = Dynamic.unipotent lam)
    {A : CommGroupScheme (Spec (CommRingCat.of k))} {a : A.toGrp ⟶ L} (ha : IsSplitComponent a)
    (mu : cocharacterLattice A) (hmu : CommGroupScheme.groupHom mu ≫ a ≫ lQ ≫ q = lam) :
    haveI := hl.isConnectedReductive.isAffineHom
    letI := leviPointTopology l hl
    haveI := leviPoints_locallyCompactSpace p l hp hl
    haveI := leviPoints_nonarchimedeanGroup p l hp hl
    ∀ [MeasurableSpace (rationalPoints M ⧸ Subgroup.center (rationalPoints M))]
      [BorelSpace (rationalPoints M ⧸ Subgroup.center (rationalPoints M))]
      (haar : MeasureTheory.Measure (rationalPoints M ⧸ Subgroup.center (rationalPoints M)))
      [haar.IsHaarMeasure] (σ : SmoothRep.{0, u, v} ℂ (rationalPoints M)),
      IsSquareIntegrableModCenter σ.representation haar →
      ∀ χ : rationalPoints A.toGrp →* ℂˣ,
        IsGeneralizedEigencharacter ((D.pieceFunctor.obj σ).ρ.comp (rationalPoints.map a)) χ →
        ∀ t : kˣ, Tendsto (fun n : ℕ => (t : k) ^ n) atTop (𝓝 0) →
          ‖(χ (CocharacterUniformizer.cocharacterPoints k A mu t) : ℂ)‖ ≤ 1 := by
  have hM := hl.isConnectedReductive
  have := hM.isAffineHom
  have := hM.smooth
  have := hM.connectedSpace
  have := hlQ.isConnectedReductive.isAffineHom
  let := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  intro _ _ haar _ σ hσ χ hχ t ht
  obtain ⟨A', a', f, ha', hf⟩ := D.exists_isSplitComponent_factor ha
  have hJ : letI := leviPointTopology D.l' D.hl'
      ((leviJacquetFunctor D.p' D.l' D.r' D.hp' D.hr' D.hl' D.hmul').obj σ).IsAdmissible := by
    let := leviPointTopology D.l' D.hl'
    exact isAdmissible_comp_continuousMulEquiv _ (leviPointsEquiv D.p' D.l' D.hp' D.hl')
      (arbitraryParabolicJacquetAdmissibility k M hM D.P' D.M' D.N' D.p' D.l' D.r' D.hp' D.hl'
        D.hr' D.hmul' σ hσ.1)
  obtain ⟨ψ, hψ, hψχ⟩ := D.exists_isNormalizedJacquetExponent_of_piece ha ha'
    (Additive.ofMul f) hf σ hJ χ hχ
  -- the cocharacter `ξ` of `M` lying over `zλz⁻¹`, through the torus of `D`
  obtain ⟨g, hg⟩ := D.exists_factor_leviTorus ha'.1
  have hgt : a' ≫ D.φ.hom = g ≫ D.t := by
    rw [← hg, leviTorus, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let tM' : D.torus.toGrp ⟶ M := D.t ≫ D.l' ≫ D.p'
  let ζ : cocharacterLattice D.torus := Additive.ofMul (CommGroupScheme.groupHom mu ≫ f ≫ g)
  let ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ M := CommGroupScheme.groupHom ζ ≫ tM'
  have hξa : ξ = CommGroupScheme.groupHom mu ≫ f ≫ a' ≫ D.φ.hom ≫ D.l' ≫ D.p' := by
    rw [← Category.assoc a', hgt]
    show (CommGroupScheme.groupHom mu ≫ f ≫ g) ≫ D.t ≫ D.l' ≫ D.p' = _
    simp only [Category.assoc]
  have hφ : D.φ.hom ≫ D.l' ≫ D.p' ≫ l ≫ p =
      D.lQ' ≫ D.q' ≫ lQ ≫ q ≫ (G.innerIso z).hom := by
    simpa only [Category.assoc] using D.φ_comp
  have hξ : ξ ≫ l ≫ p = lam ≫ (G.innerIso z).hom := by
    rw [hξa, ← hmu, ← hf]
    simp only [Category.assoc, hφ]
  have hj : IsClosedSubgroup (l ≫ p) := hl.isClosedSubgroup.comp hp.isClosedSubgroup
  have htM' : IsMaximalSplitTorus tM' :=
    IsMaximalSplitTorus.of_comp hj
      (by simpa only [tM', Category.assoc] using D.isMaximalSplitTorus)
  have eN : pointImage (D.r' ≫ D.p') = (Dynamic.unipotent ξ).carrier (Over.mk (𝟙 _)) := by
    rw [pointImage_eq_range_carrier, D.range_radical_eq_unipotent hlamU hξ]
  have eL : pointImage (D.l' ≫ D.p') = (Dynamic.centralizer ξ).carrier (Over.mk (𝟙 _)) := by
    rw [pointImage_eq_range_carrier, D.range_levi_eq_centralizer hlamL hξ]
  have hχB := (isNormalizedJacquetExponent_iff D.p' D.l' D.r' D.hp' D.hl' D.hr' D.hmul'
    (ha'.comp_iso D.φ) σ ψ).mp hψ
  let mu' : cocharacterLattice A' := Additive.ofMul (CommGroupScheme.groupHom mu ≫ f)
  let a0 := CocharacterUniformizer.cocharacterPoints k A' mu' t
  have ha0 : ((splitComponentPointsMap (D.l' ≫ D.p') (a' ≫ D.φ.hom) a0 :
      pointImage (D.l' ≫ D.p')) : rationalPoints M) = cocharPoint ξ t := by
    rw [splitComponentPointsMap_cocharacterPoints, hξa]
    show cocharPoint ((CommGroupScheme.groupHom mu ≫ f) ≫ (a' ≫ D.φ.hom) ≫ D.l' ≫ D.p') t = _
    simp only [Category.assoc]
  have hval : χ (CocharacterUniformizer.cocharacterPoints k A mu t) = ψ a0 := by
    rw [← hψχ, MonoidHom.comp_apply]
    congr 1
  rw [hval]
  by_cases hzero : ∀ α ∈ relativeRoots tM', latticePairing D.torus α ζ = 0
  · -- `ξ` is central: the exponent at `ξ(t)` is the unitary central character of `σ`
    have hcen : IsCentral ξ :=
      rootAnnihilatorCentrality k M D.torus htM'.isSplitSubtorus.1 tM' ζ hzero
    obtain ⟨c, -⟩ := hσ.2
    have hctr : ((splitComponentPointsMap (D.l' ≫ D.p') (a' ≫ D.φ.hom) a0 :
        pointImage (D.l' ≫ D.p')) : rationalPoints M) ∈ Subgroup.center (rationalPoints M) := by
      rw [ha0, cocharPoint_eq]
      exact hcen.map_mem_center _
    rw [normalizedJacquet_generalizedEigencharacter_apply_eq_centralCharacter _ _ _ _ σ c _ ψ
      hχB a0 hctr]
    exact (c.norm_eq_one _).le
  · -- a relative root of `M` pairing positively with `ξ`: the strict Casselman bound
    push Not at hzero
    obtain ⟨α₀, hα₀, hne⟩ := hzero
    obtain ⟨α, hα, hpos⟩ : ∃ α ∈ relativeRoots tM', 0 < latticePairing D.torus α ζ := by
      rcases lt_or_gt_of_ne hne with hn | hp'
      · refine ⟨-α₀, relativeRootNegation k M hM D.torus tM' htM' α₀ hα₀, ?_⟩
        rw [map_neg, LinearMap.neg_apply]
        omega
      · exact ⟨α₀, hα₀, hp'⟩
    obtain ⟨x, hx, hx1⟩ := RelativeRoot.exists_rootPoint_actual htM'.isSplitSubtorus.1 tM' hα
    have hxU : x ∈ (Dynamic.unipotent ξ).carrier (Over.mk (𝟙 _)) :=
      RelativeRoot.subgroup_le_dynamicUnipotent tM' ζ hpos _ hx
    exact (norm_lt_one_of_squareIntegrable_dynamic_of_eq haar hM ξ ξ
      (fun y hy => Dynamic.unipotent_le_parabolic _ _ hy)
      (fun y hy => Dynamic.unipotent_le_parabolic _ _ hy) x hx1 hxU hxU σ hσ
      (pointImage (D.r' ≫ D.p')) (pointImage (D.l' ≫ D.p')) _ _ eN eL
      (splitComponentPointsMap (D.l' ≫ D.p') (a' ≫ D.φ.hom))
      (splitComponentPointsMap_mem_center (D.l' ≫ D.p') (ha'.comp_iso D.φ)) ψ hχB a0 a0 t ht
      ha0 ha0).le

end Piece

end GeometricLemmaIntersectionDatum

section Glued

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance temperedGluedAmbientPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  {P M N Q L U : GroupScheme (Spec (CommRingCat.of k))}
  {p : P ⟶ G} {l : M ⟶ P} {r : N ⟶ P} {hp : IsParabolicSubgroup p}
  {hr : LeviSubgroup.IsGeometricUnipotentRadical r} {hl : IsRationalLeviSubgroup l}
  {hmul : IsIso (subgroupMultiplication l r)}
  {q : Q ⟶ G} {lQ : L ⟶ Q} {rQ : U ⟶ Q} {hq : IsParabolicSubgroup q}
  {hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ} {hlQ : IsRationalLeviSubgroup lQ}
  {hmulQ : IsIso (subgroupMultiplication lQ rQ)}

/-- **Non-strict bound for `r_Q ∘ i_P`.** Let `Q = LU` be the parabolic of a cocharacter `λ`
of `G`, with `λ` factoring through a cocharacter `mu` of a split component `A` of `L`. If
`r_Q ∘ i_P` is glued from the pieces of intersection data `D i`, then for every
representation `σ` of `M(k)` square integrable modulo the center, every exponent `χ` of
`A(k)` on `r_Q i_P σ` satisfies `|χ(mu(t))| ≤ 1` for every unit `t` with `t^n → 0`. -/
theorem norm_cocharacterPoints_le_one_of_isGluedFrom {m : ℕ} {z : Fin m → rationalPoints G}
    (D : ∀ i, GeometricLemmaIntersectionDatum p l r hp hr hl hmul
      q lQ rQ hq hrQ hlQ hmulQ (z i))
    (hD : IsGluedFrom
      (leviJacquetInductionFunctor.{u, v} p l r hp hr hl hmul q lQ rQ hq hrQ hlQ hmulQ)
      (fun i => (D i).pieceFunctor))
    {lam : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
    (hlamL : SubgroupFunctor.range (lQ ≫ q) = Dynamic.centralizer lam)
    (hlamU : SubgroupFunctor.range (rQ ≫ q) = Dynamic.unipotent lam)
    {A : CommGroupScheme (Spec (CommRingCat.of k))} {a : A.toGrp ⟶ L} (ha : IsSplitComponent a)
    (mu : cocharacterLattice A) (hmu : CommGroupScheme.groupHom mu ≫ a ≫ lQ ≫ q = lam) :
    haveI := hl.isConnectedReductive.isAffineHom
    letI := leviPointTopology l hl
    haveI := leviPoints_locallyCompactSpace p l hp hl
    haveI := leviPoints_nonarchimedeanGroup p l hp hl
    ∀ [MeasurableSpace (rationalPoints M ⧸ Subgroup.center (rationalPoints M))]
      [BorelSpace (rationalPoints M ⧸ Subgroup.center (rationalPoints M))]
      (haar : MeasureTheory.Measure (rationalPoints M ⧸ Subgroup.center (rationalPoints M)))
      [haar.IsHaarMeasure] (σ : SmoothRep.{0, u, v} ℂ (rationalPoints M)),
      IsSquareIntegrableModCenter σ.representation haar →
      ∀ χ : rationalPoints A.toGrp →* ℂˣ,
        IsGeneralizedEigencharacter
          (((leviJacquetInductionFunctor.{u, v} p l r hp hr hl hmul q lQ rQ hq hrQ hlQ
            hmulQ).obj σ).ρ.comp (rationalPoints.map a)) χ →
        ∀ t : kˣ, Tendsto (fun n : ℕ => (t : k) ^ n) atTop (𝓝 0) →
          ‖(χ (CocharacterUniformizer.cocharacterPoints k A mu t) : ℂ)‖ ≤ 1 := by
  have := hl.isConnectedReductive.isAffineHom
  let := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  intro _ _ haar _ σ hσ χ hχ t ht
  obtain ⟨i, hi⟩ := hD.exists_isGeneralizedEigencharacter σ (rationalPoints.map a) χ hχ
  exact (D i).norm_cocharacterPoints_le_one_of_piece hlamL hlamU ha mu hmu haar σ hσ χ hi t ht

end Glued

end Langlands.Aubert.General.RepresentedParabolic
