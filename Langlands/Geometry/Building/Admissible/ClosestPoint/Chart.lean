import Langlands.Geometry.Building.Admissible.ClosestPoint.Normalizer
import Langlands.Geometry.Building.Admissible.ClosestPoint.TranslationDistance
import Langlands.Geometry.Building.Admissible.StabilizerTorusProof
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality

/-! # Adapted lower charts through projected points -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.Geometry.Metric.KP

namespace Langlands.Geometry.Building

namespace IntegerValuationBuildingData

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- A chart torus map through which a split component factors places every point of the
target chart in the enlarged torus locus of the split component. -/
theorem IsChartTorusMap.mem_enlargedTorusLocus {A : CommGroupScheme (Spec (CommRingCat.of k))}
    {aG : A.toGrp ⟶ G} (ha : IsSplitComponent aG) {f : G ⟶ H}
    {B : IntegerValuationBuildingData v G} {B' : IntegerValuationBuildingData v H}
    {g : rationalPoints G} {h : rationalPoints H} {φ : B.S ⟶ B'.S}
    (hc : IsChartTorusMap B B' f g h φ) (y₀ : B'.EnlargedApartment) :
    B'.enlargedTranslatedApartmentMap h y₀ ∈ B'.enlargedTorusLocus (aG ≫ f) := by
  obtain ⟨j, hj⟩ := B.exists_splitComponent_factor ha
  refine ⟨h, j ≫ φ, ?_, y₀, rfl⟩
  rw [show CommGroupScheme.groupHom (j ≫ φ) =
    CommGroupScheme.groupHom j ≫ CommGroupScheme.groupHom φ from rfl]
  have hcomp := congrArg (fun (b : B.S.toGrp ⟶ H) => CommGroupScheme.groupHom j ≫ b) hc
  simpa only [IsChartTorusMap, ← Category.assoc, hj,
    ha.isCentralSplitTorus.2.comp_innerIso_hom g] using hcomp

end IntegerValuationBuildingData

open IntegerValuationBuildingData

variable {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  {vℓ : Valuation ℓ (WithZero (Multiplicative ℤ))}
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {T T' : CommGroupScheme (Spec (CommRingCat.of k))} {t : T.toGrp ⟶ G} {t' : T'.toGrp ⟶ H}

local notation "b" => algebraBaseMap k ℓ
local notation "Gℓ" => baseChanged k ℓ G
local notation "Hℓ" => baseChanged k ℓ H
local notation "Tℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "T'ℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T'
local notation "tℓ" => (CategoryTheory.Functor.map (GroupScheme.baseChange b) t :
  CommGroupScheme.toGrp Tℓ ⟶ Gℓ)
local notation "t'ℓ" => (CategoryTheory.Functor.map (GroupScheme.baseChange b) t' :
  CommGroupScheme.toGrp T'ℓ ⟶ Hℓ)

private instance closestChartAffine {X : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom X.X.hom] : IsAffineHom (baseChanged k ℓ X).X.hom := by
  change IsAffineHom (Limits.pullback.snd X.X.hom b)
  infer_instance

variable [FiniteDimensional k ℓ] [IsGalois k ℓ]

/-- Let `P` be the nearest-point map from the upper target building onto the image of the lower
target building. Translating an upper adapted target chart by the scaled scalar extensions of
lower cocharacter directions and projecting by `P` gives a lower adapted target chart, for a
lower source chart whose reduced coordinate extends to the upper source chart. -/
theorem IsGaloisScalarExtension.exists_adaptedChart_of_projection
    {f : G ⟶ H} {B : IntegerValuationBuildingData v G} {B' : IntegerValuationBuildingData v H}
    {s : B.S ⟶ T} {s' : B'.S ⟶ T'} {e : ℕ}
    [Mono (CategoryTheory.Functor.map (GroupScheme.baseChange b) t).hom.hom.left]
    [Mono (CategoryTheory.Functor.map (GroupScheme.baseChange b) t').hom.hom.left]
    {DG : KPApartmentData (S := Tℓ) (G := Gℓ) tℓ (IntegerValuation.order vℓ)}
    {DH : KPApartmentData (S := T'ℓ) (G := Hℓ) t'ℓ (IntegerValuation.order vℓ)}
    {θG : B.ReducedBuilding → DG.ReducedBuilding} {θH : B'.ReducedBuilding → DH.ReducedBuilding}
    (hθG : IsGaloisScalarExtension ℓ vℓ t B s DG e θG)
    (hθH : IsGaloisScalarExtension ℓ vℓ t' B' s' DH e θH)
    {A : CommGroupScheme (Spec (CommRingCat.of k))} {aG : A.toGrp ⟶ G}
    (ha : IsSplitComponent aG) (hG : IsQuasiSplit G) (ht : IsMaximalTorus t)
    {hT : IsMaximalSplitTorus (T := Tℓ) tℓ} {hT' : IsMaximalSplitTorus (T := T'ℓ) t'ℓ}
    {hGℓ : IsConnectedReductive Gℓ} {hHℓ : IsConnectedReductive Hℓ}
    {CG : CentralizerDatum (S := Tℓ) tℓ} {CH : CentralizerDatum (S := T'ℓ) t'ℓ}
    (hωG : IntegerValuation.IsOmegaCompatible vℓ DG CG)
    (hωH : IntegerValuation.IsOmegaCompatible vℓ DH CH)
    (hp : ∀ a : k, vℓ (algebraMap k ℓ a) = v a ^ e)
    (hi : ∀ (σ : ℓ ≃ₐ[k] ℓ) z, vℓ (σ z) = vℓ z)
    (hchar : characterValuationKernel v G ≤
      (characterValuationKernel vℓ Gℓ).comap (rationalExtend k ℓ G))
    {π : kˣ} (hπ : -IntegerValuation.order v π = 1)
    [MetricSpace DH.ReducedBuilding] [IsIsometricSMul (rationalPoints Hℓ) DH.ReducedBuilding]
    (hnpc : IsNonpositivelyCurved DH.ReducedBuilding) (hm : DH.IsRootDistanceMetric inferInstance)
    (P : DH.ReducedBuilding → B'.ReducedBuilding)
    (hP : ∀ (q : DH.ReducedBuilding) (z : B'.ReducedBuilding), dist (θH (P q)) q ≤ dist (θH z) q)
    (hPuniq : ∀ (q : DH.ReducedBuilding) (z : B'.ReducedBuilding),
      (∀ z' : B'.ReducedBuilding, dist (θH z) q ≤ dist (θH z') q) → z = P q)
    (hcompat : ∀ (x : B.EnlargedBuilding) (y : B'.EnlargedBuilding),
      B.enlargedStabilizer x ≤ (B'.enlargedStabilizer y).comap (rationalPoints.map f) →
      ∀ (g : rationalPoints G) (x₀ : B.EnlargedApartment),
        B.enlargedTranslatedApartmentMap g x₀ = x →
        ∃ (h : rationalPoints H) (φ : B.S ⟶ B'.S) (y₀ : B'.EnlargedApartment),
          IsChartTorusMap B B' f g h φ ∧ B'.enlargedTranslatedApartmentMap h y₀ = y)
    (αG : B.Apartment → DG.Apartment)
    (hαG : ∀ a : B.Apartment, θG (B.apartmentMap a) = DG.apartmentMap (αG a))
    (hαGadd : ∀ (a : B.Apartment) (w : V B.S), αG ((rootAnnihilator B.i).mkQ w +ᵥ a) =
      (rootAnnihilator (S := Tℓ) tℓ).mkQ ((e : ℝ) • scalarExtensionDirection ℓ s w) +ᵥ αG a)
    (αH : B'.Apartment → DH.Apartment)
    (hαH : ∀ a : B'.Apartment, θH (B'.apartmentMap a) = DH.apartmentMap (αH a))
    (hαHadd : ∀ (a : B'.Apartment) (w : V B'.S), αH ((rootAnnihilator B'.i).mkQ w +ᵥ a) =
      (rootAnnihilator (S := T'ℓ) t'ℓ).mkQ ((e : ℝ) • scalarExtensionDirection ℓ s' w) +ᵥ αH a)
    (g : rationalPoints G) (x₀ : B.EnlargedApartment) (d : EnlargedCentral vℓ Gℓ)
    (c' : EnlargedCentral v H) :
    let Bℓ : IntegerValuationBuildingData vℓ Gℓ := ⟨hGℓ, Tℓ, tℓ, hT, DG, CG, hωG⟩
    let B'ℓ : IntegerValuationBuildingData vℓ Hℓ := ⟨hHℓ, T'ℓ, t'ℓ, hT', DH, CH, hωH⟩
    ∀ (hℓ : rationalPoints Hℓ) (φℓ : Bℓ.S ⟶ B'ℓ.S) (y₀ℓ : B'ℓ.EnlargedApartment),
      IsAdaptedChart Bℓ B'ℓ ((GroupScheme.baseChange b).map f) (rationalExtend k ℓ G g)
        (αG x₀.1, d) hℓ φℓ y₀ℓ →
      ∃ (h : rationalPoints H) (φ : B.S ⟶ B'.S) (y₀ : B'.EnlargedApartment),
        B'.enlargedTranslatedApartmentMap h y₀ =
          (P (B'ℓ.enlargedTranslatedApartmentMap hℓ y₀ℓ).1, c') ∧
        IsAdaptedChart B B' f g x₀ h φ y₀ := by
  intro Bℓ B'ℓ hℓ φℓ y₀ℓ hadaptedℓ
  let rootsUp := B'ℓ.rootDistanceFintype
  have hPsmul (p : rationalPoints H) (q : DH.ReducedBuilding) :
      p • P q = P (rationalExtend k ℓ H p • q) :=
    hPuniq _ _ (smul_minimizes_range_distance (rationalExtend k ℓ H) hθH.equivariant p (hP q))
  -- Extend an element of the source stabilizer and project its fixed target point.
  have hstabOf (x₁ : B.EnlargedBuilding) (x₂ : Bℓ.EnlargedBuilding) (y₂ : B'ℓ.EnlargedBuilding)
      (hx : x₂.1 = θG x₁.1)
      (hstab : Bℓ.enlargedStabilizer x₂ ≤
        (B'ℓ.enlargedStabilizer y₂).comap (rationalPoints.map ((GroupScheme.baseChange b).map f)))
      (d' : EnlargedCentral v H) :
      B.enlargedStabilizer x₁ ≤
        (B'.enlargedStabilizer (P y₂.1, d')).comap (rationalPoints.map f) := by
    simp only [enlargedStabilizer_eq_oneStabilizer] at hstab ⊢
    intro p hp
    obtain ⟨hpk, hpx⟩ := B.mem_oneStabilizer.mp hp
    have hpu : rationalExtend k ℓ G p ∈ Bℓ.oneStabilizer x₂.1 := by
      refine Bℓ.mem_oneStabilizer.mpr ⟨hchar hpk, ?_⟩
      rw [hx, ← hθG.equivariant, hpx]
    have hfpu : rationalExtend k ℓ H (rationalPoints.map f p) ∈ B'ℓ.oneStabilizer y₂.1 := by
      rw [rationalExtend_map]
      exact hstab hpu
    change rationalPoints.map f p ∈ B'.oneStabilizer (P y₂.1)
    refine B'.mem_oneStabilizer.mpr ⟨IntegerValuation.map_mem_characterValuationKernel v f hpk, ?_⟩
    rw [hPsmul, (B'ℓ.mem_oneStabilizer.mp hfpu).2]
  let gℓ := rationalExtend k ℓ G g
  let x₀ℓ : Bℓ.EnlargedApartment := (αG x₀.1, d)
  let U : V B.S →ₗ[ℝ] V Bℓ.S := (e : ℝ) • scalarExtensionDirection ℓ s
  let q (w : V B.S) := (B'ℓ.enlargedChartTranslate hℓ φℓ y₀ℓ (U w)).1
  have hq₀ : q 0 = (B'ℓ.enlargedTranslatedApartmentMap hℓ y₀ℓ).1 := by
    dsimp only [q]
    rw [map_zero, enlargedChartTranslate_zero]
  have hsource (w : V B.S) :
      (Bℓ.enlargedTranslatedApartmentMap gℓ (Bℓ.enlargedTranslation (U w) +ᵥ x₀ℓ)).1 =
        θG (B.enlargedTranslatedApartmentMap g (B.enlargedTranslation w +ᵥ x₀)).1 := by
    change gℓ • DG.apartmentMap ((rootAnnihilator Bℓ.i).mkQ (U w) +ᵥ αG x₀.1) =
      θG (g • B.apartmentMap ((rootAnnihilator B.i).mkQ w +ᵥ x₀.1))
    rw [hθG.equivariant, hαG, hαGadd]
    rfl
  have hstab (w : V B.S) (d' : EnlargedCentral v H) :
      B.enlargedStabilizer (B.enlargedTranslatedApartmentMap g (B.enlargedTranslation w +ᵥ x₀)) ≤
        (B'.enlargedStabilizer (P (q w), d')).comap (rationalPoints.map f) :=
    hstabOf _ _ _ (hsource w) (hadaptedℓ.stabilizer_le (U w)) d'
  have hchart (w : V B.S) (d' : EnlargedCentral v H) :
      ∃ (h : rationalPoints H) (φ : B.S ⟶ B'.S) (y₀ : B'.EnlargedApartment),
        IsChartTorusMap B B' f g h φ ∧ B'.enlargedTranslatedApartmentMap h y₀ = (P (q w), d') :=
    hcompat _ _ (hstab w d') g _ rfl
  have hαGadd' (a : B.Apartment) (w : V B.S) : αG ((rootAnnihilator B.i).mkQ w +ᵥ a) =
      (rootAnnihilator (S := Tℓ) tℓ).mkQ (((e : ℝ) • scalarExtensionDirection ℓ s) w) +ᵥ
        αG a := by
    rw [LinearMap.smul_apply]
    exact hαGadd a w
  have hnorm (n : normalizerPoints B.i) (w w' : V B.S)
      (hn : n • (B.enlargedTranslation w +ᵥ x₀) = B.enlargedTranslation w' +ᵥ x₀) :
      rationalExtend k ℓ H (rationalPoints.map f (g * (n : rationalPoints G) * g⁻¹)) • q w =
        q w' := by
    have hu := hθG.normalizer_relation hG ht (hT := hT) (hGℓ := hGℓ)
      hωG hp hi αG hαG hαGadd' n w w' x₀ d hn
    have hrel := congrArg Prod.fst (hadaptedℓ.normalizer_equivariant _ (U w) (U w') hu)
    change rationalPoints.map ((GroupScheme.baseChange b).map f)
        (gℓ * rationalExtend k ℓ G n.val * gℓ⁻¹) • q w = q w' at hrel
    rw [rationalExtend_map]
    simpa only [map_mul, map_inv] using hrel
  have hqline (z : V B.S) (ν : cocharacterLattice B.S) :
      ∃ c ≥ 0, ∀ r r' : ℝ,
        dist (q (z + r ⊗ₜ[ℤ] ν)) (q (z + r' ⊗ₜ[ℤ] ν)) = |r - r'| * c := by
    let L := (rootAnnihilator B'ℓ.i).mkQ.comp ((cocharacterMapReal φℓ).comp U)
    exact @KPApartmentData.chart_line_dist ℓ _ Hℓ _ B'ℓ.S B'ℓ.i _ rootsUp _
      DH _ hm _ _ L hℓ y₀ℓ.1 z ν
  let p (j : rationalPoints H) (ψ : B.S ⟶ B'.S) (a : B'.Apartment) (w : V B.S) :=
    j • B'.apartmentMap ((rootAnnihilator B'.i).mkQ (cocharacterMapReal ψ w) +ᵥ a)
  -- Integral cocharacters give a common period for the distance between the charts.
  have hdist (j : rationalPoints H) (ψ : B.S ⟶ B'.S) (a : B'.Apartment)
      (htorus : IsChartTorusMap B B' f g j ψ) (w : V B.S) :
      dist (θH (p j ψ a w)) (q w) = dist (θH (p j ψ a 0)) (q 0) := by
    refine dist_eq_of_lattice_translation hnpc (fun z => θH (p j ψ a z)) q ?_ hqline ?_ w
    · intro z ν
      let L := (rootAnnihilator B'ℓ.i).mkQ.comp
        (((e : ℝ) • scalarExtensionDirection ℓ s').comp (cocharacterMapReal ψ))
      have hformula (z : V B.S) :
          θH (p j ψ a z) = rationalExtend k ℓ H j • DH.apartmentMap (L z +ᵥ αH a) := by
        dsimp only [p]
        rw [hθH.equivariant, hαH, hαHadd]
        rfl
      simp only [hformula]
      exact @KPApartmentData.chart_line_dist ℓ _ Hℓ _ B'ℓ.S B'ℓ.i _ rootsUp _
        DH _ hm _ _ L (rationalExtend k ℓ H j) (αH a) z ν
    · intro z ν
      have hstep := htorus.smul_reduced_chart_step ν π hπ z a
      change _ • p j ψ a z = p j ψ a (z + 1 ⊗ₜ[ℤ] ν) at hstep
      rw [← hstep, hθH.equivariant, ← hnorm _ _ _
        (B.cocharacterNormalizer_smul_translate ν π hπ z x₀), dist_smul]
  obtain ⟨h, φ, a, htorus, hbase⟩ := hchart 0 c'
  have hbase' : p h φ a.1 0 = P (q 0) := by
    have h0 : h • B'.apartmentMap a.1 = P (q 0) := congrArg Prod.fst hbase
    dsimp only [p]
    rw [map_zero, map_zero, zero_vadd]
    exact h0
  -- Translate a chart through the closest point at `w` back to the parameter zero.
  have hproj (w : V B.S) : p h φ a.1 w = P (q w) := by
    apply hPuniq
    intro z
    obtain ⟨j, ψ, b₁, hj, hb⟩ := hchart w 0
    let b₀ := (rootAnnihilator B'.i).mkQ (cocharacterMapReal ψ (-w)) +ᵥ b₁.1
    have hb₀ : p j ψ b₀ w = P (q w) := by
      have h0 : j • B'.apartmentMap b₁.1 = P (q w) := congrArg Prod.fst hb
      dsimp only [p, b₀]
      rw [← add_vadd, ← map_add, ← map_add, add_neg_cancel, map_zero, map_zero, zero_vadd]
      exact h0
    calc
      dist (θH (p h φ a.1 w)) (q w) = dist (θH (p h φ a.1 0)) (q 0) := hdist h φ _ htorus w
      _ ≤ dist (θH (p j ψ b₀ 0)) (q 0) := by rw [hbase']; exact hP _ _
      _ = dist (θH (P (q w))) (q w) := by rw [← hdist j ψ b₀ hj w, hb₀]
      _ ≤ dist (θH z) (q w) := hP _ _
  have hequiv (n : normalizerPoints B.i) (w w' : V B.S)
      (hn : n • (B.enlargedTranslation w +ᵥ x₀) = B.enlargedTranslation w' +ᵥ x₀) :
      rationalPoints.map f (g * (n : rationalPoints G) * g⁻¹) •
          B'.enlargedChartTranslate h φ a w = B'.enlargedChartTranslate h φ a w' := by
    apply htorus.smul_chart_eq_of_fst n w w' x₀ a hn
    change rationalPoints.map f (g * (n : rationalPoints G) * g⁻¹) • p h φ a.1 w = p h φ a.1 w'
    rw [hproj, hproj, hPsmul, hnorm n w w' hn]
  refine ⟨h, φ, a, by rw [hbase, hq₀], ⟨htorus, ?_, hequiv, ?_⟩⟩
  · intro n
    obtain ⟨w, hw⟩ := B.enlargedTranslation_surjective ha (n • x₀ -ᵥ x₀)
    refine ⟨w, ?_⟩
    simpa only [enlargedChartTranslate_zero] using hequiv n 0 w (by
      rw [map_zero, zero_vadd, hw, vsub_vadd])
  · intro w
    rw [B'.enlargedStabilizer_eq_oneStabilizer]
    change _ ≤ (B'.oneStabilizer (p h φ a.1 w)).comap (rationalPoints.map f)
    rw [hproj, ← B'.enlargedStabilizer_eq_oneStabilizer (P (q w), c')]
    exact hstab w c'

end Langlands.Geometry.Building
