import Langlands.Endoscopy.Weighted.RegularLieTower
import Langlands.Endoscopy.Weighted.PairedStableNormalizationProof
import Langlands.Endoscopy.Weighted.TameCentralizersProof
import Langlands.Endoscopy.Weighted.ToralAlgorithm

/-! # Normalizing the two stable recursions at regular parameters -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

universe u g

namespace RegularLieTower

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type g} [Group Γ] [Finite Γ]
  {π : UnramifiedQuotient F Γ}

section

variable {A : BasedDatum} {r : Γ →* A.datum.Aut} {S : Set A.I}
  {b : RegularParameter π r S} (D : RegularLieTower b)

/-- The representative of the chart is regular since Levi Weyl elements
permute the full ambient root set. -/
theorem regular : ToralRegular D.X := by
  obtain ⟨Z, hz, hZ⟩ := b.property.1
  obtain ⟨w, hw, he⟩ := toralOrbit_eq_iff.mp (hz.trans D.orbit.symm)
  have h := leviWeyl_le S hw
  rw [leviWeyl_univ] at h
  obtain ⟨e, rfl⟩ := h
  rw [← he]
  intro i
  obtain ⟨j, rfl⟩ := e.val.indexEquiv.surjective i
  change weylPoint e.val.weightEquiv Z (A.datum.root (e.val.indexEquiv j)) ≠ 0
  rw [weylPoint_root]
  exact hZ j

/-- The reference measure and the entire vector it induces are unique. -/
theorem existsUnique_reductionValue : ∃! z, D.IsReductionValue z := by
  obtain ⟨dt, ht, hu⟩ := (reductionHaar D.e D.hT).2.1
  obtain ⟨v, hv, hv'⟩ := D.sums.evaluates_unique D.e D.hT dt ht.1
  refine ⟨v D.root, ⟨dt, ht, v, hv, rfl⟩, ?_⟩
  rintro _ ⟨du, hd, z, hz, rfl⟩
  have h := hu du hd
  subst du
  rw [hv' _ hz]

/-- The canonical scalar is characterized by the reduction measure test. -/
theorem isReductionValue_iff (z : ℂ) : D.IsReductionValue z ↔ z = D.reductionValue := by
  have ex := D.existsUnique_reductionValue
  have hv : D.IsReductionValue D.reductionValue := Classical.epsilon_spec ex.exists
  exact ⟨fun h => ex.unique h hv, fun h => h.symm ▸ hv⟩

private theorem smul_haar (dt : pointMeasure D.T) {a : ℝ≥0} (ha : 0 < a) :
    letI : TopologicalSpace (rationalPoints D.T.toGrp) := rationalPointTopology F D.T.X
    letI : MeasurableSpace (rationalPoints D.T.toGrp) := borel (rationalPoints D.T.toGrp)
    dt.IsHaarMeasure → (a • dt).IsHaarMeasure := by
  let : TopologicalSpace (rationalPoints D.T.toGrp) := rationalPointTopology F D.T.X
  let : MeasurableSpace (rationalPoints D.T.toGrp) := borel (rationalPoints D.T.toGrp)
  let : BorelSpace (rationalPoints D.T.toGrp) := ⟨rfl⟩
  have : Smooth D.T.toGrp.X.hom := D.hT.smooth
  let : IsTopologicalGroup (rationalPoints D.T.toGrp) :=
    rationalPoint_isTopologicalGroup F D.T.toGrp
  intro hdt
  exact Measure.IsHaarMeasure.nnreal_smul dt ha.ne'

end

variable {A B : BasedDatum} {ψ : Isogeny A B} {ρ : CommonAction ψ Γ}
  (M : LeviPair ρ) (h : ToralUnits ψ (SeparableClosure F))
  {b : RegularParameter π ρ.first M.first} {c : RegularParameter π ρ.second M.second}
  (D : RegularLieTower b) (E : RegularLieTower c)

/-- Aligning any two representatives on the graph gives compatible characters. -/
theorem compatible (hA : IsUnit (Nat.card A.datum.weylGroup : SeparableClosure F))
    (w : leviWeyl B M.second) (hw : weylPoint w.val (toralTransport ψ _ h D.X) = E.X) :
    CompatibleTori ψ D.e (w.val.trans E.e) := by
  apply toralCentralizers ρ M π.proj h D.X D.e _ hA D.regular D.chart
  apply ToralChart.align M.levi₂ w.property
  rw [hw]
  exact E.chart

/-- Even when the second chart was supplied in different coordinates, a
matching pair of values is precisely a common rescaling of the two references. -/
theorem matchedValues_iff (hp : GoodPrime ψ (ringChar 𝓀[F]))
    (hA : IsUnit (Nat.card A.datum.weylGroup : SeparableClosure F))
    (hbc : toralOrbit M.second (toralTransport ψ _ h D.X) = c.val) (z y : ℂ) :
    D.MatchedValues M h E z y ↔
      ∃ a : ℝ≥0, 0 < a ∧ z = (a : ℂ)⁻¹ * D.reductionValue ∧
        y = (a : ℂ)⁻¹ * E.reductionValue := by
  have hnorm (w : leviWeyl B M.second)
      (hw : weylPoint w.val (toralTransport ψ _ h D.X) = E.X) :=
    (pairedStableNormalization ψ D.e (w.val.trans E.e) D.hT E.hT D.sums E.sums
      hp (D.compatible M h E hA w hw)).2.2
  constructor
  · rintro ⟨w, hw, dt, du, hm, ⟨v, hv, rfl⟩, u, hu, rfl⟩
    obtain ⟨dt₀, du₀, v₀, u₀, ht₀, hd₀, _, hv₀, hu₀, hs⟩ := hnorm w hw
    obtain ⟨a, ha, _, _, h1, h2, _⟩ := hs dt du v u hm hv hu
    unfold ReductionHaar at hd₀
    rw [reductionMass_trans] at hd₀
    have ez := (D.isReductionValue_iff _).mp ⟨dt₀, ht₀, v₀, hv₀, rfl⟩
    have ey := (E.isReductionValue_iff _).mp ⟨du₀, hd₀, u₀, hu₀, rfl⟩
    exact ⟨a, ha, by rw [h1, ez], by rw [h2, ey]⟩
  · rintro ⟨a, ha, rfl, rfl⟩
    obtain ⟨w, hw, he⟩ := toralOrbit_eq_iff.mp (hbc.trans E.orbit.symm)
    obtain ⟨dt, ht, v, hv, hz⟩ := (D.isReductionValue_iff _).mpr rfl
    obtain ⟨du, hd, u, hu, hy⟩ := (E.isReductionValue_iff _).mpr rfl
    have hc := D.compatible M h E hA ⟨w, hw⟩ he
    have cmp := (pairedReductionHaar ψ D.e (w.trans E.e) D.hT E.hT hp hc).2.2.2.1
    have hdt := D.smul_haar dt ha ht.1
    have hdu := E.smul_haar du ha hd.1
    obtain ⟨v', hv', _⟩ := D.sums.evaluates_unique D.e D.hT _ hdt
    obtain ⟨u', hu', _⟩ := E.sums.evaluates_unique E.e E.hT _ hdu
    refine ⟨⟨w, hw⟩, he, a • dt, a • du, (cmp _ _).mpr ⟨hdt, hdu, ?_⟩,
      ⟨v', hv', ?_⟩, u', hu', ?_⟩
    · have hm := (pairedReductionHaar ψ D.e (w.trans E.e) D.hT E.hT hp hc).2.1
      rw [reductionMass_trans] at hm
      rw [Measure.smul_apply, Measure.smul_apply, ht.2, hd.2, hm]
    · rw [D.sums.evaluates_scale D.e D.hT ha hv hv', hz]
    · rw [E.sums.evaluates_scale E.e E.hT ha hu hu', hy]

end RegularLieTower

/-- Eliminate all choices of matched torus Haar measures from the full identity. -/
theorem regularLieNormalization.{f, l, rA, jA, kA, sA, tA, vB, wB, iB, jB, kB, sB, xA, tB,
    yA, rB, xB, yB, vA, wA, iA}
    {A : BasedDatum.{rA,xA,yA}} {B : BasedDatum.{rB,xB,yB}} {ψ : Isogeny A B}
    {Γ : Type l} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (π : UnramifiedQuotient F Γ) (h : ToralUnits ψ (SeparableClosure F))
    (j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second)
    (D : ∀ b : RegularParameter π ρ.first M.first,
      RegularLieTower.{f,l,vA,wA,iA,jA,kA,sA,tA,rA,xA,yA} b)
    (E : ∀ c : RegularParameter π ρ.second M.second,
      RegularLieTower.{f,l,vB,wB,iB,jB,kB,sB,tB,rB,xB,yB} c) :
    RegularLieNormalizationStatement M π h j D E := by
  intro hp hA hj
  have hm (b) := (D b).matchedValues_iff M h (E (j b)) hp hA (hj b _ (D b).orbit)
  refine ⟨fun b => (D b).isReductionValue_iff, fun c => (E c).isReductionValue_iff,
    fun b => (hm b _ _).mpr ⟨1, one_pos, by simp, by simp⟩, hm, ?_⟩
  intro S T ht
  unfold PairedRegularIdentity
  apply forall_congr'
  intro b
  obtain ⟨a, ha, hz, hy⟩ := (hm b _ _).mp (ht b)
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [hz, hy, mul_left_comm (ρ.coefficient M : ℂ), mul_right_inj' (inv_ne_zero ha')]

end Langlands.Endoscopy.Weighted
