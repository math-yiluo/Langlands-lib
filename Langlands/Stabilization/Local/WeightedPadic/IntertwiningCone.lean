import Langlands.Stabilization.Local.WeightedPadic.IntertwiningParameters
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningDecay
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningCoordinates
import Langlands.Representation.Plancherel.ParabolicIntertwiningConeReduction
import Langlands.Representation.Plancherel.ActualCommonLeviUnitaryContinuation

/-! # Restricting the convergence region to the twisted height parameters -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Topology Filter
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Local.WeightedPadic.StandardChart
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Weighted TwistPolynomial
open Langlands.AlgebraicGeometry.PointTopology
open Plancherel Aubert.General Aubert.General.GroupTransport Plancherel.StandardIntertwining
open Plancherel.DynamicOppositeStandardIntertwining
open GroupScheme.MatrixRepresentation
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option quotPrecheck false
universe v u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] {Λ : AddSubgroup E}
  (L Q : SourceLevi X M) (e : HeightImage M.α ≃+ Λ)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {a : T.toGrp ⟶ M.G}
  (r : ParabolicRootPresentation L.L.incl L.L.levi a)
  (r' : ParabolicRootPresentation Q.L.incl Q.L.levi a)

local notation "G₀" => rationalPoints X.G
local notation "M₀" => rationalPoints M.G
local notation "β₀" => rationalPoints.mapEquiv M.α
local notation "Mp" => parabolicLeviPointSubgroup L.L.incl L.L.levi
local notation "Up" => (SubgroupFunctor.range (L.L.radical ≫ L.L.incl)).carrier (Over.mk (𝟙 _))
local notation "Vp" => (SubgroupFunctor.range (Q.L.radical ≫ Q.L.incl)).carrier (Over.mk (𝟙 _))
local notation "Pp" => (SubgroupFunctor.range L.L.incl).carrier (Over.mk (𝟙 _))

private def action : G₀ ≃ₜ* G₀ where
  toMulEquiv := rationalPoints.mapEquiv (adjointAt X.α L.L.z)
  continuous_toFun := continuous_rationalPointMap F (adjointAt X.α L.L.z).hom.hom.hom
  continuous_invFun := continuous_rationalPointMap F (adjointAt X.α L.L.z).inv.hom.hom

private theorem action_map {D : GroupScheme (Spec (CommRingCat.of F))}
    (j : D ⟶ X.G) (b : D ≅ D) (hb : b.hom ≫ j = j ≫ (adjointAt X.α L.L.z).hom) (m : rationalPoints D) :
    action L (rationalPoints.map j m) = rationalPoints.map j (rationalPoints.mapEquiv b m) := by
  change (m ≫ j.hom.hom) ≫ (adjointAt X.α L.L.z).hom.hom.hom = (m ≫ b.hom.hom.hom) ≫ j.hom.hom
  rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom,hb]

private theorem action_mem {D : GroupScheme (Spec (CommRingCat.of F))}
    (j : D ⟶ X.G) (b : D ≅ D) (hb : b.hom ≫ j = j ≫ (adjointAt X.α L.L.z).hom) (x : G₀) :
    x ∈ (rationalPoints.map j).range ↔ action L x ∈ (rationalPoints.map j).range := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,(action_map L j b hb y).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := (rationalPoints.mapEquiv b).surjective y
    exact ⟨z,(action L).injective ((action_map L j b hb z).trans hy)⟩

private theorem action_levi (x : G₀) : x ∈ Mp ↔ action L x ∈ Mp :=
  action_mem L _ _ L.L.twist x

private theorem action_radical (x : G₀) : x ∈ Up ↔ action L x ∈ Up := by
  have hs := L.L.square 1
  rw [L.L.origin,map_one,one_mul] at hs
  exact action_mem L _ _ hs x

private theorem action_target (hc : CommonLevi L Q) (x : G₀) : x ∈ Vp ↔ action L x ∈ Vp := by
  have hs := Q.L.square 1
  rw [← hc.2.1,L.L.origin,map_one,one_mul] at hs
  exact action_mem L _ _ hs x

private theorem action_source (h : IsSemidirectDecomposition Pp Mp Up) (x : G₀) :
    x ∈ Pp ↔ action L x ∈ Pp := by
  have iff (y : G₀) : y ∈ Pp ↔ ∃ m : G₀, m ∈ Mp ∧ m⁻¹ * y ∈ Up := by
    refine ⟨fun hy => ⟨h.projection ⟨y,hy⟩, Subtype.property _, h.projection_inv_mul_mem _⟩, ?_⟩
    rintro ⟨m,hm,hu⟩
    simpa using (Pp).mul_mem (h.levi_le hm) (h.unipotent_le hu)
  rw [iff,iff]
  constructor
  · rintro ⟨m,hm,hu⟩
    exact ⟨_,(action_levi L m).mp hm,by simpa using (action_radical L _).mp hu⟩
  · rintro ⟨m,hm,hu⟩
    obtain ⟨m,rfl⟩ := (action L).surjective m
    exact ⟨m,(action_levi L m).mpr hm,(action_radical L _).mpr (by simpa using hu)⟩

/-- Twisted parameters in the literal point subgroup used by the cone estimates. -/
def pointLift (z : ComplexTwist Λ) := parabolicLeviUnramifiedCharactersHomeomorph r (lift e z)

private theorem point_average [Module ℝ E]
    (χ : unramifiedCharacters (parabolicLeviRationalNormCharacters r)) :
    ∃ k : ℕ, 0 < k ∧ ∃ z : ComplexTwist Λ, ∀ (s : RealTorus Λ) (m : Mp),
      ‖((pointLift L e r (z * unitary s)).val m : ℂ)‖ ^ k =
        ∏ i ∈ Finset.range k, ‖(χ.val ((subgroupEquiv (action L) (action_levi L))^[i] m) : ℂ)‖ := by
  obtain ⟨k,hk,z,hz⟩ := average e ((parabolicLeviUnramifiedCharactersHomeomorph r).symm χ)
  refine ⟨k,hk,z,fun s m => ?_⟩
  obtain ⟨x,rfl⟩ := (parabolicLeviPointHomeomorph r).surjective m
  unfold pointLift
  rw [parabolicLeviUnramifiedCharactersHomeomorph_apply,ContinuousMulEquiv.symm_apply_apply,
    norm_translate,hz]
  apply Finset.prod_congr rfl
  intro i hi
  clear hi
  have eq : parabolicLeviPointHomeomorph r (β₀^[i] x) =
      (subgroupEquiv (action L) (action_levi L))^[i] (parabolicLeviPointHomeomorph r x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
      exact Subtype.ext (action_map L _ _ L.L.twist _).symm
  rw [parabolicLeviUnramifiedCharactersHomeomorph_symm_apply,eq]

open Plancherel.DynamicCommonLeviStructuralComparison
attribute [local instance]
  equalitySubgroupMeasurable equalitySubgroupBorel equalityIntersectionMeasurable equalityIntersectionBorel
  equalityQuotientMeasurable equalityQuotientBorel

local notation "Pq" => (SubgroupFunctor.range Q.L.incl).carrier (Over.mk (𝟙 _))
local notation "Z" => QuotientSpace (U := Up) Vp
local notation "ρM" => parabolicLeviRationalNormCharacters r

variable [Module ℝ E]
include r' in
/-- The cone bounds give a full-domain open set meeting the twisted torus
along a translate of its whole unitary subgroup. The set is independent of
the admissible unitarizable inducing representation. -/
theorem cone_start (hL : CommonLevi L Q)
    (h : IsSemidirectDecomposition Pp Mp Up) (hU : IsClosed (Up : Set G₀))
    (h' : IsSemidirectDecomposition Pq Mp Vp) (hV : IsClosed (Vp : Set G₀))
    (hP : IsClosed (Pp : Set G₀)) (K : OpenSubgroup G₀) (hK : IsCompact (K : Set G₀))
    (hPK : ∀ g : G₀, ∃ p : Pp, ∃ k : K, g = (p : G₀) * (k : G₀))
    (hr : Continuous h.projection)
    (ν : Measure Z) (μV : Measure Vp) (μI : Measure ((Up).subgroupOf Vp))
    [IsHaarMeasure μV] [μV.Regular] [IsMulRightInvariant μV]
    [IsHaarMeasure μI] [μI.Regular] [IsMulRightInvariant μI]
    (hν : QuotientIntegration.IsCompatible ((Up).subgroupOf Vp) μV μI ν)
    (hsq : SquaredModulusCompatibility h hU h' hV)
    {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation X.G (Fin N)) (hρ : IsClosedSubgroup ρ)
    (C : ℝ → Set (unramifiedCharacters ρM)) (hne : ∀ R, (C R).Nonempty)
    (hcone : ParabolicOppositeConeDecay r (U'pt := Vp) h hU K ρ C) :
    ∃ (z : ComplexTwist Λ) (Ω : Set (unramifiedCharacters ρM)), IsOpen Ω ∧
      (∀ s, pointLift L e r (z * unitary s) ∈ Ω) ∧
      ∀ (π : SmoothRep.{0,0,u} ℂ Mp), π.IsAdmissible → IsUnitarizable π.representation →
        (∀ χ : Ω, domain h hU Vp
          (π.twist χ.val.val.toMonoidHom (unramifiedCharacter_isOpen_ker ρM χ.val)) ν = ⊤) ∧
        ∀ hδ : IsUnimodularModulus Up hU,
          CompactIntegralLocallyDominatedOn h hU hδ K hP hK hPK ρM
            (continuous_parabolicLeviRationalNormCharacters r) hr π Vp ν Ω := by
  have := X.D.reductive.smooth
  obtain ⟨t,ht⟩ := BruhatTits.DynamicUnipotentContainment.exists_unit_tendsto_pow_zero (F := F)
  let hc := parabolic_isOpenCellContraction r r' hL.1 L.L.unipotent Q.L.unipotent rfl rfl rfl h' t ht
  have : ν.Regular := hν.regular
  obtain ⟨D,hD⟩ := exists_integrable_quotientChart_symm_rationalMatrixNorm r r' hL.1 L.L.unipotent
    Q.L.unipotent rfl rfl rfl h' hV ρ hρ t ht ν hν.right_invariant
  obtain ⟨R,hR⟩ := hcone 0 (D + 1)
  let σ : Z → Vp := fun q => (hc.quotientChart.symm q : Vp)
  have hσ : ∀ q, Quotient.mk _ (σ q) = q := fun q => by
    have eq := hc.quotientChart.apply_symm_apply q
    rw [HarishChandraSchwartz.IsOpenCellContraction.quotientChart_apply] at eq
    exact eq
  have hd := hR σ hσ (fun q => (hc.quotientChart.symm q).2)
  simp only [pow_zero] at hd
  have hW : Integrable (fun q => rationalMatrixNorm F ρ ((σ q : Vp) : G₀) ^ (-((D : ℝ) + 1))) ν :=
    hD _ (by linarith)
  obtain ⟨χ,hχ⟩ := hne R
  obtain ⟨k,hk,z,hz⟩ := point_average L e r χ
  obtain ⟨Ω,ho,hw,W',hi,hd'⟩ := decay_average h K σ ρM hU hV hK hPK hσ hν (action L)
    (action_source L h) (action_levi L) (action_radical L) (action_target L Q hL) χ hW hχ hd k hk
  refine ⟨z,Ω,ho,fun s => hw _ (hz s),fun π hadm hunit => ?_⟩
  let : LocallyCompactSpace Mp := (isClosed_parabolicLeviPointSubgroup r).locallyCompactSpace
  have hcof := compactOpenCofinal_of_nonarchimedean Mp
  have hcoeff : ∀ (v : π) (ℓ : SmoothDual π.representation),
      ∃ c : ℝ, 0 < c ∧ ∀ m, ‖ℓ.val (π.representation m v)‖ ≤ c * (fun _ : Mp => (1 : ℝ)) m := by
    intro x ℓ
    obtain ⟨c,hc,hb⟩ := hunit.smoothCoefficient_bounded hcof hadm ℓ x
    refine ⟨c+1,add_pos_of_nonneg_of_pos hc zero_lt_one,fun m => ?_⟩
    rw [mul_one]
    exact (hb m).trans (le_add_of_nonneg_right zero_le_one)
  constructor
  · intro χ
    rw [← scalarDomain_eq_domain h hU Vp _ ν h' hV μV μI hν
      (isClosed_parabolicLeviPointSubgroup r) ((SmoothRep.isAdmissible_twist_iff _ _ π).mpr hadm) hsq]
    exact scalarDomain_twist_eq_top_of_quotientDecay h hU K ρM Vp hK hPK π ν (fun _ => 1)
      (fun _ => zero_le_one) hcoeff σ hσ W' hi hd' χ.val χ.property
  · intro hδ
    exact compactIntegralLocallyDominatedOn_of_quotientDecay h hU K ρM Vp hδ hP hK hPK
      (continuous_parabolicLeviRationalNormCharacters r) hr π ν (fun _ => 1) (fun _ => zero_le_one)
      hcoeff σ hσ W' hi hd'

end Langlands.Stabilization.Local.WeightedPadic.StandardChart
