import Langlands.Covering.KazhdanPatterson.KPLocalLiftedIwahori
import Langlands.Covering.KazhdanPatterson.KPScalarIntertwiner
import Langlands.Covering.KazhdanPatterson.KPUnramifiedSphericalLine
import Langlands.Covering.KazhdanPatterson.KPSphericalRankOne

/-! # Weyl coordinates of genuine Iwahori-fixed vectors -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation upperTriangularSubgroup mem_upperTriangularSubgroup_iff)
open GeneralLinear.BlockShape (singletons)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open BushnellKutzko.SplitTypeJacquet (J0 blkOf)
open scoped NNReal
open ValuativeRel (valuation)

attribute [local instance] trivialCoefficientAction

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) {hn : (n : F) ≠ 0}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "I₀" => J0 F (blkOf (singletons (m + 1)))
local notation "q" => projection σ
local notation "K" => D.lift.range
local notation "M" => leviPreimage (singletons (m + 1)) σ
local notation "T" => kpParabolicTriple σ D hn (singletons (m + 1))
local notation "W" => Equiv.Perm (Fin (m + 1))
local notation:max "p" w:max => sectionMap σ (permutation (m + 1) F w)

/-- The lift of the upper Iwahori inside the lifted integral level. -/
def kpLiftedUpperIwahori : @OpenSubgroup σ.Extension _ D.topology := by
  let : TopologicalSpace σ.Extension := D.topology
  refine ⟨K ⊓ (I₀).comap q, ?_⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (Valuation.integer (valuation F))
  exact D.isOpenEmbedding_lift.isOpen_range.inter
    ((BaseChange.RotationCosetTables.isOpen_J0_blk hπ
      (singletons (m + 1))).preimage D.continuous_projection)

local notation "I" => @OpenSubgroup.toSubgroup σ.Extension _ D.topology (kpLiftedUpperIwahori σ D)

private theorem mem_base_of_mem_iwahori (hD : IsKPNormalizedIntegralSplitData σ D hn)
    {i : GeneralLinear (m + 1) F} (hi : i ∈ I₀) : i ∈ D.base := by
  change i ∈ D.base.toSubgroup
  rw [hD.1]
  exact iwahori_le_integralSubgroup hi

variable {σ D}

/-- The normalized sections over permutation matrices belong to the lifted integral level. -/
theorem permutationSection_mem_range (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (w : W) : p w ∈ K :=
  ⟨_, hD.lift_baseElement_permutation w⟩

/-- The permutation sections multiply according to the Weyl group, by the integral splitting. -/
theorem permutationSection_mul (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (v w : W) : p v * p w = p (v * w) := by
  rw [← hD.lift_baseElement_permutation v, ← hD.lift_baseElement_permutation w,
    ← hD.lift_baseElement_permutation (v * w), ← map_mul]
  congr 1
  exact Subtype.ext (map_mul (permutation (m + 1) F) v w).symm

/-- A permutation lift conjugates an element of the integral lifted torus into the
lifted upper Iwahori. -/
theorem permutationSection_inv_mul_torus_mul_mem_iwahori
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (w : W) (t : M) (ht : t.val ∈ K) :
    (p w)⁻¹ * t.val * (p w) ∈ I := by
  have hw := permutationSection_mem_range hD w
  have hK : (p w)⁻¹ * t.val * (p w) ∈ K := mul_mem (mul_mem (inv_mem hw) ht) hw
  refine ⟨hK, mem_iwahori_of_mem_integralSubgroup_of_mem_upperTriangular ?_ ?_⟩
  · obtain ⟨k, hk⟩ := hK
    rw [← hk, D.projects]
    exact hD.1 ▸ k.property
  · have ht' := conj_inv_mem_leviPreimage_singletons σ
      (projection_sectionMap σ (permutation (m + 1) F w)) t.property
    let b : M := ⟨_, ht'⟩
    change q b.val ∈ upperTriangularSubgroup (m + 1) F
    rw [← diagonalUnits_kpTorusCoordinates σ b, mem_upperTriangularSubgroup_iff]
    intro i j hij
    rw [GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.diagonal_apply_ne _ hij.ne']

private theorem exists_parabolic_mul_permutation_mul_iwahori
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (g : σ.Extension) :
    ∃ (b : @ClosedSemidirect.Triple.P _ _ D.topology T) (w : W) (i : I),
      g = b.val * (p w) * i.val := by
  obtain ⟨w, b, i, h⟩ :=
    BaseChange.CyclicPrincipalSeriesIwahoriCoordinates.exists_borel_permutation_iwahori (q g)
  let k := D.lift ⟨i.val, mem_base_of_mem_iwahori σ D hD i.property⟩
  have hk : q k = i.val := D.projects _
  have hi : k ∈ I := by
    refine ⟨⟨_, rfl⟩, ?_⟩
    change q k ∈ I₀
    rw [hk]
    exact i.property
  let b₀ := g * k⁻¹ * (p w⁻¹)⁻¹
  have hb₀ : b₀ ∈ @ClosedSemidirect.Triple.P _ _ D.topology T := by
    change q b₀ ∈ (singletons (m + 1)).parabolic F
    rw [BlockShape.singletons_mem_parabolic_iff]
    have hb : q b₀ = b.val := by
      simp only [b₀, map_mul, map_inv, hk, projection_sectionMap, h]
      group
    rw [hb]
    exact (mem_upperTriangularSubgroup_iff _).mp b.property
  refine ⟨⟨b₀, hb₀⟩, w⁻¹, ⟨k, hi⟩, ?_⟩
  change g = g * k⁻¹ * (p w⁻¹)⁻¹ * (p w⁻¹) * k
  group

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- Right invariance of the scalar value function is equivalent to fixedness of the vector. -/
theorem mem_fixedVectors_iff_scalarValue_mul {J : Subgroup σ.Extension}
    (f : letI := D.topology; (P.principalSeries hn).obj) :
    (letI := D.topology; f ∈ fixedVectors (P.principalSeries hn).obj.representation J) ↔
      ∀ k ∈ J, ∀ x, P.scalarValue hn f (x * k) = P.scalarValue hn f x := by
  let : TopologicalSpace σ.Extension := D.topology
  constructor
  · intro h k hk x
    have hf : (P.principalSeries hn).obj.representation k f = f :=
      (Representation.mem_invariants _ _).mp h ⟨k, hk⟩
    rw [← P.scalarValue_action hn, hf]
  · intro h
    apply (Representation.mem_invariants _ _).mpr
    intro k
    apply P.scalarValue_injective hn
    funext x
    exact (P.scalarValue_action hn k.val x f).trans (h k.val k.property x)

private theorem scalarValue_torus_mul_eq_torusValue
    (f : letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension) (t : M) :
    P.scalarValue hn f (t.val * x) =
      (((kpTorusHalfModulus σ D hn t : ℝ≥0) : ℝ) : ℂ) * (f.val.val x).val.val t := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have h := inducedTorusValue_mul T P.subgroup P.character f 1 1 t x
  change P.scalarValue hn f ((1 : σ.Extension) * t.val * x) =
    (((kpTorusHalfModulus σ D hn t : ℝ≥0) : ℝ) : ℂ) * (f.val.val x).val.val (1 * t) at h
  simpa only [one_mul] using h

private def torusValueAtPermutation
    (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (f : letI := D.topology; (P.principalSeries hn).obj)
    (hf : ∀ i ∈ I, ∀ x, P.scalarValue hn f (x * i) = P.scalarValue hn f x)
    (w : W) : letI := D.topology;
      fixedVectors P.torusRepresentation.obj.representation (kpTorusIntegralSubgroup σ D) := by
  let : TopologicalSpace σ.Extension := D.topology
  refine ⟨f.val.val (p w), ?_⟩
  apply (Representation.mem_invariants _ _).mpr
  intro j
  apply Subtype.ext (Subtype.ext ?_)
  funext t
  change (f.val.val (p w)).val.val (t * j.val) = (f.val.val (p w)).val.val t
  let x := (p w)⁻¹ * j.val.val * (p w)
  have hx : x ∈ I := permutationSection_inv_mul_torus_mul_mem_iwahori hD w j.val j.property
  have heq : (t * j.val).val * (p w) = (t.val * (p w)) * x := by
    dsimp only [x, Subgroup.coe_mul]
    group
  have hδ : kpTorusHalfModulus σ D hn j.val = 1 :=
    kpTorusHalfModulus_of_units hn (diagonalUnits_kpTorusCoordinates σ j.val).symm
      (torusUnits_mem_unitGroup_of_mem_range σ D hn hD j.property)
  have htm : kpTorusHalfModulus σ D hn (t * j.val) = kpTorusHalfModulus σ D hn t := by
    simp only [map_mul, hδ, mul_one]
  have ht : (((kpTorusHalfModulus σ D hn t : ℝ≥0) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Units.ne_zero (kpTorusHalfModulus σ D hn t)
  apply mul_left_cancel₀ ht
  calc
    _ = P.scalarValue hn f ((t * j.val).val * (p w)) := by
      simpa only [htm] using (P.scalarValue_torus_mul_eq_torusValue f (p w) (t * j.val)).symm
    _ = P.scalarValue hn f (t.val * (p w)) := heq ▸ hf x hx (t.val * (p w))
    _ = _ := P.scalarValue_torus_mul_eq_torusValue f (p w) t

variable {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin (m + 1) → Fˣ,
    σ (GeneralLinear.Iwasawa.diagonalUnits t, GeneralLinear.Iwasawa.diagonalUnits u) =
      torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)

include hA hσ hskew in
/-- Equal scalar values at two permutation lifts imply equal scalar values after left
translation by any element of the covered torus. -/
theorem scalarValue_torus_mul_permutation_eq
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (hP : P.IsCanonicalTame σ D c)
    {f f' : letI := D.topology; (P.principalSeries hn).obj}
    (hf : ∀ i ∈ I, ∀ x, P.scalarValue hn f (x * i) = P.scalarValue hn f x)
    (hf' : ∀ i ∈ I, ∀ x, P.scalarValue hn f' (x * i) = P.scalarValue hn f' x)
    {w w' : W} (he : P.scalarValue hn f (p w) = P.scalarValue hn f' (p w')) (t : M) :
    P.scalarValue hn f (t.val * (p w)) = P.scalarValue hn f' (t.val * (p w')) := by
  let : TopologicalSpace σ.Extension := D.topology
  have hv : P.torusValueAtPermutation hD f hf w = P.torusValueAtPermutation hD f' hf' w' :=
    KPPrincipalSeriesCharacter.torusFixedEval_injective σ D hn H c hA hσ hskew hD P hP he
  calc
    _ = _ := P.scalarValue_torus_mul_eq_torusValue f (p w) t
    _ = (((kpTorusHalfModulus σ D hn t : ℝ≥0) : ℝ) : ℂ) * (f'.val.val (p w')).val.val t :=
      congrArg (fun z => (((kpTorusHalfModulus σ D hn t : ℝ≥0) : ℝ) : ℂ) * z.val.val.val t) hv
    _ = _ := (P.scalarValue_torus_mul_eq_torusValue f' (p w') t).symm

include hA hσ hskew in
/-- A genuine Iwahori-fixed vector of a canonical tame datum is determined by its scalar
values at the permutation lifts. -/
theorem eq_of_scalarValue_permutation
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (hP : P.IsCanonicalTame σ D c)
    {f f' : letI := D.topology; (P.principalSeries hn).obj}
    (hf : letI := D.topology; f ∈ fixedVectors (P.principalSeries hn).obj.representation I)
    (hf' : letI := D.topology; f' ∈ fixedVectors (P.principalSeries hn).obj.representation I)
    (he : ∀ w : W, P.scalarValue hn f (p w) = P.scalarValue hn f' (p w)) : f = f' := by
  let : TopologicalSpace σ.Extension := D.topology
  apply P.scalarValue_injective hn
  funext g
  obtain ⟨b, w, i, rfl⟩ := exists_parabolic_mul_permutation_mul_iwahori hD g
  have h₁ := (P.mem_fixedVectors_iff_scalarValue_mul f).mp hf
  have h₂ := (P.mem_fixedVectors_iff_scalarValue_mul f').mp hf'
  rw [h₁ i.val i.property, h₂ i.val i.property, ← (T).decomposition_val b, mul_assoc]
  rw [P.scalarValue_unipotent_mul hn f ((T).decomposition b).1.property,
    P.scalarValue_unipotent_mul hn f' ((T).decomposition b).1.property]
  exact P.scalarValue_torus_mul_permutation_eq hA hσ hskew hD hP h₁ h₂ (he w) ((T).decomposition b).2

end KPPrincipalSeriesCharacter

end Langlands.KazhdanPatterson
