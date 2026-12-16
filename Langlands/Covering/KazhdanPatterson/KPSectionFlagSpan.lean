import Langlands.Covering.KazhdanPatterson.KPSectionLongestVector
import Langlands.Group.GL.UpperBruhatFiltrationGeometryProof
import Langlands.Group.GL.IntegralCongruenceElimination
import Langlands.Covering.KazhdanPatterson.KPIwahoriWeylCoordinates
import Langlands.Covering.KazhdanPatterson.KPTameSeriesVector
import Langlands.Covering.KazhdanPatterson.KPTameSphericalCharacter

/-! # Generating Iwahori-fixed vectors by translates of an ordered spherical vector -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.Longest

open GeneralLinear GeneralLinear.IntegralReduction Conductor

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Synthesize any bi-invariant function from the translates of one vector
whose coefficient is the indicator of a subgroup of finite index. -/
theorem exists_of_indicator {G : Type*} [Group G] (J : Subgroup G) [J.FiniteIndex]
    (π : Representation ℂ G V) (S : Submodule ℂ V) (hS : ∀ g, ∀ x ∈ S, π g x ∈ S)
    (d : V) (hd : d ∈ S) (hi : ∀ k ∈ J, π k d = d)
    (f : V →ₗ[ℂ] ℂ) (hf : f d = 1) (h0 : ∀ k ∉ J, f (π k d) = 0)
    (a : G → ℂ) (hl : ∀ i ∈ J, ∀ k, a (i * k) = a k) (hr : ∀ i ∈ J, ∀ k, a (k * i) = a k) :
    ∃ y ∈ S, (∀ i ∈ J, π i y = y) ∧ ∀ k, f (π k y) = a k := by
  classical
  let : Fintype (G ⧸ J) := Fintype.ofFinite _
  let A (g : G) := a g⁻¹ • π g d
  have hA (g k : G) (h : (QuotientGroup.mk g : G ⧸ J) = QuotientGroup.mk k) : A g = A k := by
    have ht := QuotientGroup.eq.mp h
    calc
      A g = A (g * (g⁻¹ * k)) := by
        unfold A
        rw [mul_inv_rev, hl _ (inv_mem ht), map_mul, Module.End.mul_apply, hi _ ht]
      _ = A k := by rw [mul_inv_cancel_left]
  refine ⟨∑ t : G ⧸ J, A t.out, S.sum_mem (fun _ _ => S.smul_mem _ (hS _ _ hd)), ?_, ?_⟩
  · intro i hi'
    rw [map_sum]
    refine (Finset.sum_congr rfl ?_).trans
      (Equiv.sum_comp (MulAction.toPerm i : (G ⧸ J) ≃ (G ⧸ J)) (fun t => A t.out))
    intro t _
    refine Eq.trans (b := A (i * t.out)) ?_ (hA _ _ ?_)
    · unfold A
      rw [map_smul, mul_inv_rev, hr _ (inv_mem hi'), map_mul, Module.End.mul_apply]
    · change i • (QuotientGroup.mk t.out : G ⧸ J) = QuotientGroup.mk (i • t).out
      simp only [QuotientGroup.mk, Quotient.out_eq]
  · intro k
    rw [map_sum, map_sum, Fintype.sum_eq_single (QuotientGroup.mk k⁻¹)]
    · rw [hA _ k⁻¹ (Quotient.out_eq _)]
      unfold A
      rw [inv_inv, map_smul, map_smul, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
        map_one, Module.End.one_apply, hf, smul_eq_mul, mul_one]
    · intro t ht
      have hn : k * t.out ∉ J := by
        intro h
        apply ht
        exact (Quotient.out_eq t).symm.trans (QuotientGroup.eq.mpr (by rwa [inv_inv])).symm
      unfold A
      rw [map_smul, map_smul, ← Module.End.mul_apply, ← map_mul, h0 _ hn, smul_zero]

section

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
local notation "v" => ValuativeRel.valuation F
local notation "O" => Valuation.integer (ValuativeRel.valuation F)
local notation "K" => integralSubgroup O m
local notation "W" => Equiv.Perm (Fin (m+1))
local notation "I" => residueIwahori F m

/-- Permutation indexing the residue Bruhat cell of an integral matrix. -/
def flagIndex (k : K) : W := (exists_mem_upperBruhatCell (reduction O m k)).choose

theorem flagIndex_perm (w : W) : flagIndex (integralPerm v w) = w := by
  apply upperBruhatCell_index_eq (exists_mem_upperBruhatCell _).choose_spec
  rw [reduction_integralPerm]
  exact ⟨1, one_mem _, 1, one_mem _, by rw [one_mul, mul_one]⟩

theorem flagIndex_left (i : K) (hi : i ∈ I) (k : K) : flagIndex (i * k) = flagIndex k := by
  apply upperBruhatCell_index_eq (exists_mem_upperBruhatCell _).choose_spec
  rw [map_mul]
  exact mul_mem_upperBruhatCell _ _ _ ⟨reduction O m i, hi⟩
    (exists_mem_upperBruhatCell (reduction O m k)).choose_spec

theorem flagIndex_right (i : K) (hi : i ∈ I) (k : K) : flagIndex (k * i) = flagIndex k := by
  apply upperBruhatCell_index_eq (exists_mem_upperBruhatCell _).choose_spec
  rw [map_mul]
  exact mem_upperBruhatCell_mul _ _ _ ⟨reduction O m i, hi⟩
    (exists_mem_upperBruhatCell (reduction O m k)).choose_spec

theorem finiteIndex_residueIwahori : (I).FiniteIndex := by
  unfold residueIwahori
  infer_instance

open BushnellKutzko.SplitTypeJacquet (J0 blkOf)
local notation "J" => J0 F (blkOf (BlockShape.singletons (m+1)))

theorem mem_residueIwahori_iff (k : K) : k ∈ I ↔ k.val ∈ J := by
  have low (a : K) : a ∈ I ↔ ∀ i j, j < i → v (a.val i j) < 1 := by
    rw [residueIwahori, Subgroup.mem_comap, mem_upperTriangularSubgroup_iff]
    simp only [reduction_entry_zero]
  constructor
  · intro h
    obtain ⟨hk, hk'⟩ := (mem_integralSubgroup _ _ _).mp k.property
    exact ⟨(BaseChange.IwahoriSliceTrace.inOrd_singletons_iff _).mpr ⟨hk, (low k).mp h⟩,
      (BaseChange.IwahoriSliceTrace.inOrd_singletons_iff _).mpr ⟨hk', (low k⁻¹).mp (inv_mem h)⟩⟩
  · intro h
    exact (low k).mpr ((BaseChange.IwahoriSliceTrace.inOrd_singletons_iff _).mp h.1).2

end

open NormalizedTwoCocycle.Extension (projection sectionMap)
open GeneralLinear.Iwasawa Multiplicative
attribute [local instance] trivialCoefficientAction
set_option maxHeartbeats 900000
set_option quotPrecheck false

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {P : KPPrincipalSeriesCharacter σ D ε}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hP : P.IsCanonicalTame σ D c)

local notation "v" => ValuativeRel.valuation F
local notation "K" => integralSubgroup (ValuativeRel.valuation F).integer m
local notation "W" => Equiv.Perm (Fin (m+1))
local notation "I" => residueIwahori F m
local notation "κ" => kpSphericalIntegralLift hD
local notation "J" => @OpenSubgroup.toSubgroup σ.Extension _ D.topology (kpLiftedUpperIwahori σ D)
local notation "π" => (P.principalSeries hn).obj.representation

lemma map_residueIwahori : (I).map κ = J := by
  ext g
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← range_kpSphericalIntegralLift hD]
      exact ⟨_, rfl⟩
    · change projection σ (κ k) ∈ BushnellKutzko.SplitTypeJacquet.J0 F
        (BushnellKutzko.SplitTypeJacquet.blkOf (BlockShape.singletons (m+1)))
      rw [projection_kpSphericalIntegralLift]
      exact (mem_residueIwahori_iff k).mp hk
  · rintro ⟨hg, hh⟩
    rw [← range_kpSphericalIntegralLift hD] at hg
    obtain ⟨k, rfl⟩ := hg
    change projection σ (κ k) ∈ BushnellKutzko.SplitTypeJacquet.J0 F
      (BushnellKutzko.SplitTypeJacquet.blkOf (BlockShape.singletons (m+1))) at hh
    rw [projection_kpSphericalIntegralLift] at hh
    exact ⟨k, (mem_residueIwahori_iff k).mpr hh, rfl⟩

include hA hσ hskew hP in
/-- In a canonical tame principal series the single Iwahori indicator
suffices to generate every Iwahori-fixed vector. -/
theorem contains_fixed_of_indicator :
    letI := D.topology
    ∀ (S : Subrepresentation π) (d : (P.principalSeries hn).obj),
    d ∈ S.toSubmodule → (∀ k ∈ I, π (κ k) d = d) → P.scalarAtIdentity hn d = 1 →
    (∀ k ∉ I, P.scalarAtIdentity hn (π (κ k) d) = 0) → fixedVectors π J ≤ S.toSubmodule := by
  let := D.topology
  let : (I).FiniteIndex := finiteIndex_residueIwahori
  intro S d hd hi hf h0 y hy
  let a (k : K) := P.scalarValue hn y (sectionMap σ (permutation (m+1) F (flagIndex k)))
  obtain ⟨t, ht, hti, htf⟩ := exists_of_indicator I ((π).comp κ) S.toSubmodule
    (fun k _ h => S.apply_mem_toSubmodule _ h) d hd hi (P.scalarAtIdentity hn) hf h0 a
    (fun i h k => by unfold a; rw [flagIndex_left i h])
    (fun i h k => by unfold a; rw [flagIndex_right i h])
  suffices t = y by rwa [← this]
  apply P.eq_of_scalarValue_permutation hA hσ hskew hD hP _ hy
  · intro w
    have he := htf (integralPerm v w)
    change P.scalarAtIdentity hn (π (κ (integralPerm v w)) t) =
      P.scalarValue hn y (sectionMap σ (permutation (m+1) F (flagIndex (integralPerm v w)))) at he
    have hp : κ (integralPerm v w) = sectionMap σ (permutation (m+1) F w) :=
      hD.lift_baseElement_permutation w
    rw [P.scalarAtIdentity_action, hp, flagIndex_perm] at he
    exact he
  · rw [← map_residueIwahori hD]
    rintro ⟨_, k, hk, rfl⟩
    exact hti k hk

include hA hσ hskew hP in
/-- Under the spherical recursion and the order on the lattice character,
any subrepresentation containing the normalized spherical vector contains
the Iwahori-fixed subspace. -/
theorem contains_fixed_of_ordered
    (M : CoverSphericalModel v m σ.Extension (Subgroup.center σ.Extension))
    (hκ : M.κ = κ) (hM : M.HasSphericalRecursion) (ho : FML.ord F (M.ϖ : F) = 1)
    (z : Multiplicative (Fin (m+1) → ℤ) →* ℂˣ) (hz : z (ofAdd 1) = M.χ M.tC)
    (hord : Monotone fun i => ‖coord z i‖) :
    letI := D.topology
    ∀ (S : Subrepresentation π) (x : (P.principalSeries hn).obj), x ∈ S.toSubmodule →
    x ∈ fixedVectors π D.lift.range →
    P.scalarValue hn x = M.sphericalVector (z * M.latticeModulus) →
    fixedVectors π J ≤ S.toSubmodule := by
  let := D.topology
  have := D.isTopologicalGroup
  intro S x hx hxK hxv
  have he : M.κ.range = D.lift.range := by rw [hκ, range_kpSphericalIntegralLift]
  have hc : IsCompact (M.κ.range : Set σ.Extension) := by
    rw [he]
    exact isCompact_kpLiftOpenSubgroup hD
  have hop : IsOpen (M.κ.range : Set σ.Extension) := by rw [he]; exact D.isOpenEmbedding_lift.isOpen_range
  have hk (k) : π (M.κ k) x = x := hxK ⟨_, he ▸ (show M.κ k ∈ M.κ.range from ⟨_, rfl⟩)⟩
  obtain ⟨d, hd, hi, hf, h0⟩ := exists_iwahori_vector M π S x hx hk z hz (P.scalarAtIdentity hn)
    (fun g => (P.scalarAtIdentity_action (hn := hn) g x).trans (congrFun hxv g)) hc hop hM ho hord
  rw [hκ] at hi h0
  exact contains_fixed_of_indicator hD hA hσ hskew hP S d hd hi hf h0

end Langlands.KazhdanPatterson.Longest
