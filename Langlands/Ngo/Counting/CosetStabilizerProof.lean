import Langlands.Ngo.Counting.CosetStabilizer
import Langlands.Ngo.Counting.PeriodicCosetsProof
import Langlands.Ngo.Counting.PeriodicPicard
import Langlands.GroupScheme.RelativeIdentityComponent.BaseChange
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # Stabilizers by descent to periodic subfields -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo.Counting
universe u v w

open Function _root_.Topology

private lemma powerInOpen {T G : Type*} [Group T] [Group G]
    [TopologicalSpace T] [TopologicalSpace G] [IsTopologicalGroup T] [IsTopologicalGroup G]
    (i : T →* G) (hi : IsClosedEmbedding i) (V : Subgroup T) (U : Subgroup G)
    (hv : IsOpen (V : Set T)) (hu : IsCompact (U : Set G))
    (a : T) (g : G) (h : g⁻¹ * i a * g ∈ U) : ∃ n : ℕ, 0 < n ∧ a ^ n ∈ V := by
  let c := (MulAut.conj g⁻¹).toMonoidHom.comp i
  have hc (x) : c x = g⁻¹ * i x * g := by
    change MulAut.conj g⁻¹ (i x) = _
    rw [MulAut.conj_apply, inv_inv]
  have he : IsClosedEmbedding c := by
    have : (c : T → G) = fun x => g⁻¹ * i x * g := funext hc
    rw [this]
    exact ((Homeomorph.mulRight g).isClosedEmbedding.comp
      (Homeomorph.mulLeft g⁻¹).isClosedEmbedding).comp hi
  let W := U.comap c
  have hw : IsCompact (W : Set T) := he.isCompact_preimage hu
  have ha : a ∈ W := by change c a ∈ U; rwa [hc]
  have := Haar.finiteIndex_subgroupOf_compact_open W V hw hv
  have hm : V.relIndex W ≠ 0 := Subgroup.FiniteIndex.index_ne_zero (H := V.subgroupOf W)
  obtain ⟨n, hn, _, hn'⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hm ha
  exact ⟨n, hn, hn'.1⟩

section LocalField

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

set_option maxHeartbeats 800000 in
private theorem localPower {T G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffine T.X.left] [IsAffine G.X.left]
    [LocallyOfFiniteType T.X.hom] [LocallyOfFiniteType G.X.hom]
    (i : T ⟶ G) [IsClosedImmersion i.hom.hom.left]
    (M : IntegralModel ↥𝒪[K] K T) (N : IntegralModel ↥𝒪[K] K G)
    (a : rationalPoints T) (g : rationalPoints G)
    (h : g⁻¹ * rationalPoints.map i a * g ∈ N.integralPoints) :
    ∃ n : ℕ, 0 < n ∧ a ^ n ∈ M.integralPoints := by
  let : TopologicalSpace (rationalPoints T) := rationalPointTopology K T.X
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology K G.X
  have : IsTopologicalGroup (rationalPoints T) := rationalPoint_isTopologicalGroup K T
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup K G
  have hi : IsClosedEmbedding (rationalPoints.map i) :=
    isClosedEmbedding_rationalPointMap K i.hom.hom
  exact powerInOpen (rationalPoints.map i) hi M.integralPoints N.integralPoints
    M.isOpen_integralPoints_localField N.isCompact_integralPoints_localField a g h

end LocalField

section Tower

variable {F : Type u} [Field F] [ValuativeRel F]
    {T G : GroupScheme (Spec (CommRingCat.of F))} (f : T ⟶ G)
    (M : IntegralModel ↥𝒪[F] F T) (N : IntegralModel ↥𝒪[F] F G)
    (K E : Type u) [Field K] [Field E] [Algebra F K] [Algebra F E]

omit [ValuativeRel F] in
/-- Extension in a tower commutes with a morphism over the ground field. -/
theorem rationalTowerExtend_map [Algebra K E] [IsScalarTower F K E]
    (a : rationalPoints (baseChanged F K T)) :
    rationalTowerExtend F K E G (rationalPoints.map ((GroupScheme.baseChange (baseMap F K)).map f) a) =
      rationalPoints.map ((GroupScheme.baseChange (baseMap F E)).map f) (rationalTowerExtend F K E T a) := by
  apply (baseChangeCoeffEquiv F E G).injective
  rw [baseChangeCoeffEquiv_rationalTowerExtend, baseChangeCoeffEquiv_map,
    baseChangeCoeffEquiv_map, baseChangeCoeffEquiv_rationalTowerExtend]
  exact DFunLike.congr_fun (T.affinePointsTarget_naturality f
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom F K E))) _

variable [IsAffine T.X.left] [IsAffine G.X.left]
  [LocallyOfFiniteType T.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsClosedImmersion f.hom.hom.left] [ValuativeRel E] [ValuativeExtension F E]

set_option maxHeartbeats 1300000 in
private theorem powerFromSubfield [Algebra K E] [IsScalarTower F K E]
    [ValuativeRel K] [ValuativeExtension F K] [ValuativeExtension K E]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (a : rationalPoints (baseChanged F K T)) (g : rationalPoints (baseChanged F K G))
    (h : (rationalTowerExtend F K E G g)⁻¹ *
      rationalPoints.map ((GroupScheme.baseChange (baseMap F E)).map f) (rationalTowerExtend F K E T a) *
      rationalTowerExtend F K E G g ∈ (N.baseChangeValued E).integralPoints) :
    ∃ n : ℕ, 0 < n ∧ (rationalTowerExtend F K E T a) ^ n ∈ (M.baseChangeValued E).integralPoints := by
  have : IsAffine (baseChanged F K T).X.left :=
    inferInstanceAs (IsAffine (pullback T.X.hom (baseMap F K)))
  have : IsAffine (baseChanged F K G).X.left :=
    inferInstanceAs (IsAffine (pullback G.X.hom (baseMap F K)))
  have : LocallyOfFiniteType (baseChanged F K T).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd T.X.hom (baseMap F K)))
  have : LocallyOfFiniteType (baseChanged F K G).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom (baseMap F K)))
  let i : baseChanged F K T ⟶ baseChanged F K G := (GroupScheme.baseChange (baseMap F K)).map f
  have : IsClosedImmersion i.hom.hom.left := MorphismProperty.of_isPullback
    (RelativeIdentityComponent.overPullback_isPullback (baseMap F K) f.hom.hom).flip
    (inferInstanceAs (IsClosedImmersion f.hom.hom.left))
  have h' : g⁻¹ * rationalPoints.map i a * g ∈ (N.baseChangeValued K).integralPoints := by
    rw [← N.mem_integralPoints_rationalTowerExtend_iff K E, map_mul, map_mul, map_inv]
    exact (by unfold i; rw [rationalTowerExtend_map]; exact h)
  obtain ⟨n, hn, ht⟩ := localPower i (M.baseChangeValued K) (N.baseChangeValued K) a g h'
  exact ⟨n, hn, by rw [← map_pow, M.mem_integralPoints_rationalTowerExtend_iff K E]; exact ht⟩

open Langlands.FieldTheory Langlands.LocalField.FiniteExtension

set_option maxHeartbeats 1300000 in
private theorem powerOfPeriodic [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (τ : E ≃ₐ[F] E)
    (hτ : ∀ z : E, τ z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[E] E))
    (hf : ∀ z : E, τ z = z → z ∈ Set.range (algebraMap F E)) (n : ℕ) (hn : 0 < n)
    (a : rationalPoints (baseChanged F E T)) (g : rationalPoints (baseChanged F E G))
    (ha : IsPeriodicPt (rationalConjugate F E T τ) n a)
    (hg : IsPeriodicPt (rationalConjugate F E G τ) n g)
    (h : g⁻¹ * rationalPoints.map ((GroupScheme.baseChange (baseMap F E)).map f) a * g ∈
      (N.baseChangeValued E).integralPoints) :
    ∃ m : ℕ, 0 < m ∧ a ^ m ∈ (M.baseChangeValued E).integralPoints := by
  let K := FixedBy.intermediateField F E (τ ^ n)
  have : FiniteDimensional F K := (periodicSubfield_finite τ n hf hn).1
  let := normedField F K
  let := valuativeRel F K
  have : IsNonarchimedeanLocalField K := isLocalField F K
  have : ValuativeExtension F K := ⟨algebraMap_vle_iff F K⟩
  have : ValuativeExtension K E := periodicValuativeExtension τ n hn hf hτ
  have hK (z : E) : (τ ^ n) z = z ↔ z ∈ Set.range (algebraMap K E) := by
    constructor
    · exact fun h => ⟨⟨z, h⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact x.property
  obtain ⟨b, rfl⟩ := (rationalConjugate_iterate_eq_iff F K E T τ n hK a).mp ha
  obtain ⟨k, rfl⟩ := (rationalConjugate_iterate_eq_iff F K E G τ n hK g).mp hg
  exact powerFromSubfield f M N K E b k h

end Tower

private lemma torsionOfPeriodic {T G : Type u} [Group T] [Group G]
    (r : T ≃* T) (s : G ≃* G) (V : Subgroup T) (U : Subgroup G) (t : T →* G)
    (hr : HasPeriodicRepresentatives r V) (hs : HasPeriodicRepresentatives s U)
    (h : ∀ n : ℕ, 0 < n → ∀ a g, IsPeriodicPt r n a → IsPeriodicPt s n g →
      g⁻¹ * t a * g ∈ U → ∃ k : ℕ, 0 < k ∧ a ^ k ∈ V)
    (P : Type v) [Group P] (κ : T →* P) (hk : Surjective κ) (hv : ∀ a ∈ V, κ a = 1)
    (X : Type w) [MulAction P X] (D : X → G ⧸ U) (hd : ∀ a m, D (κ a • m) = t a • D m)
    (m : X) (p : P) (hp : p • m = m) : IsOfFinOrder p := by
  obtain ⟨x, rfl⟩ := hk p
  obtain ⟨a, ha, i, hi, hai⟩ := hr x
  have hxa : κ x = κ a := by
    have he := hv _ ha
    rw [map_mul, map_inv, inv_mul_eq_one] at he
    exact he
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (D m)
  obtain ⟨g, hg, j, hj, hgj⟩ := hs y
  have hm := hy.symm.trans (QuotientGroup.eq.mpr hg)
  have he : (QuotientGroup.mk g : G ⧸ U) = QuotientGroup.mk (t a * g) := by
    have he := hd a m
    rw [← hxa, hp, hm] at he
    exact he
  have hint : g⁻¹ * t a * g ∈ U := by rw [mul_assoc]; exact QuotientGroup.eq.mp he
  obtain ⟨k, hk', hak⟩ := h (i * j) (Nat.mul_pos hi hj) a g
    (IsPeriodicPt.mul_const hai j) (IsPeriodicPt.const_mul hgj i) hint
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk', by rw [hxa, ← map_pow]; exact hv _ hak⟩

set_option maxHeartbeats 1800000 in
/-- Simultaneous periodic descent puts a stabilizing lift into a compact
subgroup over a local field, where a positive power lies in the model. -/
theorem cosetStabilizer : CosetStabilizerStatement.{u,v,w} := by
  intro F E _ _ _ _ _ _ _ _ e Fr hFr L σ he τ hτ T G _ _ _ _ f _ M N _ _ hM hN t U
  obtain ⟨hi, hf, h⟩ := periodicCosets.{u,u} F E e Fr hFr he τ hτ
  exact torsionOfPeriodic (rationalConjugate F E T τ) (rationalConjugate F E G τ)
    (M.baseChangeValued E).integralPoints U t (h T M hM).1 (h G N hN).1
    (powerOfPeriodic f M N E τ hi hf)

end Langlands.Ngo.Counting
