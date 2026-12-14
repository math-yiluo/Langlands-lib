import Langlands.Covering.KazhdanPatterson.KPDiscreteSphericalLineStatement
import Langlands.Covering.KazhdanPatterson.KPSphericalPositiveTransfer
import Langlands.Covering.KazhdanPatterson.KPTemperedScalarExtension
import Langlands.Covering.KazhdanPatterson.KPRankTwoUnramifiedPlaceEquivariance
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceSphericalData
import Langlands.Representation.Compact.CharZeroAverage
import Langlands.Representation.OrbitSpan
import Langlands.Representation.Smooth.Schur.Proof

noncomputable section

namespace Langlands.KazhdanPatterson

open Compact.CharZero

section Compression

variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hs : IsSmooth π)
  (χ : Subgroup.center G →* ℂˣ)
  (hz : ∀ (z : Subgroup.center G) (x : V), π ((Subgroup.center G).subtype z) x = (χ z : ℂ) • x)

local notation "Z" => Subgroup.subtype (Subgroup.center G)
local notation "W" => fixedVectors π K.toSubgroup
local notation "P" => fixedProjection π hs K hK
local notation "Q" => G ⧸ (K.toSubgroup ⊔ MonoidHom.range Z)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem central_comm (z : Subgroup.center G) (g : G) : Commute (Z z) g :=
  (Subgroup.mem_center_iff.mp z.property g).symm

private def compression (g : G) : Module.End ℂ W :=
  (P).comp ((π g).comp (W).subtype)

local notation "T" => compression π K hK hs

include hz in
omit [IsTopologicalGroup G] in
private theorem matrix_spherical (l : Module.Dual ℂ V) (w : W) :
    IsRightSpherical K.toSubgroup Z χ (fun g => l (π g w.val)) := by
  constructor
  · intro g k hk
    have he : π k w.val = w.val := w.property ⟨k, hk⟩
    dsimp only
    rw [map_mul, Module.End.mul_apply, he]
  · intro z g
    dsimp only
    rw [map_mul, Module.End.mul_apply, hz, map_smul, smul_eq_mul]

include hz in
/- The only double cosets needed are those with nonzero compression. -/
private theorem coset_admissible (g : G) (hg : T g ≠ 0) :
    ∃ φ, IsSphericalCosetFunction K.toSubgroup Z χ g 1 φ := by
  apply sphericalCosetFunction_exists K.toSubgroup χ central_comm
  intro p hp q hq z he
  obtain ⟨w, hw⟩ : ∃ w, T g w ≠ 0 := by
    by_contra! h
    exact hg (LinearMap.ext h)
  have he' : p * g = g * (Z z * q) := by rw [← he, mul_assoc g⁻¹, mul_inv_cancel_left]
  have hq' : π q w.val = w.val := w.property ⟨q, hq⟩
  have h : (χ z : ℂ) • T g w = (1 : ℂ) • T g w := by
    change (χ z : ℂ) • P (π g w.val) = (1 : ℂ) • P (π g w.val)
    have hwq : π (Z z) w.val = π (Z z * q) w.val := by rw [map_mul, Module.End.mul_apply, hq']
    rw [one_smul, ← map_smul, ← map_smul, ← hz z, hwq,
      ← Module.End.mul_apply, ← map_mul, ← he',
      map_mul, Module.End.mul_apply]
    exact fixedProjection_apply_rho π hs K hK ⟨p, hp⟩ _
  exact Units.ext (smul_left_injective ℂ hw h)

include hz in
/- The scalar is the number of supporting cosets modulo the level and the center. -/
private theorem compressed_action (g : G) {φ : G → ℂ}
    (hc : IsSphericalCosetFunction K.toSubgroup Z χ g 1 φ) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ (w : W) (l : Module.Dual ℂ V),
      sphericalHeckeAction K.toSubgroup Z φ (fun y => l (π y w.val)) 1 = a * l (T g w).val := by
  classical
  have hφ := hc.isSphericalHeckeFunction K.toSubgroup χ central_comm
  let S := (finite_support_on_quotient K.toSubgroup hK K.isOpen hφ).toFinset
  have hS (x : Q) : x ∈ S ↔ φ x.out ≠ 0 := Set.Finite.mem_toFinset _
  have hne : S.Nonempty := by
    let x := (QuotientGroup.mk g : Q)
    refine ⟨x, (hS x).2 fun he => ?_⟩
    have h := sphericalSummand_eq_of_mk_eq K.toSubgroup central_comm hφ
      (hφ.inv_isRightSpherical K.toSubgroup central_comm) (g⁻¹ * g⁻¹)
      (show (QuotientGroup.mk x.out : Q) = QuotientGroup.mk g from QuotientGroup.out_eq' x)
    simp only [he, zero_mul, inv_mul_cancel_right, inv_inv, sphericalCosetFunction_self
      K.toSubgroup χ hc, one_mul, zero_ne_one] at h
  refine ⟨S.card, by exact_mod_cast hne.card_pos.ne', fun w l => ?_⟩
  let u := ∑ x ∈ S, φ x.out • π x.out w.val
  have hu (m : Module.Dual ℂ V) (b : G) :
      sphericalHeckeAction K.toSubgroup Z φ (fun y => m (π y w.val)) b = m (π b u) := by
    unfold sphericalHeckeAction
    rw [finsum_eq_sum_of_support_subset _ (s := S) (fun x hx => (hS x).2 (left_ne_zero_of_mul hx))]
    simp only [u, map_sum, map_smul, smul_eq_mul, map_mul, Module.End.mul_apply]
  have huK : u ∈ W := by
    intro k
    change π k.val u = u
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro m
    have h := (sphericalHeckeAction_isRightSpherical K.toSubgroup central_comm hφ
      (matrix_spherical π K χ hz m w)).1 1 k.val k.property
    rw [one_mul, hu, hu, map_one, Module.End.one_apply] at h
    rw [map_sub, h, sub_self]
  have hPu : P u = (S.card : ℂ) • T g w := by
    unfold u
    rw [map_sum, Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨p, hp, q, hq, z, he⟩ :=
      show ∃ p ∈ K.toSubgroup, ∃ q ∈ K.toSubgroup, ∃ z, x.out = p * g * Z z * q from
        of_not_not (fun h => (hS x).1 hx (hc.2 _ h))
    have hq' : π q w.val = w.val := w.property ⟨q, hq⟩
    rw [he, hc.1 p hp q hq z, one_mul, map_mul, Module.End.mul_apply, hq',
      map_mul, Module.End.mul_apply, hz, map_smul (π (p * g)), smul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul,
      map_mul, Module.End.mul_apply]
    exact fixedProjection_apply_rho π hs K hK ⟨p, hp⟩ _
  have huu : (P u).val = u := averageMap_id π hs K hK u huK
  rw [hu, map_one, Module.End.one_apply, ← huu, hPu, Submodule.coe_smul_of_tower,
    map_smul, smul_eq_mul]

include hz in
private theorem matrix_action (g : G) (hg : T g ≠ 0) :
    ∃ (φ : G → ℂ) (a : ℂ), IsSphericalHeckeFunction K.toSubgroup Z χ φ ∧ a ≠ 0 ∧
      ∀ (w : W) (l : Module.Dual ℂ V),
        sphericalHeckeAction K.toSubgroup Z φ (fun y => l (π y w.val)) =
          fun b => a * l (π b (T g w).val) := by
  obtain ⟨φ, hc⟩ := coset_admissible π K hK hs χ hz g hg
  obtain ⟨a, ha, he⟩ := compressed_action π K hK hs χ hz g hc
  refine ⟨φ, a, hc.isSphericalHeckeFunction K.toSubgroup χ central_comm, ha, fun w l => ?_⟩
  funext b
  simpa only [sphericalHeckeAction, one_mul, LinearMap.comp_apply, map_mul,
    Module.End.mul_apply] using he w (l.comp (π b))

include hz in
private theorem compression_commute (hcomm : ∀ φ, IsSphericalHeckeFunction K.toSubgroup Z χ φ →
    ∀ ψ, IsSphericalHeckeFunction K.toSubgroup Z χ ψ →
      sphericalConvolution K.toSubgroup Z φ ψ = sphericalConvolution K.toSubgroup Z ψ φ)
    (g h : G) (w : W) : T g (T h w) = T h (T g w) := by
  by_cases hg : T g = 0
  · simp [hg]
  by_cases hh : T h = 0
  · simp [hh]
  obtain ⟨φ, a, hφ, ha, hga⟩ := matrix_action π K hK hs χ hz g hg
  obtain ⟨ψ, b, hψ, hb, hhb⟩ := matrix_action π K hK hs χ hz h hh
  apply Subtype.ext
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  rw [map_sub, sub_eq_zero]
  have hsph := matrix_spherical π K χ hz l w
  have he := sphericalHeckeAction_convolution K.toSubgroup central_comm hK K.isOpen hφ hψ hsph 1
  rw [hcomm φ hφ ψ hψ, sphericalHeckeAction_convolution K.toSubgroup central_comm hK K.isOpen
    hψ hφ hsph, hga w l, hhb w l] at he
  have scale (c : ℂ) (f t : G → ℂ) :
      sphericalHeckeAction K.toSubgroup Z f (fun x => c * t x) 1 =
        c * sphericalHeckeAction K.toSubgroup Z f t 1 := by
    unfold sphericalHeckeAction
    rw [mul_finsum]
    exact finsum_congr fun _ => mul_left_comm _ _ _
  rw [scale a ψ (fun y => l (π y (T g w).val)), scale b φ (fun y => l (π y (T h w).val)),
    hhb, hga] at he
  simp only [map_one, Module.End.one_apply] at he
  rw [mul_left_comm b] at he
  exact mul_left_cancel₀ hb (mul_left_cancel₀ ha he.symm)

private theorem compression_spans (hi : π.IsIrreducible) (w : W) (hw : w ≠ 0)
    (S : Submodule ℂ W) (hS : ∀ g, T g w ∈ S) (v : W) : v ∈ S := by
  have hw' : w.val ≠ 0 := fun h => hw (Subtype.ext h)
  have hle : Submodule.span ℂ (Set.range fun g => π g w.val) ≤ S.comap P := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact hS g
  rw [span_range_orbit_eq_top hi hw'] at hle
  have hv : P v.val ∈ S := hle Submodule.mem_top
  rwa [fixedProjection_fixed] at hv

include hz hK hs in
private theorem fixed_line (hi : π.IsIrreducible) [FiniteDimensional ℂ W] [Nontrivial W]
    (hcomm : ∀ φ, IsSphericalHeckeFunction K.toSubgroup Z χ φ →
    ∀ ψ, IsSphericalHeckeFunction K.toSubgroup Z χ ψ →
      sphericalConvolution K.toSubgroup Z φ ψ = sphericalConvolution K.toSubgroup Z ψ φ) :
    Module.finrank ℂ W = 1 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  rw [finrank_eq_one_iff_of_nonzero' w hw]
  intro v
  apply Submodule.mem_span_singleton.mp
  apply compression_spans π K hK hs hi w hw
  intro g
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T g)
  obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
  have hu' := (Module.End.hasEigenvector_iff.mp hu).2
  have h : w ∈ Module.End.eigenspace (T g) c := by
    apply compression_spans π K hK hs hi u hu'
    intro b
    rw [Module.End.mem_eigenspace_iff, compression_commute π K hK hs χ hz hcomm,
      hu.apply_eq_smul, map_smul]
  exact Submodule.mem_span_singleton.mpr ⟨c, (Module.End.mem_eigenspace_iff.mp h).symm⟩

end Compression

open NormalizedTwoCocycle.Extension (projection inl)
open GeneralLinear.Iwasawa (diagonalUnits)
attribute [local instance] trivialCoefficientAction

section Local

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ} [NeZero n]
  (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (hζ : (primitiveRoots n F).Nonempty) (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hσ : ∀ a b : Fin (m + 1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)

include hD hn1 hA hH hσ in
set_option maxHeartbeats 800000 in
private theorem normalized_line (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ σ.Extension V)
    (hi : π.IsIrreducible) (ha : letI := D.topology; IsAdmissible π)
    (hg : ∀ a x, π (inl σ a) x = (ε.val a : ℂ) • x) :
    Module.finrank ℂ (fixedVectors π D.lift.range) ≤ 1 := by
  let := D.topology
  have := D.isTopologicalGroup
  by_cases hnz : fixedVectors π D.lift.range = ⊥
  · rw [hnz]
    simp
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnz
  obtain ⟨ω, ⟨_, hω⟩, _⟩ := admissibleSchur_centralCharacter π ha hi
  have hε (a : rootsOfUnity n F) : ω ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a := by
    apply Units.ext
    apply smul_left_injective ℂ hx0
    exact (hω _ x).symm.trans (hg a x)
  have hunr (z : Subgroup.center σ.Extension) (hz : z.val ∈ D.lift.range) : ω z = 1 := by
    apply Units.ext
    apply smul_left_injective ℂ hx0
    exact (hω z x).symm.trans ((hx ⟨z.val, hz⟩).trans (one_smul ℂ x).symm)
  have hcomm := (kpSphericalPositiveTransfer hD hζ hn1 hA H c hH hσ ε ω
    (kpScalarPowerCharacter σ hA hσ ω) hε hunr (fun _ => rfl)).2.2.2.1
  let U : OpenSubgroup σ.Extension := ⟨D.lift.range, hD.compact_open.2⟩
  have : FiniteDimensional ℂ (fixedVectors π U.toSubgroup) := ha.2 U
  have : Nontrivial (fixedVectors π U.toSubgroup) := Submodule.nontrivial_iff_ne_bot.mpr hnz
  exact (fixed_line π U hD.compact_open.1 ha.1 ω hω hi hcomm).le

include hD hn1 hA hH hσ in
set_option maxHeartbeats 900000 in
/- Compare the two presentations before specializing to a completion. -/
private theorem transported_line
    (τ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
    (heq : ∀ g h, τ (g, h) = σ (g, h))
    (D' : LocalSplitData (projection τ))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ τ.Extension V)
    (hi : π.IsIrreducible) (ha : letI := D'.topology; IsAdmissible π)
    (hg : ∀ a x, π (inl τ a) x = (ε.val a : ℂ) • x) :
    let e : τ.Extension ≃* σ.Extension :=
      NormalizedTwoCocycle.MapData.equivOfEquivs (MulEquiv.refl _) (MulEquiv.refl _)
        { cochain := fun _ => 1
          equivariant := fun _ _ => rfl
          compatible := fun g h => by simp [heq g h] }
    Module.finrank ℂ (fixedVectors π (D.lift.range.map e.symm.toMonoidHom)) ≤ 1 := by
  intro e
  have hτσ : τ = σ := by
    have h : τ.toFun = σ.toFun := funext fun p => heq p.1 p.2
    cases τ
    cases σ
    congr
  subst τ
  have he : e = MulEquiv.refl _ := by
    apply MulEquiv.ext
    intro x
    exact NormalizedTwoCocycle.Extension.ext (mul_one x.left) rfl
  have ht := LocalSplitData.topology_eq_of_powerMapOpenAtOne
    (localFieldPowerMapOpenAtOne_generalLinear n hn (m + 1))
    σ.ker_projection_le_center (σ.ker_projection_pow n hA) D' D
  rw [ht] at ha
  rw [he]
  change Module.finrank ℂ (fixedVectors π (D.lift.range.map (MonoidHom.id _))) ≤ 1
  rw [Subgroup.map_id]
  exact normalized_line σ D hn hD hζ hn1 hA H c hH hσ ε π hi ha hg

end Local

open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

private theorem line_of_level_eq {G B C V : Type} [Group G] [Group B] [Group C]
    [AddCommGroup V] [Module ℂ V] (f : G ≃* B) (t : C ≃* B)
    (L : Subgroup G) (M : Subgroup B) (h : M = L.map f.toMonoidHom)
    (π : Representation ℂ C V)
    (hπ : Module.finrank ℂ (fixedVectors π (M.map t.symm.toMonoidHom)) ≤ 1) :
    Module.finrank ℂ (fixedVectors π (L.map (f.trans t.symm).toMonoidHom)) ≤ 1 := by
  rw [h, Subgroup.map_map] at hπ
  exact hπ

set_option maxHeartbeats 1600000 in
private theorem finite_line
    (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r' : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup (r' + 1) (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r' + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (v : HeightOneSpectrum (𝓞 K)) (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (D₀ : LocalSplitData (projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)))
    (hD₀ : IsKPNormalizedIntegralSplitData _ D₀ (kpFinitePlace_natCast_ne_zero (n := n) v))
    (D : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c hc ρ)))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion))
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (π : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c hc ρ).Extension U)
    (hi : π.IsIrreducible) (ha : letI := D.topology; IsAdmissible π)
    (hg : ∀ a x, π (inl _ a) x = (ε.val a : ℂ) • x) :
    Module.finrank ℂ (fixedVectors π (D₀.lift.range.map
      (kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ).symm.toMonoidHom)) ≤ 1 := by
  let σ := WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ
  exact transported_line σ D₀ (kpFinitePlace_natCast_ne_zero (n := n) v) hD₀
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv)
    (kpFinitePlace_rootsOfUnity_pow (n := n) v)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c (Or.inr rfl)
    (kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v)
    (kpFinitePlaceTwistedCocycle hζ v c hc ρ) (kpFinitePlaceTwistedCocycle_apply hζ v c hc ρ)
    D ε π hi ha hg

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
/-- At every tame finite place the genuine irreducible admissible component
has at most one independent vector fixed by the transported lifted level. -/
theorem kpDiscreteSphericalLine : KPDiscreteSphericalLineStatement := by
  intro K _ _ n _ hζ m c hc ρ J hJ s hs hcoeff v hv A e L D ε U _ _ π hi ha hg
  let D₀ := WeilHilbertSymbol.kpFinitePlaceIntegralSplitData hζ v c hc ρ hJ s hs hv
  let f := WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
  let t := kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ
  refine line_of_level_eq f t (A.liftedLevel (.inl v)) D₀.lift.range
    (WeilHilbertSymbol.kpFinitePlaceIntegralSplitData_lift_range hζ v c hc ρ hJ s hs hv) π ?_
  exact finite_line K n hζ m c hc ρ hcoeff v hv D₀
    (WeilHilbertSymbol.isKPNormalizedIntegralSplitData_kpFinitePlaceIntegralSplitData
      hζ v c hc ρ hJ s hs hv) D ε π hi ha hg

end Langlands.KazhdanPatterson
