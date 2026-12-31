import Langlands.Endoscopy.Weighted.TransportedStabilizer

/-! # A uniform torus count on the integral support -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open Nonstandard SimultaneousTransfer StableOrbit RationalLie GeometricLie
open GroupScheme.GaloisPointComparison LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie ENNReal
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000

variable {Λ I : Type*} [Group Λ]

/-- Pass representatives through a homomorphism when the target locus is the right
saturation of the source and the source units are the inverse image of the target units. -/
theorem CosetRepresentatives.saturate {H G : Type*} [Group H] [Group G]
    (j : H →* G) {t : Λ →* H} {u : Λ →* G} {K : Subgroup G} {s : Set H} {r : Set G}
    {x : I → H} (hx : CosetRepresentatives t (K.comap j) s x) (hu : ∀ l, u l = j (t l))
    (hr : ∀ g, g ∈ r ↔ ∃ a ∈ s, ∃ k ∈ K, g = j a * k) :
    CosetRepresentatives u K r (j ∘ x) := by
  refine ⟨fun i => (hr _).mpr ⟨x i, hx.mem i, 1, K.one_mem, (mul_one _).symm⟩, ?_, ?_⟩
  · intro g hg
    obtain ⟨a, ha, k, hk, rfl⟩ := (hr g).mp hg
    obtain ⟨i, l, b, hb, rfl⟩ := hx.cover a ha
    refine ⟨i, l, j b * k, K.mul_mem hb hk, ?_⟩
    rw [map_mul, map_mul, hu, Function.comp_apply, mul_assoc _ (j b)]
  · intro i m l k hk he
    rw [Function.comp_apply, Function.comp_apply, hu] at he
    refine hx.separate i m l ((t l * x i)⁻¹ * x m) ?_ (mul_inv_cancel_left _ _).symm
    rw [Subgroup.mem_comap, map_mul, map_inv, map_mul, he, inv_mul_cancel_left]
    exact hk

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "L" => inertiaFixedField F

namespace TorusOrders
variable (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
local notation "T₀" => baseChanged F (L) T.toGrp

/-- The image of the valuation section over the maximal unramified extension. -/
def unramifiedTranslations (hT : IsTorus T.toGrp) : Parameters T →* rationalPoints T₀ :=
  (rationalExtend F (L) T.toGrp).comp (representative T hT)

/-- The extended cardinal of torus positions fixed modulo `J`, up to valuation translations. -/
def positionCount (hT : IsTorus T.toGrp) (J : Subgroup (rationalPoints T₀)) : ℝ≥0∞ :=
  (ENat.card (DoubleCoset.mk (unramifiedTranslations T hT).range J '' torusFixedPositions T J) : ℝ≥0∞)

end TorusOrders

namespace LocalLieFamily
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (U : LocalLieFamily C e) (h : U.Normalized) (b : RegularParameter π ρ S)
    (c : LeviClasses (U.y b)) (A : C.ToralModel)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    (j : T.toGrp ⟶ C.M) (hj : (Lie.elementCentralizer C.M (U.y b).toMul).IsRepresentedBy j)
    (hT : IsTorus T.toGrp) (ho : UnramifiedIntegralOrbit A.levi (U.y b))

include ho in
theorem mem_baseSupport_iff_transport : c ∈ U.baseSupport h b ↔
    ∃ d, IntegralTransport A.levi (U.y b) (U.baseEndpoint b c) d := by
  constructor
  · intro hc
    obtain ⟨g, hg⟩ := (U.mem_baseSupport_iff h b c A.levi A.inclusion A.closed).mp hc
    exact ho.transport (U.baseEndpoint_geometric b c) hg
  · rintro ⟨d, hd⟩
    rw [U.mem_baseSupport_iff_fixedPositions h b c A d]
    refine ⟨1, ?_, fun σ => ?_⟩
    · rw [inv_one, one_smul, hd.action, extend_mem_unramifiedLattice_iff]
      exact ho.integral
    · rw [inv_one, one_mul, map_one, mul_one]
      exact hd.defect σ

include ho hj in
/-- A supported rational class has a count depending only on the torus and its units. -/
theorem baseCosetCount_eq_positionCount (hc : c ∈ U.baseSupport h b) :
    U.baseCosetCount h b c = TorusOrders.positionCount T hT (torusUnits j A.levi) := by
  obtain ⟨d, hd⟩ := (U.mem_baseSupport_iff_transport h b c A ho).mp hc
  let R := U.stabilizerTorus b c
  let j₀ := rationalPoints.map ((GroupScheme.baseChange (baseMap F (L))).map j)
  obtain ⟨x, hx⟩ := CosetRepresentatives.exists_image (TorusOrders.unramifiedTranslations T hT)
    (torusUnits j A.levi) (torusFixedPositions T (torusUnits j A.levi))
  refine U.baseCosetCount_eq_card_fixedPositions h b c A d (R.transported j hj hd)
    (x := j₀ ∘ x) ?_
  exact CosetRepresentatives.saturate j₀ hx (R.transported_translations j hj hd hT)
    (ho.fixed_iff j hj A.reductive (U.baseEndpoint_geometric b c) hd)

include ho hj in
/-- If a weight is one on the integral support, its count is the support cardinal
multiplied by the common torus count. -/
theorem baseCount_eq_positionCount (χ : LeviClasses (U.y b) → ℂ)
    (hχ : ∀ c ∈ U.baseSupport h b, χ c = 1) :
    U.baseCount h.integral.pinning h.standard b χ =
      (Nat.card (U.baseSupport h b) : ℂ) *
        ((TorusOrders.positionCount T hT (torusUnits j A.levi)).toReal : ℂ) := by
  classical
  let := (U.orbit b).finite
  let s := (U.baseSupport h b).toFinite
  rw [U.baseCount_on h b χ s.toFinset (by simp), Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card _ s]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hm := s.mem_toFinset.mp hc
  rw [hχ c hm, one_mul, U.baseCosetCount_eq_positionCount h b c A j hj hT ho hm]

end LocalLieFamily
end Langlands.Endoscopy.Weighted
