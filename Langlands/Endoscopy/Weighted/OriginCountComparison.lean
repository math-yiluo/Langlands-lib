import Langlands.Endoscopy.Weighted.IntegralOrigin

/-! # Base count comparison using integral translates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction Langlands.Ngo
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open LocalDuality GeometricLie RationalLie Representation SimultaneousTransfer StableOrbit
open GroupScheme.GaloisPointComparison LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie ENNReal
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 14000

variable {D : BasedDatum} {Γ Δ : Type*} [Group Γ] [Group Δ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Finite Δ] {π : UnramifiedQuotient F Δ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {X : ToralPoint D (SeparableClosure F)}
local notation "K" => SeparableClosure F
local notation "L" => inertiaFixedField F
local notation "BG" => GroupScheme.baseChange (baseMap F (L))

namespace LocalLieFamily
variable {τ : Δ →* D.datum.Aut} {C : LocalLevi π τ M} {U : LocalLieFamily C e}
  {b : RegularParameter π τ M} (A : U.OrdinaryChart b X) (h : U.Normalized)
  (N : C.ToralModel) (O : IntegralOrigin N.levi (U.y b))

theorem hasIntegralCoset_of_origin (O : IntegralOrigin N.levi (U.y b)) :
    (U.family.data b).HasIntegralCoset := by
  obtain ⟨m, hm⟩ := U.baseEndpoint_distinguished b
  let t := m * O.a⁻¹
  have he : t • (O.a • U.y b) = U.baseEndpoint b (U.distinguished b) := by
    rw [show t = m * O.a⁻¹ from rfl, mul_smul, inv_smul_smul, hm]
  refine ⟨U.distinguished b, rationalPoints.map C.i t, ?_⟩
  change (rationalPoints.map C.i t)⁻¹ • Lie.targetMapLinear C.i F
    (U.baseEndpoint b (U.distinguished b)) ∈ lattice C.B
  rw [← he, target_smul, inv_smul_smul]
  exact (N.mem_lattice_iff _).mp O.orbit.integral

namespace OrdinaryChart
local notation "jₐ" => O.embedding A.j

/-- The coinvariant indices defined by integral torus cocycles at a rational translate. -/
def originIndices : Set (Coinvariants (torusAction F K A.T)) :=
  (fun q : TorusH1 F K A.T => (A.d q).toAdd.val) ''
    {q | IntegralPositionClass (torusUnits jₐ N.levi) q}

theorem image_index_at : A.index '' U.baseSupport h b = A.originIndices N O := by
  unfold originIndices
  rw [← U.image_baseSupport_at h b N O A.j A.hj, Set.image_image]
  rfl

/-- The induced embedding of the centralizer at an endpoint gives the same
translation count for every supported class. -/
theorem baseCosetCount_at (c : LeviClasses (U.y b)) (hc : c ∈ U.baseSupport h b) :
    U.baseCosetCount h b c = TorusOrders.positionCount A.T A.hm.1 (torusUnits jₐ N.levi) := by
  obtain ⟨d, hd⟩ := U.origin_transport h b N O hc
  let R := U.stabilizerTorus b c
  have : IsClosedImmersion R.j.hom.hom.left := R.maximal.2.1
  have : IsAffine R.T.X.left := isAffine_of_isAffineHom R.j.hom.hom.left
  obtain ⟨a, ha⟩ := hd.exists_stabilizerIso jₐ (O.represents A.j A.hj) R.j R.centralizes
  let R' : U.StabilizerTorus b c :=
    ⟨A.T, a.hom ≫ R.j, IsMaximalTorus.iso_comp (T' := A.T) a R.maximal,
      SubgroupFunctor.IsRepresentedBy.iso_hom_comp a R.centralizes⟩
  let j₀ := rationalPoints.map ((BG).map jₐ)
  obtain ⟨x, hx⟩ := CosetRepresentatives.exists_image (TorusOrders.unramifiedTranslations A.T A.hm.1)
    (torusUnits jₐ N.levi) (torusFixedPositions A.T (torusUnits jₐ N.levi))
  refine U.baseCosetCount_eq_card_fixedPositions h b c N d R' (x := j₀ ∘ x) ?_
  refine CosetRepresentatives.saturate j₀ hx ?_ (O.orbit.fixed_iff jₐ (O.represents A.j A.hj)
    N.reductive (O.geometric (U.baseEndpoint_geometric b c)) hd)
  intro l
  let z := TorusOrders.representative A.T A.hm.1 l
  change MulAut.conj d (rationalExtend F (L) C.M (rationalPoints.map (a.hom ≫ R.j) z)) =
    j₀ (rationalExtend F (L) A.T.toGrp z)
  rw [GaloisPointComparison.rationalExtend_map, Functor.map_comp, ha,
    rationalPoints.map_comp_apply, rationalPoints_map_innerIso]
  let v := j₀ (rationalExtend F (L) A.T.toGrp z)
  change d * (d⁻¹ * v * (d⁻¹)⁻¹) * d⁻¹ = v
  group

theorem baseCount_at (χ : LeviClasses (U.y b) → ℂ) (hχ : ∀ c ∈ U.baseSupport h b, χ c = 1) :
    U.baseCount h.integral.pinning h.standard b χ = ((A.originIndices N O).ncard : ℂ) *
      ((TorusOrders.positionCount A.T A.hm.1 (torusUnits jₐ N.levi)).toReal : ℂ) := by
  classical
  let := (U.orbit b).finite
  let s := (U.baseSupport h b).toFinite
  rw [← A.image_index_at h N O, Set.ncard_image_of_injective _ (A.ordinary_index h.levi).1,
    U.baseCount_on h b χ s.toFinset (by simp), Set.ncard_eq_toFinset_card _ s,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hm := s.mem_toFinset.mp hc
  rw [hχ c hm, one_mul, A.baseCosetCount_at h N O c hm]

end OrdinaryChart
end LocalLieFamily

namespace RootInduction
variable (E : RootInduction ρ σ S M) (f : Δ →* Γ)
  {C : LocalLevi π (σ.comp f) M} {U : LocalLieFamily C e}
  {b : RegularParameter π (ρ.comp f) S}
  (B : InducedDatum (ρ.comp f) (S := S) ⟨S, Set.Subset.rfl⟩)
  {Y₀ : B.AtPlace π e} (A : U.OrdinaryChart (E.localImage f b) X)
  (H : Y₀.U.OrdinaryChart (B.restrict.map b) (X.comp B.restrict.e.toLinearMap))
local notation "R" => E.inducedChart f B A H

/-- The two sides can be moved independently to integral representatives.
Compare units after conjugating each of the two embeddings of the common torus. -/
theorem countTransfer_of_translates (h : U.Normalized) (he : InvariantFrame σ e)
    (hx : toralOrbit S X = b.val) {n : ℕ}
    (hs : LocalField.algebraicExtensionAddValuation F K (X.productOn S) = ((n : ℝ) : WithTop ℝ))
    (N : C.ToralModel) (P : Y₀.C.ToralModel) (a : rationalPoints C.M) (a' : rationalPoints Y₀.C.M)
    (ho : UnramifiedIntegralOrbit N.levi (a • U.y (E.localImage f b)))
    (ho' : UnramifiedIntegralOrbit P.levi (a' • Y₀.U.y (B.restrict.map b)))
    (hu : torusUnits (A.j ≫ (C.M.innerIso a).hom) N.levi =
      torusUnits ((R).j ≫ (Y₀.C.M.innerIso a').hom) P.levi) :
    E.CountTransfer f U h Y₀ b 0 := by
  let O : IntegralOrigin N.levi (U.y (E.localImage f b)) := ⟨a, ho⟩
  let O' : IntegralOrigin P.levi (Y₀.U.y (B.restrict.map b)) := ⟨a', ho'⟩
  change torusUnits (O.embedding A.j) N.levi = torusUnits (O'.embedding (R).j) P.levi at hu
  have hi : A.originIndices N O = (R).originIndices P O' := by
    unfold LocalLieFamily.OrdinaryChart.originIndices
    rw [hu]
    rfl
  have hχ : ∀ c ∈ U.baseSupport h (E.localImage f b), (E.local_character f U b).choose c = 1 := by
    intro c hc
    have hm := Set.mem_image_of_mem A.index hc
    rw [A.image_index_at h N O, hi, ← (R).image_index_at Y₀.normalized P O'] at hm
    obtain ⟨d, _, hd⟩ := hm
    exact E.local_character_of_inducedChart f B A H hx hd.symm
  refine ⟨(Y₀.stableCount_ne_zero_iff b ((he.twist E).along f) hx hs).mpr
    (LocalLieFamily.hasIntegralCoset_of_origin P O'), ?_⟩
  rw [pow_zero, one_mul, InducedDatum.AtPlace.stableCount,
    A.baseCount_at h N O _ hχ, (R).baseCount_at Y₀.normalized P O' _ (fun _ _ => rfl), hi, hu]
  rfl

end RootInduction
end Langlands.Endoscopy.Weighted
