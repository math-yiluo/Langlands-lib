import Langlands.Endoscopy.TorusLLC.GeometricFactor
import Langlands.Endoscopy.TorusLLC.IdentityCharacter
import Langlands.Geometry.Building.CocharacterUniformizerEvaluation

/-! # Section products on the identity coordinate of an induced torus -/

noncomputable section

namespace Langlands.GroupExtensionPushout.Section

open scoped Classical

variable {W G A : Type} [Group W] [Group G] [CommGroup A]
    {q : W →* G} (s : Section q) (H : Subgroup W) (h : q.ker ≤ H)

include h in
lemma mem_subgroup_iff (g : G) : s g ∈ H ↔ g ∈ H.map q := by
  have e : s g ∈ H ↔ s g ∈ (H.map q).comap q := by rw [Subgroup.comap_map_eq_self h]
  rw [e, Subgroup.mem_comap, s.map_apply]

/-- Restrict a section to a subgroup containing the kernel. -/
def restrictSubgroup (h : q.ker ≤ H) : Section (q.subgroupMap H) where
  toFun g := ⟨s g.val, (s.mem_subgroup_iff H h _).mpr g.property⟩
  right_inv g := Subtype.ext (s.map_apply g.val)
  normalized := Subtype.ext s.normalized

/-- Include the kernel of the restricted quotient in the original kernel. -/
def restrictKernel (q : W →* G) (H : Subgroup W) : (q.subgroupMap H).ker →* q.ker where
  toFun n := ⟨n.val.val, congrArg Subtype.val (MonoidHom.mem_ker.mp n.property)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

include h in
theorem transfer_restrictKernel [Fintype G] (f : q.ker →* A) (w : H) :
    MonoidHom.transfer (f.comp (restrictKernel q H)) w =
      ∏ g : G, if s g ∈ H then f (s.factor g w.val) else 1 := by
  let t := s.restrictSubgroup H h
  rw [t.transfer_factor]
  simp_rw [s.mem_subgroup_iff H h]
  rw [← Finset.prod_filter, Finset.prod_subtype (p := fun g => g ∈ H.map q) _ (by simp)]
  rfl

end Langlands.GroupExtensionPushout.Section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality
open TorusPointsTensorGalois FiniteSplitting GroupExtensionPushout
open scoped CategoryTheory.MonObj Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2200

variable {F : Type} [Field F] [CharZero F]
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]
local notation "Ω" => AlgebraicClosure F
local notation "T" => inducedTorus E
local notation "U" => baseChanged F Ω T
local notation "ρ" => torusAction F Ω T

/-- The identity embedding coordinate of a geometric point on an induced torus. -/
def inducedCoordinate : Points F Ω T →* Ωˣ :=
  (rationalCharacterEval (identityCharacter E)).comp
    (GaloisPointComparison.baseChangeCoeffEquiv F Ω (T).toGrp).symm.toMonoidHom

lemma inducedCoordinate_extend (x : TorusPoints F T) :
    inducedCoordinate E (GaloisPoint.extend F Ω (T).toGrp x) =
      Units.map E.val.toMonoidHom (inducedPointsEquiv E x) := by
  obtain ⟨y, rfl⟩ := (GaloisPointComparison.rationalCoeffEquiv F (T).toGrp).surjective x
  rw [← GaloisPointComparison.baseChangeCoeffEquiv_rationalExtend]
  exact (congrArg (rationalCharacterEval (identityCharacter E))
    ((GaloisPointComparison.baseChangeCoeffEquiv F Ω (T).toGrp).symm_apply_apply
      (GaloisPointComparison.rationalExtend F Ω (T).toGrp y))).trans (identityCharacter_extend E y)

lemma inducedCoordinate_unitPoint (ν : cocharacterLattice U) (x : Ωˣ) :
    inducedCoordinate E (unitPoint F Ω T ν x) = x ^ latticePairing U (identityCharacter E) ν := by
  let y := (unitsPointEquiv Ω (Additive.ofMul x)).toMul ≫ (CommGroupScheme.groupHom ν).hom.hom
  change rationalCharacterEval (identityCharacter E)
    ((GaloisPointComparison.baseChangeCoeffEquiv F Ω (T).toGrp).symm
      (GaloisPointComparison.baseChangeCoeffEquiv F Ω (T).toGrp y)) = _
  rw [MulEquiv.symm_apply_apply]
  exact CocharacterUniformizer.rationalCharacterEval_cocharacterPoints Ω U (identityCharacter E) ν x

variable {W : Type} [Group W] [TopologicalSpace W] (πW : W →ₜ* Gal(AlgebraicClosure F/F))
local notation "H" => weilSubgroup πW E
local notation "ν₀" => identityCocharacter E

omit [CharZero F] [FiniteDimensional F E] in
private lemma fixes_iff (w : W) : (πW w).symm.toAlgHom.comp E.val = E.val ↔ w ∈ H := by
  change (πW w).symm.toAlgHom.comp E.val = E.val ↔ πW w ∈ E.fixingSubgroup
  rw [← Subgroup.inv_mem_iff, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x hx => DFunLike.congr_fun h ⟨x, hx⟩, fun h => AlgHom.ext fun x => h x x.property⟩

lemma inducedCoordinate_translate (w : W) (x : Ωˣ) :
    inducedCoordinate E (unitPoint F Ω T ((ρ) (πW w) ν₀) x) =
      if w ∈ H then x else 1 := by
  rw [inducedCoordinate_unitPoint, identityCharacter_pairing_conjugate, if_congr (fixes_iff E πW w)
    rfl rfl]
  split <;> simp

private lemma induced_conjugate (w : H) (a b : AnalyticDual ρ) :
    AnalyticDual.coordinates ρ (b * a * (πW w.val • b⁻¹)) ν₀ =
      AnalyticDual.coordinates ρ a ν₀ := by
  change AnalyticDual.coordinates ρ b ν₀ * AnalyticDual.coordinates ρ a ν₀ *
    (AnalyticDual.coordinates ρ b ((ρ) (πW w.val)⁻¹ ν₀))⁻¹ = _
  rw [identityCocharacter_fixed E (πW w.val)⁻¹ ((fixes_iff E πW w.val).mpr w.property)]
  exact mul_inv_cancel_comm _ _

variable (K : Type) [Field K] [Algebra F K] [Algebra K (AlgebraicClosure F)]
    [IsScalarTower F K (AlgebraicClosure F)] [FiniteDimensional F K]
    (hs : IsSplitTorus (baseChanged F K (inducedTorus E)).toGrp)
    {q : W →* Gal(K/F)}
    (hq : ∀ (w : W) (x : K), πW w (algebraMap K (AlgebraicClosure F) x) =
      algebraMap K (AlgebraicClosure F) (q w x))
    (s : Section q) (r : q.ker →* Kˣ)

include hq in
theorem matches_induced_transfer (h : q.ker ≤ H)
    {z : ordinaryCocycles ρ πW} {χ : TorusPoints F T →* ℂˣ}
    (hz : Matches F K T hs πW s r z χ) (w : H) (u : Eˣ)
    (ht : MonoidHom.transfer ((geometricUnits F K r).comp (Section.restrictKernel q H)) w =
      Units.map E.val.toMonoidHom u) :
    χ ((inducedPointsEquiv E).symm u) =
      AnalyticDual.character ρ (z.val w.val) (Multiplicative.ofAdd ν₀) := by
  let := (inducedTorus_isTorus E).isConnectedReductive_of_fieldSplitting.isAffineHom
  let := isAffine_of_isAffineHom (T).toGrp.X.hom
  let i := (Units.map E.val.toMonoidHom).comp (inducedPointsEquiv E).toMonoidHom
  have hi : Function.Injective i := (Units.map_injective (f := E.val.toMonoidHom)
    E.val.injective).comp (inducedPointsEquiv E).injective
  obtain ⟨ψ, hψ⟩ := Topology.exists_complex_character_extension i hi χ
  let φ := ψ.comp (inducedCoordinate E)
  have hx (x) : χ x = φ (GaloisPoint.extend F Ω (T).toGrp x) := by
    rw [show φ = ψ.comp (inducedCoordinate E) from rfl, MonoidHom.comp_apply,
      inducedCoordinate_extend]
    exact (DFunLike.congr_fun hψ x).symm
  obtain ⟨b, hb⟩ := (Matches.geometric_iff F K T hs πW s r hz φ).mp hx
  change χ _ = AnalyticDual.coordinates ρ (z.val w.val) ν₀
  rw [← induced_conjugate E πW w _ b, ← hb, geometricFactor_apply F K T hs πW hq s r φ]
  rw [hx, show φ = ψ.comp (inducedCoordinate E) from rfl,
    MonoidHom.comp_apply, inducedCoordinate_extend, MulEquiv.apply_symm_apply, ← ht,
    s.transfer_restrictKernel H h, map_prod]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [MonoidHom.comp_apply, inducedCoordinate_translate]

end Langlands.Endoscopy.TorusLLC
