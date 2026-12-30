import Langlands.Endoscopy.Weighted.FacetPairedRootPoint
import Langlands.Endoscopy.Weighted.FacetPairedInclusion

/-! # Normalizer comparison for paired geometric transporters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalSplitCell LocalGalois.Separable IsLocalRing Chart.Restricts
open scoped CategoryTheory.MonObj GeometricLie RationalLie Langlands.GroupScheme.Lie.FieldLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R W : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {w : Words W} {N : ℕ}
  {C : Chart R P} {Z : SplitChart R k}

local notation "K" => SeparableClosure F
local notation "Ω" => AlgebraicClosure k
local notation "O" => sepClosureIntegers F
local notation "ι" => algebraMap O K
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
attribute [local instance] originAffineExtension Facet.affineBaseChange

private local instance : IsAffineHom (Ga K).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of K) 1

/-- The negative parameter of a normalized reflection is integral since its
bracket constant is a unit. -/
private theorem lift_negativeParameter (B : TameFrame A) {n : ℤ} (hn : (n : Ω) ≠ 0) :
    ∃ t : O, ι t = -((n : K)⁻¹) ∧ B.integerResidue t = -((n : Ω)⁻¹) := by
  have hu : IsUnit (n : O) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    intro he
    apply hn
    rw [← map_intCast B.integerResidue]
    change B.extensionIntegersResidue (residue O (n : O)) = 0
    rw [he, map_zero]
  obtain ⟨u, hu⟩ := hu
  refine ⟨-(u⁻¹ : Oˣ).val, ?_, ?_⟩
  · rw [map_neg, ← map_intCast (ι) n, ← hu]
    exact congrArg Neg.neg (eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one]))
  · rw [map_neg, ← map_intCast B.integerResidue n, ← hu]
    exact congrArg Neg.neg (eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one]))

omit [Finite k] in
/-- The toral coroot in the split chart is nonzero in the allowed characteristics. -/
private theorem split_coroot_ne (Z : SplitChart R k) (a : R) (h₂ : (2 : Ω) ≠ 0) :
    Z.expand (toralCoroot Ω a, 0) ≠ 0 := by
  intro h0
  have e := congrArg Prod.fst (Z.expand.injective (h0.trans (map_zero Z.expand).symm))
  have e' := LinearMap.congr_fun e (D.datum.root a)
  rw [toralCoroot_apply, RootPairing.root_coroot_two] at e'
  apply h₂
  exact_mod_cast e'

namespace SplitChart.RootParameters

variable (p : Z.RootParameters)

/-- The point of a normalized split root group. -/
def atRoot (a : R) (t : Ω) : GeometricLie.Points Ω Z.G :=
  Lie.affineBaseChangeEquiv k Ω Z.G Ω (simpleRootPoint (p.y a) (t * p.z a))

/-- With a fixed opposite index and split bracket coefficient the residual
reflection word is independent of the generic field. -/
def reflectionPoint (b : R → R) (q : R → Ω) (a : R) : GeometricLie.Points Ω Z.G :=
  p.atRoot a 1 * p.atRoot (b a) (-(q a)⁻¹) * p.atRoot a 1

end SplitChart.RootParameters

namespace OriginMatrices

variable (T : OriginMatrices C Z) {U : C.OriginModel Z}
  (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
  (hC : C.NormalizedBy w) (hZ : Z.NormalizedBy w) (hu : T.LiftsPoints U)
  (p : Z.RootParameters)

include hp hr hC hZ hu in
private theorem lift_included_root {S : Set D.I} {M : Chart S P} {h : S ⊆ R} {j : M.G ⟶ C.G}
    (hj : C.Restricts M h j) (a : S) {x : Ga K ⟶ (BC).obj M.G} {v : K}
    (hx : VectorGroup.IsTorusEquivariant M.p.toSplitPinning.inclusion x (M.L.weight (D.datum.root a)))
    (he : v • Lie.targetMapLinear x K (gaEpsilon K) = M.raw a) (t : O) :
    ∃ d, U.genericSection d = M.pinningToChart (simpleRootPoint x (ι t * v)) ≫ j.hom.hom ∧
      U.reduce d = p.atRoot (Set.inclusion h a) (B.integerResidue t) := by
  have hraw : v • Lie.targetMapLinear (x ≫ pinMap C M j) K (gaEpsilon K) =
      C.raw (Set.inclusion h a) := by
    rw [Lie.targetMapLinear_comp, LinearMap.comp_apply, ← map_smul, he, hj.pinMap_raw]
  obtain ⟨d, hd, hd'⟩ := T.lift_root_point hp hr hC hZ hu p (Set.inclusion h a)
    (hj.pinMap_equivariant hx) hraw t
  refine ⟨d, ?_, hd'⟩
  rw [hd, simpleRootPoint, Grp.comp_hom_hom, ← Category.assoc, pinMap_point]; rfl

include hp hr hC hZ hu in
theorem lifts_scaled (b : R → R) (q : R → Ω)
    (hb : ∀ a, D.datum.root (b a) = -D.datum.root a)
    (hq : ∀ a, ⁅Z.root a, Z.root (b a)⁆ = q a • Z.expand (toralCoroot Ω a, 0)) :
    U.LiftsScaled (p.reflectionPoint b q) := by
  intro S M h j hj a n hn
  obtain ⟨x, y, v, hx, hy, hrel, ht, rfl⟩ := hn
  let A₀ := Set.inclusion h a
  let c := M.oppositeIndex a
  have hc : Set.inclusion h c = b A₀ := by
    apply Subtype.ext
    apply D.datum.root.injective
    exact (M.root_oppositeIndex a).trans (hb A₀).symm
  obtain ⟨m, hm, hm', hbr, hbr'⟩ := exists_bracket_normalized_opposite hp hr hC hZ (hb A₀)
  have em : (m : Ω) = q A₀ := by
    apply smul_left_injective Ω (split_coroot_ne Z A₀ (two_ne_zero_bar hp hr A₀))
    dsimp only
    rw [Int.cast_smul_eq_zsmul, ← hbr', hq]
  have hbrM : ⁅M.root a, M.root c⁆ = m • M.expand (toralCoroot K a, 0) := by
    apply hj.lie_root
    rw [hc, map_zsmul, hj.map_toral]
    exact hbr
  have hneg := M.opposite_tangent a (two_ne_zero_sep A hp hr a) hm hbrM hy hrel ht
  have hpos : VectorGroup.IsTorusEquivariant M.p.toSplitPinning.inclusion x
      (M.L.weight (D.datum.root a)) := by
    rwa [← M.L.root, Equiv.apply_symm_apply] at hx
  have hy' : VectorGroup.IsTorusEquivariant M.p.toSplitPinning.inclusion y
      (M.L.weight (D.datum.root c)) := by
    rw [show D.datum.root c = _ from M.root_oppositeIndex a, map_neg]
    rwa [← M.L.root, Equiv.apply_symm_apply] at hy
  have ht' : ((m : K) * (v⁻¹).val) • Lie.targetMapLinear y K (gaEpsilon K) = M.raw c := by
    rw [mul_smul, hneg, smul_inv_smul₀ hm]
  obtain ⟨t, et, et'⟩ := lift_negativeParameter B hm'
  obtain ⟨d, ed, ed'⟩ := T.lift_included_root hp hr hC hZ hu p hj a hpos ht 1
  obtain ⟨e, ee, ee'⟩ := T.lift_included_root hp hr hC hZ hu p hj c hy' ht' t
  rw [map_one, one_mul] at ed
  rw [map_one] at ed'
  rw [et, neg_mul, inv_mul_cancel_left₀ hm] at ee
  rw [hc, et', em] at ee'
  refine ⟨d * e * d, ?_, ?_⟩
  · simp only [map_mul, ed, ee, MonObj.mul_comp]
  · simp only [map_mul, ed', ee', SplitChart.RootParameters.reflectionPoint, A₀]

end OriginMatrices

variable {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
  {E : Chart R Q}
local notation "K'" => SeparableClosure L

/-- Choose origin models such that any matched left and right torus corrections
of the two transporter coboundaries give the same reduction whenever the first
corrected coboundary is integral. -/
theorem pairedNormalizer (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy w) (hE : E.NormalizedBy w) (hZ : Z.NormalizedBy w) :
    ∃ (U : C.OriginModel Z) (V : E.OriginModel Z),
    ∀ {S : Set D.I} {M : Chart S P} {M' : Chart S Q} {h : S ⊆ R} {i : M.G ⟶ C.G} {j : M'.G ⟶ E.G},
      C.Restricts M h i → E.Restricts M' h j →
    ∀ {g : GeometricLie.Points K M.G} {g' : GeometricLie.Points K' M'.G},
      M.PairedTransporters M' g g' →
    ∀ {τ : TameOperator k} {σ : Gal(K/F)} {σ' : Gal(K'/L)},
      τ.RealizedBy B σ → τ.RealizedBy B' σ' →
    ∀ {J J' T T'}, C.MatchedTorus E J J' → C.MatchedTorus E T T' →
    ∀ {d : U.model.integralSections},
      (sectionsEquiv C.G).symm (U.model.integralPointMap d) =
        C.point J * ((g ≫ i.hom.hom)⁻¹ * (σ • (g ≫ i.hom.hom))) * C.point T →
      ∃ d' : V.model.integralSections, (sectionsEquiv E.G).symm (V.model.integralPointMap d') =
        E.point J' * ((g' ≫ j.hom.hom)⁻¹ * (σ' • (g' ≫ j.hom.hom))) * E.point T' ∧
        V.reduce d' = U.reduce d := by
  obtain ⟨T⟩ := OriginMatrices.nonempty C Z
  obtain ⟨T'⟩ := OriginMatrices.nonempty E Z
  obtain ⟨p⟩ := T.split_parameters
  obtain ⟨U, hu, hU⟩ := T.exists_paired_origin hp hr hC hZ
  obtain ⟨V, -, hV⟩ := T'.exists_paired_origin hp hr hE hZ
  have hq (a : R) : ∃ q : Ω, ⁅Z.root a, Z.root (C.oppositeIndex a)⁆ =
      q • Z.expand (toralCoroot Ω a, 0) := by
    obtain ⟨n, -, -, -, e⟩ := exists_bracket_normalized_opposite hp hr hC hZ (C.root_oppositeIndex a)
    exact ⟨n, by rwa [Int.cast_smul_eq_zsmul]⟩
  choose q hq using hq
  have h₁ : U.LiftsScaled (p.reflectionPoint C.oppositeIndex q) :=
    T.lifts_scaled hp hr hC hZ hU p C.oppositeIndex q C.root_oppositeIndex hq
  have h₂ : V.LiftsScaled (p.reflectionPoint C.oppositeIndex q) :=
    T'.lifts_scaled hp hr hE hZ hV p C.oppositeIndex q C.root_oppositeIndex hq
  refine ⟨U, V, ?_⟩
  intro S M M' h i j hi hj g g' hg τ σ σ' hσ hσ' J J' T T' hJ hT d hd
  exact Chart.OriginModel.partner_coboundary h₁ h₂ hi hj hu hg hσ hσ' hJ hT (d := d) hd

end Langlands.Endoscopy.Weighted.Facet
