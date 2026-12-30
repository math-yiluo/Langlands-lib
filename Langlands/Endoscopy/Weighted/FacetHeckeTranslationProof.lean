import Langlands.Endoscopy.Weighted.FacetHeckeTranslation
import Langlands.Endoscopy.Weighted.FacetHeckeLiftHeight
import Langlands.Endoscopy.Weighted.FacetApartmentTranslation
import Langlands.Endoscopy.Weighted.FacetApartmentDescent
import Langlands.Endoscopy.Weighted.FacetApartmentParabolic
import Langlands.Endoscopy.Weighted.FacetChamberHeights
import Langlands.Endoscopy.Weighted.FacetSpecialTameProof
import Langlands.Endoscopy.Weighted.FacetModelPieces
import Langlands.GroupScheme.Dynamic.UnipotentFixedConjugate
import Langlands.GroupScheme.Rational.BoundedConjugation
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.BruhatTits.RationalPoints.BoundedSetOperations
import Langlands.GroupScheme.IntegralModel.LocalCompactPoints

/-! # Computing the parabolic height of a translation

Conjugating a translation by values of an apartment cocharacter keeps it in a
single coset of the base fixer. Boundedness then gives membership in the Levi.
A multiple of the displacement is realized by a cocharacter, so comparison
at the base position determines the Levi height.
-/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open ClassFieldTheory.Local
open scoped CategoryTheory.MonObj ValuativeRel

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))
local notation "gmUnit" => Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))

namespace ApartmentTranslation

/-- Boundedness of the whole conjugation orbit suffices to detect membership
in the dynamic centralizer on rational points. -/
private theorem centralizes {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (ν : (GmF).toGrp ⟶ G) (d : rationalPoints G) (S : Set (rationalPoints G))
    (hb : IsAlgebraicallyBounded F G.X S)
    (horbit : ∀ s, rationalPoints.map ν s * d * (rationalPoints.map ν s)⁻¹ ∈ S) :
    d ∈ (Dynamic.centralizer ν).carrier (Over.mk (𝟙 _)) := by
  classical
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  let v := discreteLocalValuation F
  have hb' : letI := ValuativeRel.ofValuation v
      IsAlgebraicallyBounded F G.X S := by
    intro f
    obtain ⟨b, hne, h⟩ := hb f
    exact ⟨b, hne, fun a ha => (Valuation.vle_iff_le (discreteLocalValuation F)).mp (h a ha)⟩
  have hπ : WithZero.log (v (localUniformizer F : F)) ≠ 0 := by
    have h := normalizedUnitOrder_localUniformizer F
    change -WithZero.log (v (localUniformizer F : F)) = 1 at h
    omega
  apply Dynamic.mem_centralizer_of_comp_innerIso_hom_eq
  apply Grp.hom_ext
  apply IsSplitTorus.hom_ext_kpoints isSplitTorus_gm
  intro s
  have hc : Commute (rationalPoints.map ν s) d := by
    let e := splitTorus.gmIso (Spec (CommRingCat.of F))
    let a := rationalPoints.map e.hom s
    let τ := splitTorus.algebraPointsEquiv (R := CommRingCat.of F) PUnit F
      (GaloisPointComparison.rationalCoeffEquiv F _ a)
    have hs : rationalPoints.map ν s = rationalPoints.map (e.inv ≫ ν)
        (BoundedTorusOrbits.tuplePoint PUnit τ) := by
      have ht : BoundedTorusOrbits.tuplePoint PUnit τ = a := by
        simp [BoundedTorusOrbits.tuplePoint, τ]
      rw [ht]
      change s ≫ ν.hom.hom = (s ≫ e.hom.hom.hom) ≫ (e.inv ≫ ν).hom.hom
      rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id_assoc]
    rw [hs]
    apply BoundedTorusOrbits.commute_of_bounded_conjugation_grid PUnit v
      (localUniformizer F) hπ (e.inv ≫ ν) d S hb'
    intro n
    let b := BoundedTorusOrbits.tuplePoint PUnit
      (BoundedTorusOrbits.powerTuple PUnit (localUniformizer F) n)
    have hm : rationalPoints.map (e.inv ≫ ν) b = rationalPoints.map ν (rationalPoints.map e.inv b) := by
      rw [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc]
      rfl
    change rationalPoints.map (e.inv ≫ ν) b * d * (rationalPoints.map (e.inv ≫ ν) b)⁻¹ ∈ S
    rw [hm]
    exact horbit _
  change Commute (s ≫ ν.hom.hom) d at hc
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self,
    hc.symm.eq, mul_inv_cancel_right]

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {t : Transport R k} {C : Chart R P} {v₀ l : ToralPoint D ℚ}
  {d : rationalPoints C.G}

private theorem mem_coset (B₀ : C.Base v₀) {z : ToralPoint D ℚ} {g h : rationalPoints C.G}
    (hg : C.Carries v₀ z g) (hh : C.Carries v₀ z h) :
    g⁻¹ * h ∈ B₀.model.integralPoints :=
  (B₀.points _).mpr (Chart.carries_self_iff.mp (hh.trans hg.symm))

/-- Any translation of all positions centralizes each apartment cocharacter. -/
theorem mem_centralizer (B₀ : C.Base v₀) (ht : C.Realizes t) (h₀ : t.Position v₀)
    (hd : ∀ v, t.Position v → C.Carries v (v + l) d)
    {ν : (GmF).toGrp ⟶ C.G} {wt : D.X →ₗ[ℤ] ℤ} (hν : C.InApartment ν wt) :
    d ∈ (Dynamic.centralizer ν).carrier (Over.mk (𝟙 _)) := by
  let : TopologicalSpace (rationalPoints C.G) := rationalPointTopology F C.G.X
  let : IsTopologicalGroup (rationalPoints C.G) := rationalPoint_isTopologicalGroup F C.G
  let S := (d * ·) '' (B₀.model.integralPoints : Set (rationalPoints C.G))
  have hS : IsCompact S :=
    B₀.model.isCompact_integralPoints_localField.image (continuous_const.mul continuous_id)
  apply centralizes ν d S (isAlgebraicallyBounded_of_isCompact hS)
  intro s
  let z := rationalPoints.map ν s
  let c : ToralPoint D ℚ :=
    (-((Plancherel.fieldOrderUnits F (gmUnit s)).toAdd : ℚ)) •
      ((Int.castAddHom ℚ).toIntLinearMap.comp wt)
  have hc (χ) : c χ = -((wt χ : ℚ) * (Plancherel.fieldOrderUnits F (gmUnit s)).toAdd) := by
    change -((Plancherel.fieldOrderUnits F (gmUnit s)).toAdd : ℚ) * (wt χ : ℚ) = _
    rw [neg_mul, mul_comm]
  have hz (v) : C.Carries v (v + c) z := carries hν s hc v
  have hv : t.Position (v₀ - c) := by
    rw [sub_eq_add_neg]
    apply SubsystemMotion.position_add h₀
    intro τ χ
    rw [LinearMap.neg_apply, LinearMap.neg_apply, hc, hc, hν.weight_transport ht]
  have h₁ : C.Carries v₀ (v₀ - c) z⁻¹ := by
    simpa only [sub_add_cancel] using (hz (v₀ - c)).symm
  have h₂ : C.Carries v₀ (v₀ + l) (z * d * z⁻¹) := by
    have he : v₀ - c + l + c = v₀ + l := by abel
    simpa only [he, mul_assoc] using (h₁.trans (hd _ hv)).trans (hz _)
  exact ⟨_, mem_coset B₀ (hd _ h₀) h₂, mul_inv_cancel_left _ _⟩

/-- Clear denominators and realize the resulting integral vector by a
cocharacter evaluated at a field element of order minus one. -/
private theorem multiple (ht : C.Realizes t) (hl : t.RationalDirection l) :
    ∃ m : ℕ, 0 < m ∧ ∃ (ν : (GmF).toGrp ⟶ C.G) (wt : D.X →ₗ[ℤ] ℤ)
      (s : rationalPoints (GmF).toGrp), C.InApartment ν wt ∧
        ∀ χ, (m • l) χ = -((wt χ : ℚ) * (Plancherel.fieldOrderUnits F (gmUnit s)).toAdd) := by
  obtain ⟨m, hm, wt, hwt⟩ := SpecialTame.exists_int_multiple l
  have hfix (τ) (χ) : wt (t.weight τ χ) = wt χ := by
    apply Int.cast_injective (α := ℚ)
    rw [hwt, hwt, hl τ χ]
  obtain ⟨ν, hν⟩ := ht.exists_inApartment wt hfix
  obtain ⟨u, hu⟩ := Plancherel.fieldOrderUnits_surjective F (Multiplicative.ofAdd (-1))
  refine ⟨m, hm, ν, wt, (gmUnit).symm u, hν, fun χ => ?_⟩
  rw [MulEquiv.apply_symm_apply, hu, hwt, LinearMap.smul_apply, nsmul_eq_mul]
  simp

private theorem carries_pow (h₀ : t.Position v₀) (hl : t.RationalDirection l)
    (hd : ∀ v, t.Position v → C.Carries v (v + l) d) (m : ℕ) :
    C.Carries v₀ (v₀ + m • l) (d ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, zero_smul, add_zero, Chart.carries_self_iff]
    exact (C.fixer v₀).one_mem
  | succ m ih =>
    have hv : t.Position (v₀ + m • l) := by
      apply SubsystemMotion.position_add h₀
      intro τ χ
      rw [LinearMap.smul_apply, LinearMap.smul_apply, hl τ χ]
    rw [pow_succ', succ_nsmul, ← add_assoc]
    exact ih.trans (hd _ hv)

end ApartmentTranslation

namespace Inherited.Parabolic

open ApartmentTranslation

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
  {v₀ l : ToralPoint D ℚ} {Y : Inherited t S W v₀ e P} (J : Y.Parabolic T q)

omit [FiniteDimensional ℝ V] in
private theorem height_map (z : rationalPoints J.L.G) :
    J.Q.height (rationalPoints.map J.l z) = valuationHeight J.L.G z := by
  have h : J.Q.height 1 = 0 := by
    rw [J.Q.height_eq 1 1 (by simp), map_one, valuationHeight_one]
  simpa only [mul_one, h, add_zero] using J.Q.height_mul z 1

omit [FiniteDimensional ℝ V] in
/-- A translation is in the Levi and its valuation on each Levi character
is the value of the displacement on the restricted character. -/
theorem levi_of_translation (h₀ : t.Position v₀) (hl : t.RationalDirection l)
    {d : rationalPoints Y.C.G} (hd : ∀ v, t.Position v → Y.C.Carries v (v + l) d) :
    ∃ z : rationalPoints J.L.G, rationalPoints.map J.l z = d ∧
      ∀ χ, valuationHeight J.L.G z χ = (l (LeviHeight.restrict J.L.p J.L.L χ) : ℝ) := by
  obtain ⟨ψ, hψ, _, hL⟩ := J.restricts.exists_cocharacter J.Q
  have hdL := ApartmentTranslation.mem_centralizer Y.base Y.realizes h₀ hd hψ
  rw [hL] at hdL
  change d ∈ (rationalPoints.map J.l).range at hdL
  obtain ⟨z, hz⟩ := hdL
  refine ⟨z, hz, fun χ => ?_⟩
  obtain ⟨m, hm, ν, wt, s, hν, hs⟩ := multiple Y.realizes hl
  let a := rationalPoints.map (J.restricts.apartmentLift hν) s
  have ha : rationalPoints.map J.l a = rationalPoints.map ν s := by
    change (s ≫ (J.restricts.apartmentLift hν).hom.hom) ≫ J.l.hom.hom = _
    rw [Category.assoc, ← Grp.comp_hom_hom, J.restricts.apartmentLift_comp]
    rfl
  have hA := carries hν s hs v₀
  have hZ := carries_pow h₀ hl hd m
  have heq : valuationHeight J.L.G (z ^ m) = valuationHeight J.L.G a := by
    rw [← J.height_map, ← J.height_map, map_pow, hz, ha]
    simpa only [mul_inv_cancel_left] using
      J.Q.height_mul_of_mem_integralPoints (rationalPoints.map ν s) (mem_coset Y.base hA hZ)
  have heval := (carries (J.restricts.inApartment_lift hν) s hs v₀).height χ
  rw [add_sub_cancel_left] at heval
  have hpow (b : ℕ) : valuationHeight J.L.G (z ^ b) χ =
      (b : ℝ) * valuationHeight J.L.G z χ := by
    induction b with
    | zero => simp [valuationHeight_one]
    | succ b ih =>
      rw [pow_succ, valuationHeight_mul, AddMonoidHom.add_apply, ih, Nat.cast_succ,
        add_mul, one_mul]
  apply mul_left_cancel₀ (show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne')
  rw [← hpow, heq]
  simpa only [a, LinearMap.smul_apply, nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast]
    using heval

/-- Left multiplication by a lift of a translation shifts the height by
the orthogonal projection of the displacement. -/
theorem heightVector_translation {n : t.iwahoriWeyl v₀} {d : rationalPoints Y.C.G}
    (he : t.Invariant e) (h₀ : t.Position v₀) (hn : Y.C.Lifts t n d)
    (hl : t.IsTranslation n l) (x : rationalPoints Y.C.G) :
    J.heightVector (d * x) = t.flatHeight e T l + J.heightVector x := by
  have hr := Y.realizes.iwahoriWeyl_displacement h₀ n.property v₀ h₀
  rw [hl v₀ h₀, add_sub_cancel_left] at hr
  have hd (v) (hv : t.Position v) : Y.C.Carries v (v + l) d := by
    rw [← hl v hv]
    exact hn v hv
  obtain ⟨z, hz, hχ⟩ := J.levi_of_translation h₀ hr hd
  apply J.height.1
  rw [J.eval_heightVector, map_add, J.eval_heightVector, ← hz, J.Q.height_mul]
  apply congrArg (· + J.Q.height x)
  exact AddMonoidHom.ext fun χ => (hχ χ).trans
    (J.L.eval_flatHeight he J.restricts_transport hr χ).symm

end Inherited.Parabolic

theorem heckeTranslationHeight : HeckeTranslationHeightStatement.{i,x,y,r,u,w} := by
  intro D I R S T q k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ Y J n d l he h₀ hn hl x
  exact J.heightVector_translation he h₀ hn hl x

end Langlands.Endoscopy.Weighted.Facet
