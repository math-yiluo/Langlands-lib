import Langlands.Endoscopy.LocalDuality.ZExtensionLift
import Langlands.GroupScheme.GaloisCocycleFiniteRecovery
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Torus.ZExtensionPointSurjectivityProof
import Langlands.GroupTheory.CentralCocycleLifting
import Mathlib.FieldTheory.Galois.Profinite

/-! # Lifting continuous cocycles by a regular central kernel -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open GroupScheme.EquivariantCharacterValueDescent groupCohomology
open scoped _root_.CategoryTheory.MonObj

universe u v w

namespace RegularLift

/-- In coordinates `e i (s • x)` the action is right translation. Evaluating the
cocycle law at `(s,g,h)` constructs a primitive without any averaging. -/
private theorem regular_coboundary {Γ : Type u} [Group Γ] {A : Type v} [CommGroup A]
    [MulDistribMulAction Γ A] {M : Type w} [CommGroup M] {I : Type*}
    (e : I → A →* M) (he : Function.Bijective (fun (x : A) (s : Γ) i => e i (s • x)))
    (c : Γ × Γ → A) (hc : IsMulCocycle₂ c) : IsMulCoboundary₂ c := by
  choose b hb using fun g : Γ => he.surjective (fun s i => e i (c (s, g)))
  have hcoord (s g : Γ) (i : I) : e i (s • b g) = e i (c (s, g)) :=
    congrFun (congrFun (hb g) s) i
  refine ⟨b, fun g h => ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff_eq_mul]
  apply he.injective
  funext s i
  dsimp only
  rw [smul_mul', smul_mul', ← mul_smul, map_mul, map_mul, hcoord, hcoord, hcoord,
    ← map_mul, hc, map_mul]

section Coordinates

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
  (Z : CommGroupScheme (Spec (CommRingCat.of F)))

local notation "P" => affinePoints Z.toGrp (CommAlgCat.of F E)
local notation "X" => characterLattice (baseChanged F E Z)

/-- Evaluation of a character of the split base change on coefficient points. -/
private def ev (χ : X) : P →* Eˣ where
  toFun x := Lie.characterValue χ ((Lie.affineBaseChangeEquiv F E Z.toGrp E).symm x)
  map_one' := by rw [map_one, Lie.characterValue, MonObj.one_comp, map_one]
  map_mul' x y := by
    rw [map_mul, Lie.characterValue, Lie.characterValue, Lie.characterValue, MonObj.mul_comp, map_mul]

private def evalLinear (x : P) : X →ₗ[ℤ] Additive Eˣ :=
  let q := (Lie.affineBaseChangeEquiv F E Z.toGrp E).symm x
  let f := (Units.map (Scheme.ΓSpecIso (CommRingCat.of E)).hom.hom.toMonoidHom).comp
    (characterLattice.pointCharacters (baseChanged F E Z) _ q)
  (MonoidHom.toAdditiveRight f).toIntLinearMap

private theorem basis_bijective (hZ : IsSplitTorus (baseChanged F E Z).toGrp)
    {J : Type u} (b : Module.Basis J ℤ X) :
    Function.Bijective (fun (x : P) j => ev F E Z (b j) x) := by
  constructor
  · intro x y h
    have heq : evalLinear F E Z x = evalLinear F E Z y := by
      apply b.ext
      intro j
      exact congrArg Additive.ofMul (congrFun h j)
    apply (Lie.affineBaseChangeEquiv F E Z.toGrp E).symm.injective
    apply eq_of_characterValue_eq hZ
    intro χ
    exact congrArg Additive.toMul (LinearMap.congr_fun heq χ)
  · intro f
    let φ := b.constr ℤ (fun j => Additive.ofMul (f j))
    obtain ⟨q, hq⟩ := exists_characterValue_eq hZ φ.toAddMonoidHom
    refine ⟨Lie.affineBaseChangeEquiv F E Z.toGrp E q, funext fun j => ?_⟩
    change Lie.characterValue (b j) ((Lie.affineBaseChangeEquiv F E Z.toGrp E).symm _) = _
    rw [MulEquiv.symm_apply_apply, hq]
    change (φ (b j)).toMul = f j
    rw [show φ (b j) = Additive.ofMul (f j) from b.constr_basis ℤ _ j]
    rfl

private theorem ev_conjugate (s : E ≃ₐ[F] E) (χ : X) (x : P) :
    (ev F E Z χ (s⁻¹ • x) : E) =
      s.symm (ev F E Z (characterLattice.galoisRepresentation F E Z s χ) x : E) := by
  let q := (Lie.affineBaseChangeEquiv F E Z.toGrp E).symm x
  have h : (Lie.affineBaseChangeEquiv F E Z.toGrp E).symm (s⁻¹ • x) =
      inverseConjugate F E Z s q := by
    apply (Lie.affineBaseChangeEquiv F E Z.toGrp E).injective
    rw [MulEquiv.apply_symm_apply, affineBaseChangeEquiv_inverseConjugate]
    unfold q
    rw [MulEquiv.apply_symm_apply]
    rfl
  change (Lie.characterValue χ ((Lie.affineBaseChangeEquiv F E Z.toGrp E).symm (s⁻¹ • x)) : E) = _
  rw [h]
  exact characterValue_inverseConjugate F E Z s χ q

/-- Each free orbit gives one copy of the regular function module. -/
private theorem kernel_coboundary (hZ : HasRegularBasis F E Z)
    (c : (E ≃ₐ[F] E) × (E ≃ₐ[F] E) → P) (hc : IsMulCocycle₂ c) :
    IsMulCoboundary₂ c := by
  obtain ⟨hZ, I, _, b, hb⟩ := hZ
  have hcoord (s : E ≃ₐ[F] E) (i : I) (x : P) :
      (ev F E Z (b (1, i)) (s⁻¹ • x) : E) = s.symm (ev F E Z (b (s, i)) x : E) := by
    rw [ev_conjugate, hb, mul_one]
  apply regular_coboundary (fun i => ev F E Z (b (1, i))) _ c hc
  constructor
  · intro x y h
    apply (basis_bijective F E Z hZ b).injective
    funext ⟨s, i⟩
    apply Units.ext
    apply s.symm.injective
    rw [← hcoord, ← hcoord]
    exact congrArg Units.val (congrFun (congrFun h s⁻¹) i)
  · intro f
    obtain ⟨x, hx⟩ := (basis_bijective F E Z hZ b).surjective
      (fun j => Units.map j.1.toRingEquiv.toMonoidHom (f j.1⁻¹ j.2))
    refine ⟨x, ?_⟩
    funext t i
    obtain ⟨s, rfl⟩ := inv_surjective t
    apply Units.ext
    dsimp only
    rw [hcoord, show ev F E Z (b (s, i)) x = _ from congrFun hx (s, i)]
    exact s.symm_apply_apply _

end Coordinates

section Lifts

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

private theorem target_smul (E : Type u) [Field E] [Algebra F E]
    {H : GroupScheme (Spec (CommRingCat.of F))} (p : H ⟶ G) (s : E ≃ₐ[F] E)
    (x : H.affinePoints (CommAlgCat.of F E)) :
    H.affinePointsTarget p (CommAlgCat.of F E) (s • x) =
      s • H.affinePointsTarget p (CommAlgCat.of F E) x := by
  change (GaloisCocycle.arrow F E s ≫ x) ≫ p.hom.hom = GaloisCocycle.arrow F E s ≫ x ≫ p.hom.hom
  exact Category.assoc _ _ _

set_option maxHeartbeats 800000 in
/-- Lift each value over the regular splitting field, then correct the central defect. -/
private theorem lift_values (E : Type u) [Field E] [Algebra F E] (z : ZExtension G)
    (hz : HasRegularBasis F E z.Z)
    (c : (E ≃ₐ[F] E) → G.affinePoints (CommAlgCat.of F E))
    (hc : ∀ s t, c (s * t) = c s * s • c t) :
    ∃ b : (E ≃ₐ[F] E) → z.H.affinePoints (CommAlgCat.of F E),
      (∀ s, z.H.affinePointsTarget z.p (CommAlgCat.of F E) (b s) = c s) ∧
      ∀ s t, b (s * t) = b s * s • b t := by
  let i := affinePointsTarget z.Z.toGrp z.i (CommAlgCat.of F E)
  let p := z.H.affinePointsTarget z.p (CommAlgCat.of F E)
  have hi : Function.Injective i := by
    have : Mono z.i.hom.hom := z.isZExtension.closed.mono_overHom
    exact fun _ _ h => (cancel_mono z.i.hom.hom).mp h
  have hex : ∀ x, p x = 1 ↔ ∃ y, i y = x := by
    intro x
    change x ≫ z.p.hom.hom = 1 ↔ _
    rw [← mem_range_kernelι_iff, z.isZExtension.quotient.2.2.2]
    exact SubgroupFunctor.mem_range
  have hcentral : ∀ y x, Commute (i y) x :=
    fun y x => commute_of_mem_center (z.isZExtension.central _ y) x
  choose u hu using fun s => zExtensionPointSurjectivity F E G z (c s)
  obtain ⟨d⟩ := CentralCocycleLift.nonempty_of_lifts (target_smul E z.p) hex hc u hu
  have hd := d.defect_isMulCocycle₂ hcentral (target_smul E z.i) hi
  exact d.exists_cocycle_lift_of_isMulCoboundary₂ hcentral (target_smul E z.i)
    (fun y => (hex _).mpr ⟨y, rfl⟩) (kernel_coboundary F E z.Z hz d.defect hd)

variable {K : Type u} [Field K] [Algebra F K] [IsSepClosure F K]

open GaloisPoint GaloisCocycleFiniteRecovery

/-- A cocycle trivial on the fixing subgroup lifts by descent to `E` and inflation. -/
private theorem lift_class (E : FiniteGaloisIntermediateField F K) (z : ZExtension G)
    (hz : HasRegularBasis F E z.Z)
    (c : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (G.affinePoints (CommAlgCat.of F K)))
    (hc : IsLocallyConstant c.val) (hE : ∀ s ∈ E.fixingSubgroup, c.val s = 1) :
    lcClass c hc ∈ Set.range (schemeH1Map F K z.p) := by
  have : IsAffineHom G.X.hom := z.isZExtension.target_reductive.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffineHom z.H.X.hom := z.isZExtension.source_reductive.isAffineHom
  have : IsAffine z.H.X.left := isAffine_of_isAffineHom z.H.X.hom
  obtain ⟨b, hb, hbmul⟩ := lift_values E z hz _ (value_mul G c.val c.property E.1 hE)
  let b' : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (z.H.affinePoints (CommAlgCat.of F K)) :=
    ⟨fun s => relativeExtend F E K z.H (b (s.restrictNormal E)), by
      intro s t
      have hm : (s * t).restrictNormal E = s.restrictNormal E * t.restrictNormal E :=
        map_mul (AlgEquiv.restrictNormalHom E) s t
      dsimp only
      rw [hm, hbmul, map_mul]
      exact congrArg (relativeExtend F E K z.H (b (s.restrictNormal E)) * ·)
        (relativeExtend_conjugate F E K z.H s (b (t.restrictNormal E)))⟩
  have hlc : IsLocallyConstant b'.val :=
    (IsLocallyConstant.of_discrete (fun t : E ≃ₐ[F] E =>
      relativeExtend F E K z.H (b t))).comp_continuous
        (InfiniteGalois.restrictNormalHom_continuous E.1)
  have hmap : mapCocycle (z.H.affinePointsTarget z.p (CommAlgCat.of F K))
      (target_smul K z.p) b' = c := by
    apply Subtype.ext
    funext s
    change z.H.affinePointsTarget z.p (CommAlgCat.of F K)
      (relativeExtend F E K z.H (b (s.restrictNormal E))) = c.val s
    calc
      _ = relativeExtend F E K G (z.H.affinePointsTarget z.p (CommAlgCat.of F E)
          (b (s.restrictNormal E))) := Category.assoc _ _ _
      _ = c.val s := by rw [hb, extend_value]
  exact ⟨lcClass b' hlc, Subtype.ext (congrArg (Quotient.mk _) hmap)⟩

/-- Enlarge a prescribed finite Galois field so that the auxiliary torus splits. -/
private theorem splitting_overfield (D : FiniteGaloisIntermediateField F K)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (hS : IsTorus S.toGrp) :
    ∃ E : FiniteGaloisIntermediateField F K, D.1 ≤ E.1 ∧
      IsSplitTorus (baseChanged F E S).toGrp := by
  obtain ⟨L, _, _, _, _, hs⟩ := torusFiniteGaloisSplitting F S.toGrp hS
  have : IsSepClosed K := IsSepClosure.sep_closed F
  let j : L →ₐ[F] K := IsSepClosed.lift
  have : FiniteDimensional F j.fieldRange := j.equivFieldRange.toLinearEquiv.finiteDimensional
  have : IsGalois F j.fieldRange := (AlgEquiv.transfer_galois j.equivFieldRange).mp inferInstance
  let E : FiniteGaloisIntermediateField F K := .mk (D.1 ⊔ j.fieldRange)
  have hle : j.fieldRange ≤ E.1 := le_sup_right
  let f : L →ₐ[F] E := (IntermediateField.inclusion hle).comp j.equivFieldRange.toAlgHom
  let : Algebra L E := f.toAlgebra
  have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  exact ⟨E, le_sup_left, hs.baseChange_fieldTower F L E S.toGrp⟩

omit [IsSepClosure F K] in
private theorem cocycle_one
    (c : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (G.affinePoints (CommAlgCat.of F K))) :
    c.val 1 = 1 := by
  apply mul_left_cancel (a := c.val 1)
  simpa only [one_mul, one_smul, mul_one] using (c.property 1 1).symm

end Lifts

end RegularLift

open RegularLift in
/-- Two locally constant classes lift through the same adapted z-extension. -/
theorem zExtensionLift : ZExtensionLiftStatement.{u} := by
  intro hreg F K _ _ _ _ G hG x y
  obtain ⟨S, hS, hregS⟩ := hreg F G hG
  obtain ⟨c, hc, hcx⟩ := x.property
  obtain ⟨d, hd, hdy⟩ := y.property
  have hopen := (hc.isOpen_fiber 1).inter (hd.isOpen_fiber 1)
  obtain ⟨D, hD⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp
    (hopen.mem_nhds (show (1 : K ≃ₐ[F] K) ∈ _ from ⟨cocycle_one c, cocycle_one d⟩))
  obtain ⟨E, hle, hs⟩ := splitting_overfield D S hS
  obtain ⟨z, hz⟩ := hregS E hs
  have htriv (s : K ≃ₐ[F] K) (hs : s ∈ E.fixingSubgroup) : c.val s = 1 ∧ d.val s = 1 :=
    hD (IntermediateField.fixingSubgroup_le hle hs)
  rw [show x = lcClass c hc from Subtype.ext hcx.symm,
      show y = lcClass d hd from Subtype.ext hdy.symm]
  exact ⟨z, lift_class E z hz c hc (fun s hs => (htriv s hs).1),
    lift_class E z hz d hd (fun s hs => (htriv s hs).2)⟩

end Langlands.Endoscopy.LocalDuality
