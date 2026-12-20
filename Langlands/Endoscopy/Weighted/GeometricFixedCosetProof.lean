import Langlands.Endoscopy.Weighted.GeometricFixedCoset
import Langlands.Endoscopy.Weighted.GeometricFixedCosetLocal
import Langlands.Galois.Local.OverUnramifiedIntegers

/-! # Proof of `GeometricFixedCosetStatement` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison LocalGalois.Separable CharZeroLocalField
open AlgebraicGeometry.PointTopology

section Points

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger (vR := ValuativeRel.valuation F)
    (vA := fixedFieldValuation F)

local instance : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger (vR := ValuativeRel.valuation F)
    (vA := fixedFieldValuation F)

/-- The inclusion of the integers of `F^nr` into `F^sep`. -/
def unramifiedIntegersToSepClosure : fixedFieldIntegers F →ₐ[𝒪[F]] SeparableClosure F :=
  ((inertiaFixedField F).val.restrictScalars 𝒪[F]).comp
    (IsScalarTower.toAlgHom 𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F))

theorem unramifiedIntegerMap_injective : Function.Injective (unramifiedIntegersToSepClosure F) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

variable {F} {G : GroupScheme (Spec (CommRingCat.of F))}

/-- A geometric point lies in `unramifiedUnit M` exactly when its model point is the image of
a point of the model with values in the integers of `F^nr`. -/
theorem mem_unramifiedUnit_iff (M : IntegralModel ↥𝒪[F] F G)
    (g : G.affinePoints (CommAlgCat.of F (SeparableClosure F))) :
    g ∈ unramifiedUnit M ↔ ∃ c : Lie.AffinePoints M.group (fixedFieldIntegers F),
      M.genericPointMulEquiv (SeparableClosure F) g =
        Lie.affineMap M.group (unramifiedIntegersToSepClosure F) c := by
  let O := fixedFieldIntegers F
  let K := inertiaFixedField F
  let MK := M.baseChange O K
  have hmem (q : G.affinePoints (CommAlgCat.of F K)) :
      q ∈ MK.coefficientIntegralPoints F K ↔ ∃ c : Lie.AffinePoints M.group O,
        M.genericPointMulEquiv K q =
          Lie.affineMap M.group (IsScalarTower.toAlgHom 𝒪[F] O K) c := by
    rw [IntegralModel.mem_baseChange_coefficientIntegralPoints_iff,
      ← M.genericPointMulEquiv_apply]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, hc.symm⟩
  have hext (q : G.affinePoints (CommAlgCat.of F K)) :
      M.genericPointMulEquiv (SeparableClosure F)
          (G.affinePointMap (CommAlgCat.ofHom K.val) q) =
        Lie.affineMap M.group (K.val.restrictScalars 𝒪[F]) (M.genericPointMulEquiv K q) :=
    M.genericPointMulEquiv_affinePointMap K K.val q
  have hθ : unramifiedIntegersToSepClosure F =
      (K.val.restrictScalars 𝒪[F]).comp (IsScalarTower.toAlgHom 𝒪[F] O K) := rfl
  change g ∈ MK.integralPoints.map ((G.affinePointMap (CommAlgCat.ofHom K.val)).comp
    (baseChangeCoeffEquiv F K G).toMonoidHom) ↔ _
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hq : baseChangeCoeffEquiv F K G p ∈ MK.coefficientIntegralPoints F K := by
      rw [IntegralModel.mem_coefficientIntegralPoints_iff, MulEquiv.symm_apply_apply]
      exact hp
    obtain ⟨c, hc⟩ := (hmem _).mp hq
    refine ⟨c, ?_⟩
    change M.genericPointMulEquiv (SeparableClosure F)
      (G.affinePointMap (CommAlgCat.ofHom K.val) (baseChangeCoeffEquiv F K G p)) = _
    rw [hext, hc, ← Lie.affineMap_comp, hθ]
  · rintro ⟨c, hc⟩
    let q := (M.genericPointMulEquiv K).symm
      (Lie.affineMap M.group (IsScalarTower.toAlgHom 𝒪[F] O K) c)
    have hq : q ∈ MK.coefficientIntegralPoints F K :=
      (hmem q).mpr ⟨c, MulEquiv.apply_symm_apply _ _⟩
    refine ⟨(baseChangeCoeffEquiv F K G).symm q,
      (IntegralModel.mem_coefficientIntegralPoints_iff _ _ _ q).mp hq, ?_⟩
    apply (M.genericPointMulEquiv (SeparableClosure F)).injective
    change M.genericPointMulEquiv (SeparableClosure F)
      (G.affinePointMap (CommAlgCat.ofHom K.val) (baseChangeCoeffEquiv F K G
        ((baseChangeCoeffEquiv F K G).symm q))) = _
    rw [MulEquiv.apply_symm_apply, hext, MulEquiv.apply_symm_apply, hc, ← Lie.affineMap_comp, hθ]

/-- **The intersection property.** For a closed model `N` of `D` inside `M`, a geometric point
of `D` is an unramified integral point of `N` exactly when its image is one of `M`. -/
theorem unramifiedUnit_eq_comap {D : GroupScheme (Spec (CommRingCat.of F))} {i : D ⟶ G}
    (M : IntegralModel ↥𝒪[F] F G) (N : IntegralModel ↥𝒪[F] F D) (e : N.Hom M i)
    (hcl : IsClosedSubgroup e.hom) :
    unramifiedUnit N = (unramifiedUnit M).comap
      (D.affinePointsTarget i (CommAlgCat.of F (SeparableClosure F))) := by
  ext d
  rw [Subgroup.mem_comap, mem_unramifiedUnit_iff, mem_unramifiedUnit_iff,
    N.genericPointMulEquiv_naturality (SeparableClosure F) e d]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c ≫ e.hom.hom.hom, by rw [hc, Lie.affineMap_comp_grpHom]⟩
  · rintro ⟨c, hc⟩
    have : IsClosedImmersion e.hom.hom.hom.left := hcl
    obtain ⟨y, hy⟩ := Lie.exists_comp_eq_of_affineMap e.hom hcl (unramifiedIntegersToSepClosure F)
      (unramifiedIntegerMap_injective F) c (N.genericPointMulEquiv _ d) hc
    refine ⟨y, ?_⟩
    apply Over.OverMorphism.ext
    have h := congrArg Over.Hom.left
      ((Lie.affineMap_comp_grpHom e.hom (unramifiedIntegersToSepClosure F) y).symm.trans
        ((congrArg (Lie.affineMap M.group (unramifiedIntegersToSepClosure F)) hy).trans hc.symm))
    rw [Over.comp_left, Over.comp_left] at h
    exact ((cancel_mono e.hom.hom.hom.left).mp h).symm

/-- A geometric point of an affine group of finite type is defined over a finite extension of
the maximal unramified extension. -/
theorem exists_finite_unramified_point [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (x : G.affinePoints (CommAlgCat.of F (SeparableClosure F))) :
    ∃ E : IntermediateField (inertiaFixedField F) (SeparableClosure F),
      FiniteDimensional (inertiaFixedField F) E ∧
      ∃ xE : G.affinePoints (CommAlgCat.of F E),
        G.affinePointMap (CommAlgCat.ofHom (E.val.restrictScalars F)) xE = x := by
  classical
  let φ := Lie.pointCoordinates G x
  have : Algebra.FiniteType (CommRingCat.of F) (Lie.coordinateAlgebra G) :=
    Lie.coordinateAlgebraFiniteType G
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := CommRingCat.of F) (A := Lie.coordinateAlgebra G)
  let S : Set (SeparableClosure F) := φ '' (s : Set _)
  let E := IntermediateField.adjoin (inertiaFixedField F) S
  have hfin : FiniteDimensional (inertiaFixedField F) E := by
    refine IntermediateField.finiteDimensional_adjoin fun y _ => ?_
    exact (Algebra.IsSeparable.isIntegral F y).tower_top
  refine ⟨E, hfin, ?_⟩
  have hmem : ∀ a, φ a ∈ E := by
    have hle : Algebra.adjoin (CommRingCat.of F) (s : Set (Lie.coordinateAlgebra G)) ≤
        (E.restrictScalars F).toSubalgebra.comap φ := by
      rw [Algebra.adjoin_le_iff]
      intro a ha
      exact IntermediateField.subset_adjoin _ _ ⟨a, ha, rfl⟩
    intro a
    have ha : a ∈ Algebra.adjoin (CommRingCat.of F) (s : Set (Lie.coordinateAlgebra G)) := by
      rw [hs]
      trivial
    exact hle ha
  let φE : Lie.coordinateAlgebra G →ₐ[F] E :=
    { toFun := fun a => ⟨φ a, hmem a⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ a b)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b => Subtype.ext (map_add φ a b)
      commutes' := fun r => Subtype.ext (φ.commutes r) }
  refine ⟨(Lie.pointCoordinates G).symm φE, ?_⟩
  change Lie.affineMap G (E.val.restrictScalars F) ((Lie.pointCoordinates G).symm φE) = x
  rw [Lie.affineMap_eq_iff, Equiv.apply_symm_apply]
  rfl

end Points

section Main

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local instance : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger (vR := ValuativeRel.valuation F)
    (vA := fixedFieldValuation F)

local instance : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger (vR := ValuativeRel.valuation F)
    (vA := fixedFieldValuation F)

set_option maxHeartbeats 800000 in
/-- **Geometric transporters with an unramified integral defect.** A geometric point `x` of
`G` with `x⁻¹ α(x)` in the unramified integral subgroup of `M` is a product of a geometric point
of the neutral fixed group and an unramified integral point. -/
theorem exists_mul_unramifiedUnit (G : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G) (M : IntegralModel ↥𝒪[F] F G) (hM : IsReductive M.group)
    (α : Aut G) (m : ℕ) (hm : 0 < m) (hmR : IsUnit (m : 𝒪[F])) (hαm : α ^ m = 1)
    (f : M.Hom M α.asIso.hom) (hf : IsIso f.hom)
    (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G) (hi : IsConnectedFixed α i)
    (N : IntegralModel ↥𝒪[F] F D) (e : N.Hom M i) (hN : IsReductive N.group)
    (hcl : IsClosedSubgroup e.hom)
    (x : G.affinePoints (CommAlgCat.of F (SeparableClosure F)))
    (hx : x⁻¹ * G.affinePointsTarget α.asIso.hom (CommAlgCat.of F (SeparableClosure F)) x ∈
      unramifiedUnit M) :
    ∃ d : D.affinePoints (CommAlgCat.of F (SeparableClosure F)), ∃ k ∈ unramifiedUnit M,
      x = D.affinePointsTarget i (CommAlgCat.of F (SeparableClosure F)) d * k := by
  classical
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨c, hc⟩ := (mem_unramifiedUnit_iff M _).mp hx
  obtain ⟨E, hE, xE, hxE⟩ := exists_finite_unramified_point x
  let O := fixedFieldIntegers F
  let OE := overIntegers F E
  have : HenselianLocalRing O := fixedFieldIntegersIsHenselian F
  have : IsDiscreteValuationRing O := (separableUnramifiedArithmetic F).2.2.2.1
  have : HenselianLocalRing OE := overIntegers_henselian F E
  have : IsNoetherianRing OE := overIntegers_isNoetherianRing F E
  have : IsAlgClosed (IsLocalRing.ResidueField OE) := overIntegers_residue_isAlgClosed F E
  let : Algebra 𝒪[F] OE := ((algebraMap O OE).comp (algebraMap 𝒪[F] O)).toAlgebra
  have : IsScalarTower 𝒪[F] O OE := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower 𝒪[F] OE E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ιE : E →ₐ[F] SeparableClosure F := E.val.restrictScalars F
  have hιE : Function.Injective (ιE.restrictScalars 𝒪[F]) := Subtype.val_injective
  let gR : O →ₐ[𝒪[F]] E :=
    (IsScalarTower.toAlgHom 𝒪[F] OE E).comp (IsScalarTower.toAlgHom 𝒪[F] O OE)
  have hθ : unramifiedIntegersToSepClosure F = (ιE.restrictScalars 𝒪[F]).comp gR := rfl
  have hgen (p : G.affinePoints (CommAlgCat.of F E)) :
      M.genericPointMulEquiv (SeparableClosure F)
          (G.affinePointMap (CommAlgCat.ofHom ιE) p) =
        Lie.affineMap M.group (ιE.restrictScalars 𝒪[F]) (M.genericPointMulEquiv E p) :=
    M.genericPointMulEquiv_affinePointMap E ιE p
  have hpushτ : G.affinePointMap (CommAlgCat.ofHom ιE)
      (G.affinePointsTarget α.asIso.hom (CommAlgCat.of F E) xE) =
      G.affinePointsTarget α.asIso.hom (CommAlgCat.of F (SeparableClosure F))
        (G.affinePointMap (CommAlgCat.ofHom ιE) xE) :=
    DFunLike.congr_fun (affinePointsTarget_naturality G α.asIso.hom (CommAlgCat.ofHom ιE)) xE
  have hxE' : M.genericPointMulEquiv E
      (xE⁻¹ * G.affinePointsTarget α.asIso.hom (CommAlgCat.of F E) xE) =
      Lie.affineMap M.group gR c := by
    apply TwistedFixed.affineMap_injective (ιE.restrictScalars 𝒪[F]) hιE
    rw [← hgen, map_mul, map_inv, hpushτ, hxE, hc, hθ, Lie.affineMap_comp]
  have hOOE : Function.Injective (algebraMap O OE) := fun a b h =>
    Subtype.ext ((algebraMap (inertiaFixedField F) E).injective (congrArg Subtype.val h))
  obtain ⟨d, k, hdk⟩ := exists_eq_mul_of_defect G hG M hM α m hm hmR hαm f hf D i hi N e hN hcl
    O OE E hOOE (overIntegers_residue_surjective F E) xE c hxE'
  refine ⟨D.affinePointMap (CommAlgCat.ofHom ιE) d,
    G.affinePointMap (CommAlgCat.ofHom ιE)
      ((M.genericPointMulEquiv E).symm (Lie.affineMap M.group gR k)), ?_, ?_⟩
  · rw [mem_unramifiedUnit_iff]
    exact ⟨k, by rw [hgen, MulEquiv.apply_symm_apply, ← Lie.affineMap_comp, hθ]⟩
  · rw [← hxE, hdk, map_mul]
    congr 1

end Main

/-- **Geometric transporters with an unramified integral defect.** Proof of
`GeometricFixedCosetStatement`. -/
theorem geometricFixedCoset : GeometricFixedCosetStatement.{u} := by
  intro F _ _ _ _ _ G hG M hM α m hm hcop hαm hf D i hi N e hN hcl
  obtain ⟨f, hfiso⟩ := hf
  exact ⟨unramifiedUnit_eq_comap M N e hcl, fun x hx =>
    exists_mul_unramifiedUnit F G hG M hM α m hm (isUnit_natCast_of_coprime_residueChar hcop)
      hαm f hfiso D i hi N e hN hcl x hx⟩

end Langlands.Endoscopy.Weighted
