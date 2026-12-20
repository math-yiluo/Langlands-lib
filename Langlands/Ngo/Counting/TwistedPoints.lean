import WeilConjectures.AlgebraicGeometry.GeometricFrobenius.Points
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.Functoriality
import WeilConjectures.TraceFormula.FrobeniusFixedPointsEquiv
import WeilConjectures.WeilSheaf.GaloisGlobalSectionsTransport
import WeilConjectures.WeilSheaf.TraceFunction

/-! # Frobenius on finite étale fibers and twisted points -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry ProEtale CondensedRing Scheme.FiniteEtale

namespace Langlands.Ngo.Counting

universe u

variable {k : Type u} [Field k] [Finite k] {S : Scheme.{u}} (p : S ⟶ Spec (.of k))
  (x : S.finitePoints)

/-- A geometric point above a finite point, with the fixed algebraic closure
of the ground field as source. -/
def finitePointLift : Spec (.of (AlgebraicClosure k)) ⟶ S :=
  p.geometricFiberPointOfFinitePoint x ≫ p.geometricFiberProj

theorem finitePointLift_fixed :
    (specGeometricFrobenius k ^ p.degreeOver x.1).asIso.hom ≫ finitePointLift p x =
      finitePointLift p x := by
  rw [finitePointLift, ← Category.assoc,
    ← p.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow,
    Category.assoc, Scheme.Hom.geometricGaloisFrobenius_pow_hom_comp_geometricFiberProj]

/-- Geometric Frobenius in residue degree `deg(x)` on the finite étale fiber. -/
def finitePointFrobenius : Aut (fiber (finitePointLift p x)) :=
  .of (fiberPrecompIso _ _ (finitePointLift_fixed p x))

omit [Finite k] in
theorem finitePointLift_over : finitePointLift p x ≫ p = specAlgebraicClosure k := by
  rw [finitePointLift, Category.assoc, p.geometricFiber_condition]
  change _ ≫ p.geometricFiberToAlgebraicClosure ≫ specAlgebraicClosure k = _
  rw [← Category.assoc]
  unfold Scheme.Hom.geometricFiberPointOfFinitePoint
  rw [Scheme.Hom.geometricFiberPoint_comp_geometricFiberToAlgebraicClosure, Category.id_comp]

/-- Normalize a periodic geometric point by changing its parameterization
through an automorphism commuting with geometric Frobenius. -/
theorem periodicPoint_lift (s : Spec (.of (AlgebraicClosure k)) ⟶ S)
    (hs : s ≫ p = specAlgebraicClosure k) (n : ℕ)
    (hf : (specGeometricFrobenius k ^ (n + 1)).asIso.hom ≫ s = s) :
    ∃ (x : S.finitePoints) (g : Spec (.of (AlgebraicClosure k)) ≅ Spec (.of (AlgebraicClosure k))),
      p.degreeOver x.1 ∣ n + 1 ∧ g.hom ≫ s = finitePointLift p x ∧
      g.hom ≫ (specGeometricFrobenius k ^ (n + 1)).asIso.hom =
        (specGeometricFrobenius k ^ (n + 1)).asIso.hom ≫ g.hom := by
  let U := Over.mk p
  have hfix : s ≫ ((Iso.refl U).pow (n + 1)).hom.left =
      ((geometricFrobeniusField k).pow (n + 1)).hom ≫ s := by
    erw [Iso.pow_refl, Iso.refl_hom, Over.id_left, Category.comp_id,
      ← specGeometricFrobenius_pow_hom_eq_geometricFrobeniusField_pow_hom, hf]
  obtain ⟨y, hy⟩ := (fieldPointsEquivFrobeniusFixedPointsRefl (X := U) n).surjective
    ⟨s, hs, hfix⟩
  let ι := FiniteField.galoisExtension.liftAlgebraicClosure k (n + 1)
  let v := p.geometricFiberPoint ι y.1 y.2
  have hv : v ≫ p.geometricFiberProj = s :=
    (p.geometricFiberPoint_comp_geometricFiberProj ι y.1 y.2).trans (congrArg Subtype.val hy)
  have : Finite (FiniteField.galoisExtension k (n + 1)) := Module.finite_of_finite k
  let x : S.finitePoints := ⟨_, p.base_mem_finitePoints_of_fieldPoints _ y
    (IsLocalRing.closedPoint _)⟩
  have hx : (v ≫ p.geometricFiberProj).base (IsLocalRing.closedPoint _) = x.1 :=
    p.geometricFiberPoint_comp_geometricFiberProj_base ι y.1 y.2
  obtain ⟨g, j, _, hg, hc⟩ := p.exists_iso_comp_eq_comp_geometricGaloisFrobenius_pow v
    (p.geometricFiberPointOfFinitePoint x)
    (hx.trans (p.geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base x).symm)
    (hx.symm ▸ x.2)
  refine ⟨x, g, p.degreeOver_dvd_of_fieldPoints (n + 1) y, ?_, hc _⟩
  rw [← hv, ← Category.assoc, hg, Category.assoc,
    Scheme.Hom.geometricGaloisFrobenius_pow_hom_comp_geometricFiberProj]
  rfl

variable (P : S.FiniteEtale) (r : Aut P)

/-- Powers of the local element are precomposition by powers multiplied
by the residue degree. -/
theorem finitePointFrobenius_pow_left (z : (fiber (finitePointLift p x)).obj P) (m : ℕ) :
    ((finitePointFrobenius p x ^ m) • z).left =
      (specGeometricFrobenius k ^ (p.degreeOver x.1 * m)).asIso.hom ≫ z.left := by
  induction m with
  | zero =>
    rw [pow_zero, one_smul, Nat.mul_zero, pow_zero]
    exact (Category.id_comp z.left).symm
  | succ m ih =>
    rw [pow_succ', mul_smul, Nat.mul_succ, pow_add]
    change (specGeometricFrobenius k ^ p.degreeOver x.1).asIso.hom ≫
      ((finitePointFrobenius p x ^ m) • z).left = _
    rw [ih, ← Category.assoc]
    rfl

/-- The equation with a single specified deck transformation, independent
of the positive exponent of geometric Frobenius. -/
def HasTwistedPoint : Prop :=
  ∃ (n : ℕ) (y : Spec (.of (AlgebraicClosure k)) ⟶ P.obj.left),
    y ≫ P.obj.hom ≫ p = specAlgebraicClosure k ∧
    (specGeometricFrobenius k ^ (n + 1)).asIso.hom ≫ y = y ≫ r.asIso.hom.hom.left

theorem hasTwistedPoint_iff :
    HasTwistedPoint p P r ↔
      ∃ (x : S.finitePoints) (m : ℕ) (z : (fiber (finitePointLift p x)).obj P),
        0 < m ∧ (finitePointFrobenius p x ^ m) • z = r • z := by
  constructor
  · rintro ⟨n, y, hy, he⟩
    have hf : (specGeometricFrobenius k ^ (n + 1)).asIso.hom ≫ y ≫ P.obj.hom =
        y ≫ P.obj.hom := by
      rw [← Category.assoc, he, Category.assoc, Over.w]
    obtain ⟨x, g, ⟨m, hm⟩, hg, hc⟩ :=
      periodicPoint_lift p (y ≫ P.obj.hom) ((Category.assoc _ _ _).trans hy) n hf
    let z : (fiber (finitePointLift p x)).obj P :=
      Over.homMk (U := Over.mk (finitePointLift p x)) (g.hom ≫ y)
        ((Category.assoc _ _ _).trans hg)
    have hm' : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hm
    refine ⟨x, m, z, hm', fiber_ext _ ?_⟩
    rw [finitePointFrobenius_pow_left, ← hm]
    change (specGeometricFrobenius k ^ (n + 1)).asIso.hom ≫ g.hom ≫ y =
      (g.hom ≫ y) ≫ r.asIso.hom.hom.left
    rw [← Category.assoc, ← hc, Category.assoc, he, Category.assoc]
  · rintro ⟨x, m, z, hm, he⟩
    have hd := Nat.mul_pos (Nat.pos_of_ne_zero (p.degreeOver_ne_zero x.2)) hm
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    refine ⟨n, z.left, ?_, ?_⟩
    · erw [← Category.assoc, fiber_left_comp, finitePointLift_over]
    · have h := congrArg (fun a : (fiber (finitePointLift p x)).obj P => a.left) he
      rw [finitePointFrobenius_pow_left, hn] at h
      exact h

end Langlands.Ngo.Counting
