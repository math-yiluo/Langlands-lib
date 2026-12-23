import Langlands.Endoscopy.Weighted.OrdinaryShift
import Langlands.Endoscopy.Weighted.ScalarInvariant

/-! # Transporters and torus invariants in shifted ordinary charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie
open Nonstandard Langlands.Ngo.Nonstandard StableOrbit LocalDuality
open scoped CategoryTheory.MonObj GeometricLie RationalLie ValuativeRel

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

namespace GeometricLie
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {x y : RationalLie.Space M} {j s : T.toGrp ⟶ M}
    (hj : (Lie.elementCentralizer M x.toMul).IsRepresentedBy j)
    (hs : (Lie.elementCentralizer M y.toMul).IsRepresentedBy s)
    {n : rationalPoints M}

/-- Conjugation of the centralizer embedding cancels the right translation
of the transporter in the positive cocycle. -/
theorem centralizerCocycle_shift (he : s ≫ (M.innerIso n).hom = j)
    (g : Transporter (Points K M) (extend K M x))
    (f : Transporter (Points K M) (extend K M y))
    (hf : f.val = g.val * rationalImage K n) :
    centralizerCocycle K M x j hj g = centralizerCocycle K M y s hs f := by
  apply Subtype.ext
  funext σ
  let _ := hj.1
  apply (cancel_mono j.hom.hom).mp
  have h : s.hom.hom ≫ (M.innerIso n).hom.hom.hom = j.hom.hom :=
    congrArg (fun i : T.toGrp ⟶ M => i.hom.hom) he
  rw [centralizerCocycle_comp, ← h, ← Category.assoc, centralizerCocycle_comp,
    comp_innerIso_hom, rationalImage_constant, hf, smul_mul', rationalImage_fixed]
  group

variable [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsGalois F K]

theorem classInvariant_shift (he : s ≫ (M.innerIso n).hom = j)
    (A : LieClassPoints (Points K M) (extend K M x))
    (B : LieClassPoints (Points K M) (extend K M y))
    (c : RationalClasses (Points K M) (extend K M x))
    (d : RationalClasses (Points K M) (extend K M y))
    (f : Transporter (Points K M) (extend K M y))
    (hf : f.val = (A.repr c).val * rationalImage K n) (hd : rationalClass _ _ f = d) :
    classInvariant K M x j hj A c = classInvariant K M y s hs B d := by
  apply Subtype.ext
  rw [classInvariant_repr j hj A c (A.repr c) (A.class_repr c),
    classInvariant_repr s hs B d f hd, centralizerCocycle_shift hj hs he _ f hf]

end GeometricLie

namespace LocalLieFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum}
    {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b b' : RegularParameter π ρ S} {X Y : ToralPoint D (SeparableClosure F)}
    {c : LeviClasses (U.y b)} {d : LeviClasses (U.y b')} {n : rationalPoints C.M}
local notation "K" => SeparableClosure F

theorem ClassMatch.transporter (h : U.ClassMatch b b' X Y c d)
    (ho : C.JointDiagonalization X Y (U.y b) (n • U.y b')) :
    ∃ f : Transporter (Points K C.M) (extend K C.M (U.y b')),
      f.val = ((U.orbit b).A.repr c).val * rationalImage K n ∧ rationalClass _ _ f = d := by
  let g := (U.orbit b).A.repr c
  have he : g.val • (extend K C.M (U.y b)).val = (extend K C.M (U.leviPoint b c)).val :=
    (extend_endpoint K C.M (U.y b) g).symm
  obtain ⟨z, hz, ht⟩ := ho.translate he
  have hg : (g.val * rationalImage K n) • (extend K C.M (U.y b')).val =
      (extend K C.M z).val := by
    rw [mul_smul, rationalImage, ← extend_smul]
    exact ht
  let f : Transporter (Points K C.M) (extend K C.M (U.y b')) :=
    ⟨g.val * rationalImage K n, hg.symm ▸ (extend K C.M z).property⟩
  refine ⟨f, rfl, ?_⟩
  have hf : endpoint K C.M (U.y b') f = z := by
    apply (fixedEquiv K C.M).injective
    apply Subtype.ext
    exact (extend_endpoint K C.M (U.y b') f).trans hg
  obtain ⟨z', hz', m, hm⟩ := h
  refine Eq.trans (b := rationalClass _ _ ((U.orbit b').A.repr d)) ?_
    ((U.orbit b').A.class_repr d)
  symm
  apply (rationalClass_eq_iff K C.M (U.y b') _ f).mpr
  refine ⟨m, ?_⟩
  rw [hf, hz.unique hz']
  exact hm.symm

namespace OrdinaryChart
variable (A : U.OrdinaryChart b X) (n : rationalPoints C.M)
    (hb' : toralOrbit S Y = b'.val) (hx : ToralRegular X) (hy : ToralRegular Y)
    (hg : C.Diagonalizes (n • U.y b') Y A.g)

theorem character_shift (κ : fixedDual (torusAction F K A.T)) (h : U.ClassMatch b b' X Y c d) :
    A.character κ c = (A.shift n hb' hx hy hg).character κ d := by
  let B := A.shift n hb' hx hy hg
  have ho : C.JointDiagonalization X Y (U.y b) (n • U.y b') :=
    ⟨hx, hy, A.g, A.diagonalizes, hg⟩
  obtain ⟨f, hf, hd⟩ := h.transporter ho
  have he : B.j ≫ (C.M.innerIso n).hom = A.j := by
    change (A.j ≫ (C.M.innerIso n).inv) ≫ (C.M.innerIso n).hom = A.j
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hv := classInvariant_shift A.hj B.hj he (U.orbit b).A (U.orbit b').A c d f hf hd
  unfold character
  rw [classWeight_eq, classWeight_eq, hv]
  rfl

theorem evaluates_shift {w : (U.family.data b).C → ℂ} {v : (U.family.data b').C → ℂ}
    {χ : D.Y → ℂ} (hw : A.Evaluates w χ) (hv : (A.shift n hb' hx hy hg).Evaluates v χ)
    (h : U.ClassMatch b b' X Y c d) : w c = v d := by
  obtain ⟨κ, rfl, hk⟩ := hw
  have hu : (A.shift n hb' hx hy hg).Evaluates ((A.shift n hb' hx hy hg).character κ) χ :=
    ⟨κ, rfl, hk⟩
  rw [hv.unique hu]
  exact A.character_shift n hb' hx hy hg κ h

end OrdinaryChart

/-- Evaluate a class weight by the given function on the common lattice
in every ordinary chart at the specified toral point. -/
def ChartValues (U : LocalLieFamily C e) (b : RegularParameter π ρ S) (X : ToralPoint D K)
    (w : (U.family.data b).C → ℂ) (χ : D.Y → ℂ) : Prop :=
  ∀ A : U.OrdinaryChart b X, A.Evaluates w χ

theorem ClassMatch.weight_eq {s : D.I → Kˣ} (h : U.ClassMatch b b' X Y c d)
    (hr : RootComparison π ρ S X Y s) (hb : toralOrbit S X = b.val)
    (hb' : toralOrbit S Y = b'.val) (hx : ToralRegular X) (hy : ToralRegular Y)
    {w : (U.family.data b).C → ℂ} {v : (U.family.data b').C → ℂ} {χ : D.Y → ℂ}
    (hw : U.ChartValues b X w χ) (hv : U.ChartValues b' Y v χ) : w c = v d := by
  obtain ⟨m, _, _, g, h₁, h₂⟩ := U.origins hr hb hb' hx hy
  obtain ⟨A, ha⟩ := OrdinaryChart.atPoint hb hx h₁
  rw [← ha] at h₂
  exact A.evaluates_shift m hb' hx hy h₂ (hw A) (hv _) h

end LocalLieFamily
end Langlands.Endoscopy.Weighted
