import Langlands.Endoscopy.Weighted.RootBinaryTransport
import Langlands.Endoscopy.Weighted.TransverseEigenlines

/-! # Integral binary actions at a geometrically conjugate toral point -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open RationalLie GeometricLie GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F K
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

namespace GeometricLie
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (g : Points (SeparableClosure F) G)

/-- Transfer a split Lie vector and conjugate by a geometric point. -/
def movedLie : Additive (lieKernel (extG G) K) ≃ₗ⁅K⁆ Additive (lieKernel G K) :=
  (Lie.kernelBaseChangeLieEquiv F K G).trans (conjugateLie g)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem movedLie_apply (x : Additive (lieKernel (extG G) K)) :
    movedLie g x = g • Lie.kernelBaseChangeLinearEquiv F K G K x := rfl

private theorem inverse_action {H J V : Type*} [Group H] [Group J] [MulAction H V]
    (f : J ≃* H) (a : H) (b : J) (v : V) :
    (a * f b * a⁻¹)⁻¹ • (a • v) = a • (f b⁻¹ • v) := by
  rw [map_inv, mul_inv_rev, mul_inv_rev, inv_inv, mul_smul, mul_smul, inv_smul_smul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem movedLie_adjoint (h : rationalPoints (extG G)) (x : Additive (lieKernel (extG G) K)) :
    (g * overField K G h * g⁻¹)⁻¹ • movedLie g x =
      movedLie g (adjoint (extG G) K (AffineWeil.sectionsCoeffEquiv K _ h⁻¹) x) := by
  have e := Lie.kernelBaseChangeLinearEquiv_adjoint F K G (A := K)
    (AffineWeil.sectionsCoeffEquiv K (extG G) h⁻¹) x
  exact (inverse_action (overField K G) g h (Lie.kernelBaseChangeLinearEquiv F K G K x)).trans
    (congrArg (fun v : Additive (lieKernel G K) => g • v) e.symm)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem movedLie_displace {h : rationalPoints (extG G)} {x y : Additive (lieKernel (extG G) K)}
    {a : K} {z : Additive (lieKernel G K)} (hz : movedLie g x = z)
    (ha : adjoint (extG G) K (AffineWeil.sectionsCoeffEquiv K _ h⁻¹) x = x + a • y) :
    (g * overField K G h * g⁻¹)⁻¹ • z = z + a • movedLie g y := by
  subst z
  rw [movedLie_adjoint, ha, map_add, map_smul]
end GeometricLie

namespace Facet.TestPinning
attribute [local instance] affineBaseChange
variable {D : BasedDatum} {S : Set D.I} {Γ : Type v} [Group Γ] [Finite Γ]
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
    {C : LocalLevi π ρ S} (A : TestPinning C) {j : A.p.rootIndex}
    (N : KostantRootMaps.RootLift A.p.toSplitPinning
      ((latticeFixer C.B).comap (overField (SeparableClosure F) C.G).toMonoidHom) j)
    (g : Points (SeparableClosure F) C.G)

/-- The root homomorphism after geometric conjugation. -/
def movedHom : Matrix.SpecialLinearGroup (Fin 2) K →* Points K C.G :=
  (MulAut.conj g).toMonoidHom.comp ((overField K C.G).toMonoidHom.comp (N.binary A.m))

theorem movedHom_apply (h : Matrix.SpecialLinearGroup (Fin 2) K) :
    A.movedHom N g h = g * overField K C.G (N.binary A.m h) * g⁻¹ := rfl

theorem movedHom_integral (hC : C.Integral) (h₂ : (2 : K) ≠ 0) (hg : g ∈ latticeFixer C.B) :
    IntegralDirection C.B (fun t => A.movedHom N g (sl2Upper t)) ∧
    IntegralDirection C.B (fun t => A.movedHom N g (sl2Lower t)) := by
  obtain ⟨hu, hl⟩ := A.simpleHom_integral hC h₂ N.source
  have hn : overField K C.G N.n ∈ latticeFixer C.B := N.mem
  simp only [movedHom_apply, N.binary_apply, map_mul, map_inv]
  exact ⟨(hu.conjugate hn).conjugate hg, (hl.conjugate hn).conjugate hg⟩

theorem movedHom_primitive (hg : g ∈ latticeFixer C.B) :
    LocalModel.Primitive C.B (movedLie g (N.upperVector A.m)) := by
  rw [movedLie_apply, N.upperVector_eq, Lie.kernelBaseChangeLinearEquiv_adjoint]
  exact primitive_smul _ hg (primitive_smul _ (show overField K C.G N.n ∈ latticeFixer C.B from
    N.mem) (A.primitive N.source))

variable {Z : ToralPoint D (SeparableClosure F)} {ξ : lieKernel A.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
    {z : Space C.G} {d : F}

theorem movedHom_linked (hg : g ∈ latticeFixer C.B)
    (ht : ToralPoint.Transverse F Z S (A.L.index j).val)
    (hS : ∀ i ∈ S, ν (Z (D.datum.root i)) = 0) (h₂ : (2 : K) ≠ 0)
    (hξ : IsToralTangent ξ (A.L.coordinates Z))
    (hz : movedLie g (toralVector A.p.toSplitPinning ξ) = (extend K C.G z).val)
    (hd : algebraMap F K d = Z (D.datum.root (A.L.index j).val)) :
    LinkedLines C.B (movedLie g (N.upperVector A.m)) (movedLie g (N.lowerVector A.m)) := by
  refine LinkedLines.of_transverse A.L (movedLie g) ht hS h₂ hξ hz hd ?_ ?_
    (A.movedHom_primitive N g hg) (N.upper_ne_zero A.m) (N.double A.m)
  · rw [A.L.root]; exact N.upper_mem A.m
  · rw [A.L.root]; exact N.lower_mem A.m

theorem movedHom_actions (hξ : IsToralTangent ξ (A.L.coordinates Z))
    (hz : movedLie g (toralVector A.p.toSplitPinning ξ) = (extend K C.G z).val)
    (hd : algebraMap F K d = Z (D.datum.root (A.L.index j).val)) (t : K) :
    (A.movedHom N g (sl2Upper t))⁻¹ • (extend K C.G z).val = (extend K C.G z).val +
        (t * algebraMap F K d) • movedLie g (N.upperVector A.m) ∧
    (A.movedHom N g (sl2Lower t))⁻¹ • (extend K C.G z).val = (extend K C.G z).val +
        (t * algebraMap F K (-d)) • movedLie g (N.lowerVector A.m) := by
  have hc : A.L.coordinates Z (toralLinear K (A.p.toSplitPinning.rootDatum.root j)) =
      algebraMap F K d := by
    rw [← A.L.root, A.L.coordinates_apply, hd]
  have hu := N.upper_action A.m hξ t
  have hl := N.lower_action A.m hξ t
  rw [hc] at hu hl
  refine ⟨movedLie_displace g hz hu, ?_⟩
  rw [map_neg]
  exact movedLie_displace g hz hl

end Facet.TestPinning
end Langlands.Endoscopy.Weighted
