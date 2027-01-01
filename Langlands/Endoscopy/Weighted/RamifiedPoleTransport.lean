import Langlands.Endoscopy.Weighted.RamifiedPoleScale
import Langlands.Endoscopy.Weighted.RamifiedOrbitDescent
import Langlands.GroupScheme.Absolute.RegularCocharacterMaximal

/-! # Transport between integral sources with a single ramified root pair -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Ngo MulAction
open GroupScheme.GaloisPointComparison LocalGalois.Separable GeometricLie RationalLie
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000
attribute [local instance] Facet.affineBaseChange

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

namespace GeometricLie
open GaloisPoint

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem towerPoint_fixed {E : IntermediateField F Ω}
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (g : rationalPoints (baseChanged F E G)) {σ : Gal(Ω/F)} (hσ : σ ∈ E.fixingSubgroup) :
    σ • towerPoint Ω G g = towerPoint Ω G g := by
  rw [towerPoint_val]
  change conjugate F Ω G σ _ = _
  apply (coordinates F G Ω).injective
  apply AlgHom.ext
  intro a
  rw [coordinates_conjugate, coordinates_apply, G.affinePointEvaluation_map]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _
    (G.affinePointEvaluation _ (baseChangeCoeffEquiv F E G g) a).property

end GeometricLie

namespace LocalLevi.ToralModel
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {A : C.ToralModel} {x y : Space C.M}
    {Z : ToralPoint D (SeparableClosure F)} {Q : RamifiedRootStage F}
    {a : C.P.toSplitPinning.rootIndex} {r : KostantRootMaps C.P.toSplitPinning (fun _ => 1)}
    {N : KostantRootMaps.RootLift C.P.toSplitPinning A.fixedIntegral a}
    {hQ : Q.K.fixingSubgroup ≤ π.proj.ker}
local notation "pin" => C.P.toSplitPinning
local notation "G₁" => baseChanged F Q.K C.M

/-- A diagonalizer with the torus factor removed. The upper parameter has
stage order minus one and the right factor is integral. -/
structure PoleForm (A : C.ToralModel) {Q : RamifiedRootStage F}
    (hQ : Q.K.fixingSubgroup ≤ π.proj.ker) (r : KostantRootMaps C.P.toSplitPinning (fun _ => 1))
    {a : C.P.toSplitPinning.rootIndex}
    (N : KostantRootMaps.RootLift C.P.toSplitPinning A.fixedIntegral a)
    (x : Space C.M) (Z : ToralPoint D (SeparableClosure F)) where
  s : Q.Kˣ
  order : (Plancherel.fieldOrderUnits Q.K s).toAdd = -1
  k : rationalPoints (baseChanged F Q.K C.M)
  integral : k ∈ (A.levi.baseChangeValued Q.K).integralPoints
  diagonal : C.Diagonalizes x Z (towerPoint Ω C.M (A.upperAt r N hQ s * k))

theorem RamifiedPoleTarget.poleForm {g : rationalPoints G₁}
    (T : A.RamifiedPoleTarget x Z a (towerPoint Ω C.M g)) (p : ℕ) [Fact p.Prime] [CharP F p]
    {i : D.I} (ht : ToralPoint.OnePair F Z S i (1/2))
    {z : RegularCartan (pin)} (he : z.x = C.L.coordinates Z)
    (ha : C.PositiveException z (Z (D.datum.root i)) a)
    (h : C.Integral) (hQ : Q.K.fixingSubgroup ≤ π.proj.ker)
    (hs : IsSplitTorus (baseChanged F Q.K C.P.torus.toGrp))
    (r : KostantRootMaps (pin) (fun _ => 1))
    (N : KostantRootMaps.RootLift (pin) A.fixedIntegral a)
    (hx : x ∈ RationalLie.lattice A.levi) : Nonempty (A.PoleForm hQ r N x Z) := by
  obtain ⟨t, ht', s, ho, hk⟩ := T.decompose_pole p ht he ha h hQ hs r N hx
  refine ⟨⟨s, ho, _, hk, ?_⟩⟩
  rw [mul_inv_rev, mul_assoc (A.upperAt r N hQ s.val)⁻¹, mul_inv_cancel_left]
  exact diagonalizes_remove_torus T.diagonal T.regular ht'

private theorem fixes_diagonal (Z : ToralPoint D Ω) (z : Ωˣ) :
    overField Ω C.M (N.binary r (sl2Diag z)) • C.diagonalVector Z = C.diagonalVector Z := by
  rw [N.binary_diag, SplitPinning.cocharacterPoint_eq_map]
  erw [overField_map C.P.inclusion (K := Ω)]
  change adjoint C.M Ω (_ ≫ C.P.inclusion.hom.hom) (C.diagonalVector Z) = _
  rw [diagonalVector, toralCoordinate.chartVector, LinearMap.comp_apply,
    adjoint_comp_targetMapLinear]
  congr 1
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [adjoint_val, mul_comm, inv_mul_cancel_left]

namespace PoleForm
variable (Y : A.PoleForm hQ r N y Z) (X : A.PoleForm hQ r N x Z)

local notation "ι" => towerPoint (E := Q.K) Ω C.M
local notation "u₊" => A.upperAt r N hQ

theorem action (Y : A.PoleForm hQ r N y Z) :
    (ι (u₊ Y.s)) • (ι Y.k • (GeometricLie.extend Ω C.M y).val) = C.diagonalVector Z := by
  rw [← mul_smul, ← map_mul]
  exact diagonalizes_iff.mp Y.diagonal

include Y X in
/-- The right integral factors and the diagonal scaling of the two poles give
an integral transporter with at most quadratic inertia action. -/
theorem transport (p : ℕ) [Fact p.Prime] [CharP F p] (hp : Odd p) :
    ∃ k, RamifiedTransport A.levi Q y x k := by
  obtain ⟨z, hz⟩ := RamifiedRootStage.exists_poleScale p hp (Y.order.trans X.order.symm)
  let d := overField Ω C.M (N.binary r (sl2Diag z))
  refine ⟨(ι X.k)⁻¹ * d * ι Y.k, ?_, ?_, ?_⟩
  · exact mul_mem (mul_mem (inv_mem ((towerPoint_ramified_integral_iff A.levi Q _).mpr X.integral))
      (A.poleScale_mem r N hz)) ((towerPoint_ramified_integral_iff A.levi Q _).mpr Y.integral)
  · intro σ hσ he
    have hd : σ • d = d := A.poleScale_fixed r N hz σ hσ he
    have hf := Q.fixed σ hσ he
    rw [smul_mul', smul_mul', smul_inv', towerPoint_fixed _ hf, hd, towerPoint_fixed _ hf]
  · rw [mul_smul, mul_smul, inv_smul_eq_iff]
    apply MulAction.injective (ι (u₊ X.s))
    dsimp only [d]
    rw [X.action, ← mul_smul, ← A.poleScale_upper r N hQ hz, mul_smul, Y.action]
    exact fixes_diagonal (N := N) (r := r) Z z

end PoleForm

namespace RamifiedDiagonalization
variable {i : D.I} (R : A.RamifiedDiagonalization y Z i)

theorem value_eq : (R.z.value R.a : Ω) = Z (D.datum.root (C.L.index R.a).val) := by
  change R.z.x (toralLinear Ω ((pin).rootDatum.root R.a)) = _
  rw [R.coordinates, ← C.L.root, C.L.coordinates_apply]

/-- Obtain a pole form at the common stage for any integral member of the class. -/
theorem poleForm (p : ℕ) [Fact p.Prime] [CharP F p] (ht : ToralPoint.OnePair F Z S i (1/2))
    (h : C.Integral) (hr : ToralRegular Z) (hZ : ∀ χ, 0 ≤ ν (Z χ))
    (ho : FML.ord F (lieDiscriminant F y) = 1)
    (r : KostantRootMaps (pin) (fun _ => 1))
    (N : KostantRootMaps.RootLift (pin) A.fixedIntegral R.a)
    (hx : x ∈ RationalLie.lattice A.levi) (hc : GeometricConjugate y x) :
    Nonempty (A.PoleForm R.cover r N x Z) := by
  obtain ⟨g, hg⟩ := R.of_geometric hr hc
  have ho' := (congrArg (FML.ord F) (discriminant_of_geometricConjugate hc)).trans ho
  have hv : ((1/2 : ℝ) : WithTop ℝ) ≤ ν (Z (D.datum.root (C.L.index R.a).val)) := by
    rw [← R.value_eq]
    rcases R.exceptional.value with hv | hv
    · rw [hv, ht.order]
    · rw [hv, AddValuation.map_neg, ht.order]
  have T := A.ramifiedPoleTarget_of_diagonal (i := R.a) hg hr hZ ho' hv
  exact T.poleForm p ht R.coordinates R.exceptional h R.cover R.split r N hx

theorem odd (p : ℕ) [Fact p.Prime] [CharP F p] (a : (pin).rootIndex) : Odd p := by
  apply (Fact.out : p.Prime).odd_of_ne_two
  intro he
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  exact PinnedOrbit.two_ne_zero C.weylM a (by simpa [he] using CharP.cast_eq_zero Ω p)

include R in
/-- Every two integral members of this geometric class have a common integral
orbit over the maximal unramified extension, even if the reference vector is
not itself integral. -/
theorem integralOrbit (p : ℕ) [Fact p.Prime] [CharP F p] (ht : ToralPoint.OnePair F Z S i (1/2))
    (h : C.Integral) (hr : ToralRegular Z) (hZ : ∀ χ, 0 ≤ ν (Z χ))
    (ho : FML.ord F (lieDiscriminant F y) = 1)
    (hx : x ∈ RationalLie.lattice A.levi) (hc : GeometricConjugate y x) :
    UnramifiedIntegralOrbit A.levi x := by
  obtain ⟨r⟩ : Nonempty (KostantRootMaps (pin) (fun _ => 1)) :=
    PinnedOrbit.rootMaps C.weylM (by simp)
  obtain ⟨N⟩ := A.exists_fixedLift h R.a
  obtain ⟨X⟩ := R.poleForm p ht h hr hZ ho r N hx hc
  have hp := odd (C := C) p R.a
  apply unramifiedIntegralOrbit_of_ramified (Q := R.Q) p hp hx
  rintro w hw ⟨k, hk⟩
  have hw' : GeometricConjugate y w := by
    obtain ⟨j, hj⟩ := hc
    exact ⟨k * j, by rw [mul_smul, hj, hk]⟩
  obtain ⟨W⟩ := R.poleForm p ht h hr hZ ho r N hw hw'
  exact X.transport W p hp

end RamifiedDiagonalization
end LocalLevi.ToralModel

namespace LocalLieFamily
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {b : RegularParameter π ρ S}
    {Z : ToralPoint D (SeparableClosure F)} {i : D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)

theorem unramifiedIntegralOrbit_of_one (h : U.Integral) (A : C.ToralModel)
    (hr : ∀ a ∈ S, ∀ b ∈ S, D.datum.reflectionPerm a b ∈ S)
    (p : ℕ) [Fact p.Prime] [CharP F p] (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hz : toralOrbit S Z = b.val) (hb : b.Integral) (ht : ToralPoint.OnePair F Z S i (1/2))
    (ho : FML.ord F (lieDiscriminant F (U.y b)) = 1)
    {x : Space C.M} (hx : x ∈ RationalLie.lattice A.levi) (hc : GeometricConjugate (U.y b) x) :
    UnramifiedIntegralOrbit A.levi x := by
  obtain ⟨R⟩ := U.ramifiedDiagonalization h A hr p hw hz hb ht
  exact R.integralOrbit p ht h.pinning (toralRegular_of_toralOrbit b hz)
    ((b.integral_iff hz).mp hb) ho hx hc

end LocalLieFamily
end Langlands.Endoscopy.Weighted
