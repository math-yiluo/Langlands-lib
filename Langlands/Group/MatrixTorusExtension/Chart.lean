import Langlands.Group.MatrixTorusExtensionStatement
import Langlands.Stabilization.StandardModel.MatrixSchemeProof
import Langlands.Stabilization.StandardModel.MatrixRootSchemeProof
import Langlands.Stabilization.StandardModel.TangentExp
import Langlands.Stabilization.StandardModel.MatrixWeylProof
import Langlands.Stabilization.Elliptic.DualRealization.MatrixTorus

/-! # Matrix roots in arbitrary torus coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open Langlands.Endoscopy.Parameter Langlands.Stabilization Langlands.GroupScheme
open Langlands.Stabilization.StandardModel Langlands.Stabilization.Elliptic.DualRealization
open scoped Matrix.Norms.Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Group.MatrixTorusExtension

open Langlands.Endoscopy.Weighted.LatticeExponential (Dual)
open DiagonalTorusLie AlgebraicMatrixPowers MatrixGroupLieAlgebra

variable {n : ℕ} {Y : Type} [AddCommGroup Y]
  {H : Subgroup (ComplexGL n)} {j : Dual Y →* ComplexGL n}

theorem IsChart.reductive (hj : IsChart H j) : Reductive H := by
  refine ⟨hj.1, ?_⟩
  intro U hU _ _ hn hu
  have h : (U.subgroupOf H).Normal := ⟨fun x hx g => hn g g.property x hx⟩
  have he := hj.2.2.1 _ h (fun x hx => hu x hx)
  apply eq_bot_iff.mpr
  intro u hu
  have hmem : (⟨u,hU hu⟩ : H) ∈ U.subgroupOf H := hu
  rw [he,Subgroup.mem_bot] at hmem
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val hmem)

theorem IsChart.neutral (hj : IsChart H j) : Coefficient.neutral H = H := by
  have : ConnectedSpace H := isConnected_iff_connectedSpace.mp hj.2.1
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · intro x hx
    refine ⟨⟨x,hx⟩,?_,rfl⟩
    change _ ∈ connectedComponent (1 : H)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial

open Langlands.GroupScheme.GeneralLinear in
theorem IsChart.polynomial (hj : IsChart H j) : IsPolynomiallyDefined H := by
  let f : Fin n × Fin n → Coordinate (Fin n) := fun ij => Coordinate.entry ij.1 ij.2
  refine ⟨{q | ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
    (∀ y ∈ H, MvPolynomial.eval (fun ij => y.val ij.1 ij.2) p = 0) ∧
      q = MvPolynomial.rename f p}, fun g => ⟨?_, ?_⟩⟩
  · rintro hg q ⟨p, hp, rfl⟩
    rw [MvPolynomial.eval_rename]
    exact hp g hg
  · intro h
    apply hj.1 g
    intro p hp
    have hv := h _ ⟨p, hp, rfl⟩
    rw [MvPolynomial.eval_rename] at hv
    exact hv

variable [Module.Free ℤ Y]

open Langlands.LinearLieGroup MatrixTorusFixingInner in
theorem root_iff_tangent (hj : IsChart H j) (y : Y) :
    IsCurveRoot H j y ↔ y ≠ 0 ∧ ∃ V : Matrix (Fin n) (Fin n) ℂ, V ≠ 0 ∧ Tangent H V ∧
      ∀ z, (j z).val * V = (z (ofAdd y) : ℂ) • (V * (j z).val) := by
  obtain ⟨p, w, hw⟩ := hj.2.2.2.2.2.1
  constructor
  · rintro ⟨hy, u, hinj, hadd, hmem, hpoly, hconj⟩
    let hu : Elliptic.DualModelConstruction.PolyCurve u := ⟨hadd, hpoly⟩
    refine ⟨hy, hu.velocity, hu.velocity_ne_zero hinj, (TangentExp.tangent_iff hj.1).mpr ?_, ?_⟩
    · intro z
      rw [show TangentExp.curve hu.velocity z = u z by
        apply Units.ext
        rw [TangentExp.curve_val,hu.val_eq_exp]]
      exact hmem z
    · intro z
      have hc := Langlands.Endoscopy.Cover.RootsForward.velocity_conj hu (j z) _ (hconj z)
      have hm := congrArg (fun A => A * (j z).val) hc
      simpa only [Matrix.smul_mul, Matrix.mul_assoc, show ((j z)⁻¹).val * (j z).val = 1 from (j z).inv_val, mul_one] using hm
  · rintro ⟨hy, V, hV, ht, hc⟩
    apply isCurveRoot_of_commutator j hj.polynomial hw (V := V) _ hV hy
    · apply commutator_torusLie_of_conj j hw
      intro z
      change (j z).val * V * ((j z)⁻¹).val = _
      rw [hc, Matrix.smul_mul, Matrix.mul_assoc, show (j z).val * ((j z)⁻¹).val = 1 from (j z).val_inv, mul_one]
    · rw [mem_lieAlgebra_iff]
      intro t
      rw [show expUnit _ (t • V) = TangentExp.curve V (t : ℂ) by
        apply Units.ext
        rw [coe_expUnit,TangentExp.curve_val,Complex.coe_smul]]
      exact TangentExp.curve_mem hj.1 ht _

open TorusLattice in
def evalEquiv (d : ℕ) : (Fin d → ℂˣ) ≃* Dual (Fin d → ℤ) :=
  MulEquiv.ofBijective (MonoidHom.mk' (fun z => AddMonoidHom.toMultiplicativeLeft (evaluate z))
    (fun z t => MonoidHom.ext fun a => Eq.trans (congrArg Additive.toMul (evaluate_mul z t a.toAdd)) rfl))
    (AddMonoidHom.toMultiplicativeLeft.bijective.comp ⟨evaluate_injective, evaluate_surjective⟩)

variable [Module.Finite ℤ Y]

open TorusLattice in
omit [Module.Free ℤ Y] [Module.Finite ℤ Y] in
theorem exists_coordinates (hj : IsChart H j) (c : TorusChart j.range) :
    ∃ (v : Dual Y ≃* (Fin c.rank → ℂˣ)) (L : Y ≃ₗ[ℤ] (Fin c.rank → ℤ)),
      (∀ z, (c.coord (v z)).val = j z) ∧
      ∀ y z, torusCharacter (L y) (v z) = (z (ofAdd y) : ℂ) := by
  obtain ⟨p, w, hw⟩ := hj.2.2.2.2.2.1
  obtain ⟨q, a, ha⟩ := MatrixTorusChart.diagonal c
  let E := evalEquiv c.rank
  let l := E.symm.trans c.coord
  let j' : Dual (Fin c.rank → ℤ) →* ComplexGL n := MonoidHom.mk' (fun z => (l z).val)
    (fun a b => congrArg Subtype.val (map_mul l a b))
  have hj' : Function.Injective j' := Subtype.val_injective.comp l.injective
  have hd (z) : (q * j' z * q⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (a i)) : ℂ)) := by
    obtain ⟨t,rfl⟩ := E.surjective z
    change (q * (c.coord (E.symm (E t))).val * q⁻¹).val = _
    rw [E.symm_apply_apply, ha, MatrixClosure.diagUnit_val]
    rfl
  have hr (t) : t ∈ j'.range ↔ 1 * t * (1 : ComplexGL n)⁻¹ ∈ j.range := by
    rw [inv_one, one_mul, mul_one]
    constructor
    · rintro ⟨z,rfl⟩
      exact (l z).property
    · intro ht
      obtain ⟨z,hz⟩ := l.surjective ⟨t, ht⟩
      exact ⟨z,congrArg Subtype.val hz⟩
  obtain ⟨L,hL⟩ := exists_latticeEquiv_of_conj j' j hj' hj.2.2.2.1 q p a w hd hw 1 hr
  let b : Dual Y ≃* Dual (Fin c.rank → ℤ) :=
    { toFun := fun z => z.comp L.toAddMonoidHom.toMultiplicative
      invFun := fun z => z.comp L.symm.toAddMonoidHom.toMultiplicative
      left_inv := fun z => MonoidHom.ext fun x => congrArg (fun y => z (ofAdd y)) (L.apply_symm_apply x.toAdd)
      right_inv := fun z => MonoidHom.ext fun x => congrArg (fun y => z (ofAdd y)) (L.symm_apply_apply x.toAdd)
      map_mul' := fun _ _ => rfl }
  refine ⟨b.trans E.symm, L.symm.toIntLinearEquiv, fun z => ?_, fun y z => ?_⟩
  · have hz := hL z
    rw [one_mul, inv_one, mul_one] at hz
    exact hz
  · change torusCharacter (L.symm y) (E.symm (b z)) = _
    rw [← evaluate_val]
    change ((E (E.symm (b z))) (ofAdd (L.symm y)) : ℂ) = _
    rw [E.apply_symm_apply]
    change (z (ofAdd (L (L.symm y))) : ℂ) = _
    rw [L.apply_symm_apply]


open scoped CategoryTheory.MonObj
local notation "CBase" => Spec (CommRingCat.of ℂ)

/-- A closed realization with the point, character and root identifications in the original
coordinates. The Weyl action is by pullback along inverse conjugation. -/
structure Model (H : Subgroup (ComplexGL n)) (j : Dual Y →* ComplexGL n) where
  G : GroupScheme CBase
  ρ : MatrixRepresentation G (Fin n)
  hG : IsConnectedReductive G
  hρ : IsClosedSubgroup ρ
  hrange : ρ.rationalMatrix.range = H
  S : CommGroupScheme CBase
  i : S.toGrp ⟶ G
  hS : IsSplitTorus S.toGrp
  hi : IsMaximalTorus i
  hn : ∀ x, x ∈ normalizerPoints i ↔ ρ.rationalMatrix x ∈ Subgroup.normalizer (j.range : Set _)
  e : Dual Y ≃* rationalPoints S.toGrp
  X : Y ≃ₗ[ℤ] characterLattice S
  he : ∀ z, ρ.rationalMatrix (rationalPoints.map i (e z)) = j z
  hX : ∀ y z, rationalCharacterEval ((rationalCharacters.equivCharacterLattice S).symm
    (X y)) (e z) = z (ofAdd y)
  hroot : haveI := hG.isAffineHom
          ∀ y, IsCurveRoot H j y ↔ X y ∈ GroupScheme.roots i
  action : haveI : IsClosedImmersion i.hom.hom.left := hi.2.1
    ∀ (u : normalizerPoints i) (y : Y) (z z' : Dual Y),
    ρ.rationalMatrix u.val * j z' = j z * ρ.rationalMatrix u.val →
    z (ofAdd (X.symm (weylAction i u (X y)))) = z' (ofAdd y)

set_option maxHeartbeats 800000 in
theorem IsChart.model (hj : IsChart H j) : Nonempty (Model H j) := by
  obtain ⟨p,w,hw⟩ := hj.2.2.2.2.2.1
  have ht := isMaximalMatrixTorus_of_centralizer (isMatrixTorus_range
    (Module.finBasis ℤ Y) j p w hw) hj.2.2.2.2.2.2
  obtain ⟨⟨c⟩,hle,hmax⟩ := isMaximalMatrixTorus_iff_chart.mp ht
  obtain ⟨v,L,hv,hL⟩ := exists_coordinates hj c
  obtain ⟨G,ρ,hG,hρ,hrange,ht'⟩ := matrixScheme H hj.reductive hj.neutral
  obtain ⟨S,i,hS,hi',hm,hn,e,X,he,hX⟩ := ht' j.range c hle
  have hi := hm hmax
  have := hG.isAffineHom
  have : IsClosedImmersion i.hom.hom.left := hi.2.1
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  have : Mono ρ.hom.hom := Over.mono_of_mono_left _
  have hr := (matrixRootScheme H _ c G ρ hG hρ hrange S i hS hi' e X he hX).1
  refine ⟨G,ρ,hG,hρ,hrange,S,i,hS,hi,fun x => (hn x).1,v.trans e,L.trans X,
    fun z => (he (v z)).trans (hv z),fun y z => Units.ext ((hX _ _).trans (hL y z)),?_,?_⟩
  · intro y
    rw [LinearEquiv.trans_apply,← hr,root_iff_tangent hj,IsRoot,map_ne_zero_iff L L.injective]
    refine and_congr_right fun _ => exists_congr fun V => and_congr_right fun _ =>
      and_congr_right fun _ => ?_
    rw [v.surjective.forall]
    simp only [hv,hL]
  · intro u y z z' h
    apply Units.ext
    rw [← hL,← hL]
    change torusCharacter (L (L.symm (X.symm (weylAction i u (X (L y)))))) _ = _
    rw [LinearEquiv.apply_symm_apply]
    apply MatrixWeyl.action_eval i ρ c e he X hX u (L y) (v z) (v z')
    rwa [hv,hv]

end Langlands.Group.MatrixTorusExtension
