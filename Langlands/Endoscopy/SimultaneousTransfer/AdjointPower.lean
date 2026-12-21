import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjection
import Langlands.Endoscopy.SimultaneousTransfer.StableConvergence
import Langlands.GroupScheme.InnerAutomorphismHom

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme

universe u
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Iteration of the conjugation automorphism at a twisted point. -/
def adjointPower (θ : G ≅ G) (p : rationalPoints G) (n : ℕ) : G ≅ G :=
  (fun e : G ≅ G => e ≪≫ adjointAt θ p)^[n] (Iso.refl G)

namespace adjointPower

private theorem translate (θ : G ≅ G) (p : rationalPoints G) (n : ℕ) :
    ∃ q : rationalPoints G, (adjointPower θ p n).hom =
      ((fun e : G ≅ G => e ≪≫ θ)^[n] (Iso.refl G)).hom ≫ (G.innerIso q).hom := by
  induction n with
  | zero =>
    refine ⟨1, ?_⟩
    rw [innerIso_one_hom, Category.comp_id]
    rfl
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨p * (q ≫ θ.hom.hom.hom), ?_⟩
    rw [show adjointPower θ p (n + 1) = adjointPower θ p n ≪≫ adjointAt θ p from
      Function.iterate_succ_apply' _ _ _, Iso.trans_hom, hq, adjointAt, Iso.trans_hom,
      Function.iterate_succ_apply', Iso.trans_hom, innerIso_mul_hom,
      Category.assoc, ← Category.assoc (G.innerIso q).hom, innerIso_hom_comp]
    simp only [Category.assoc]

theorem exists_inner {θ : G ≅ G} (hθ : FiniteGeometricOuterOrder θ) (p : rationalPoints G) :
    ∃ n : ℕ, 0 < n ∧ GeometricallyInner (adjointPower θ p n) := by
  let b := GroupScheme.baseChange (toAlgebraicClosure F)
  obtain ⟨n, hn, t, ht⟩ := hθ
  obtain ⟨q, hq⟩ := translate θ p n
  have he (m : ℕ) : b.map ((fun e : G ≅ G => e ≪≫ θ)^[m] (Iso.refl G)).hom =
      ((fun e : b.obj G ≅ b.obj G => e ≪≫ b.mapIso θ)^[m] (Iso.refl _)).hom := by
    induction m with
    | zero => exact b.map_id _
    | succ m ih =>
      rw [Function.iterate_succ_apply', Iso.trans_hom, Functor.map_comp, ih,
        Function.iterate_succ_apply', Iso.trans_hom, Functor.mapIso_hom]
  refine ⟨n, hn, baseChangeBasePoint (toAlgebraicClosure F) G q * t, Iso.ext ?_⟩
  change b.map (adjointPower θ p n).hom = _
  rw [hq, Functor.map_comp, he, show (fun e : b.obj G ≅ b.obj G => e ≪≫ b.mapIso θ)^[n]
    (Iso.refl _) = _ from ht, innerIso_mul_hom, baseChange_innerIso_hom]

private theorem restrict_power {K : Type u} [Field K]
    {H J : GroupScheme (Spec (CommRingCat.of K))} {i : H ⟶ J} {e : H ≅ H} {a : J ≅ J}
    (h : i ≫ a.hom = e.hom ≫ i) (n : ℕ) :
    i ≫ ((fun s : J ≅ J => s ≪≫ a)^[n] (Iso.refl J)).hom =
      ((fun s : H ≅ H => s ≪≫ e)^[n] (Iso.refl H)).hom ≫ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Iso.trans_hom,
      Iso.trans_hom, ← Category.assoc, ih, Category.assoc, h, Category.assoc]

theorem semisimple {θ : G ≅ G} {p : rationalPoints G} (hp : TwistedSemisimple θ p)
    (n : ℕ) : TwistedSemisimple (adjointPower θ p n) 1 := by
  let b := GroupScheme.baseChange (toAlgebraicClosure F)
  let a := b.mapIso (adjointAt θ p)
  have he (m : ℕ) : b.map (adjointPower θ p m).hom =
      ((fun s => s ≪≫ a)^[m] (Iso.refl _)).hom := by
    induction m with
    | zero => exact b.map_id _
    | succ m ih =>
      rw [show adjointPower θ p (m + 1) = adjointPower θ p m ≪≫ adjointAt θ p from
        Function.iterate_succ_apply' _ _ _, Iso.trans_hom, Functor.map_comp, ih,
        Function.iterate_succ_apply', Iso.trans_hom]
      rfl
  obtain ⟨B, T, i, j, hij, e, d, hi, hj⟩ := hp
  refine ⟨B, T, i, j, hij, (fun s => s ≪≫ e)^[n] (Iso.refl _),
    (fun s => s ≪≫ d)^[n] (Iso.refl _), ?_, ?_⟩
  · change i ≫ b.map (adjointAt (adjointPower θ p n) 1).hom = _
    rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id, he]
    exact restrict_power hi n
  · change j ≫ b.map (adjointAt (adjointPower θ p n) 1).hom = _
    rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id, he]
    exact restrict_power hj n

theorem differential [IsAffineHom G.X.hom] (θ : G ≅ G) (p : rationalPoints G) (n : ℕ) :
    adjointDifferential (adjointPower θ p n) 1 = adjointDifferential θ p ^ n := by
  unfold adjointDifferential
  rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id]
  ext1 x
  induction n with
  | zero =>
    rw [pow_zero, Module.End.one_apply]
    apply Additive.toMul.injective
    apply Subtype.ext
    exact Category.comp_id x.toMul.val
  | succ n ih =>
    rw [show adjointPower θ p (n + 1) = adjointPower θ p n ≪≫ adjointAt θ p from
      Function.iterate_succ_apply' _ _ _, pow_succ', Module.End.mul_apply, ← ih]
    apply Additive.toMul.injective
    apply Subtype.ext
    exact (Category.assoc x.toMul.val (adjointPower θ p n).hom.hom.hom
      (adjointAt θ p).hom.hom.hom).symm

end adjointPower

private theorem displacement_of_power [CharZero F] {V : Type u} [AddCommGroup V] [Module F V]
    (a : Module.End F V) {n : ℕ} (hn : 0 < n)
    (h : ∀ x, (LinearMap.id - a ^ n : Module.End F V) ((LinearMap.id - a ^ n : Module.End F V) x) = 0 →
      (LinearMap.id - a ^ n : Module.End F V) x = 0)
    (x : V) (hx : (LinearMap.id - a : Module.End F V) ((LinearMap.id - a : Module.End F V) x) = 0) :
    (LinearMap.id - a : Module.End F V) x = 0 := by
  let y := x - a x
  have hy : a y = y := (sub_eq_zero.mp (show y - a y = 0 from hx)).symm
  have fix (m : ℕ) : (a ^ m) y = y := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, hy]
  have step (m : ℕ) : (LinearMap.id - a ^ m : Module.End F V) x = (m : F) • y := by
    induction m with
    | zero => simp
    | succ m ih =>
      change x - (a ^ m) x = _ at ih
      change x - (a ^ (m + 1)) x = _
      rw [Nat.cast_succ, add_smul, one_smul, ← ih, pow_succ', Module.End.mul_apply]
      have e := congrArg a ih
      rw [map_sub, map_smul, hy, ← ih] at e
      rw [← e, show y = x - a x from rfl]
      abel
  have hz := h x (by
    rw [step n, map_smul, LinearMap.sub_apply, LinearMap.id_apply, fix n, sub_self, smul_zero])
  rw [step n] at hz
  exact (smul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

variable [CharZero F] [IsAffineHom G.X.hom] {θ : G ≅ G} {p : rationalPoints G}

/-- The displacement at a semisimple point has no nontrivial Jordan block at zero. -/
theorem TwistedSemisimple.ker_displacement (hp : TwistedSemisimple θ p)
    (hG : IsConnectedReductive G) (hθ : FiniteGeometricOuterOrder θ)
    (x : Additive (lieKernel G F))
    (hx : (LinearMap.id - adjointDifferential θ p : Module.End F (Additive (lieKernel G F))) ((LinearMap.id - adjointDifferential θ p : Module.End F (Additive (lieKernel G F))) x) = 0) :
    (LinearMap.id - adjointDifferential θ p : Module.End F (Additive (lieKernel G F))) x = 0 := by
  obtain ⟨n, hn, hi⟩ := adjointPower.exists_inner hθ p
  have he := sub_adjointDifferential_of_twistedSemisimple hG hi (adjointPower.semisimple hp n)
  rw [adjointPower.differential] at he
  exact displacement_of_power _ hn he x hx

omit [CharZero F] in
private theorem det_of_displacement {V : Type u} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (a : Module.End F V)
    (h : ∀ x, (LinearMap.id - a : Module.End F V) ((LinearMap.id - a : Module.End F V) x) = 0 →
      (LinearMap.id - a : Module.End F V) x = 0) :
    movingDet a ≠ 0 := by
  let b := LinearMap.id - a
  let K := LinearMap.ker b
  have hk : K ≤ K.comap b := by
    intro x hx
    change b x ∈ K
    rw [LinearMap.mem_ker.mp hx]
    exact K.zero_mem
  change (K.mapQ K b hk).det ≠ 0
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff]
  apply eq_bot_iff.mpr
  intro z hz
  obtain ⟨x, rfl⟩ := K.mkQ_surjective z
  have e : K.mkQ (b x) = 0 := LinearMap.mem_ker.mp hz
  have hx : b (b x) = 0 := LinearMap.mem_ker.mp ((Submodule.Quotient.mk_eq_zero K).mp e)
  exact (Submodule.Quotient.mk_eq_zero K).mpr (LinearMap.mem_ker.mpr (h x hx))

variable [LocallyOfFiniteType G.X.hom]

theorem TwistedSemisimple.movingDet_ne_zero (hp : TwistedSemisimple θ p)
    (hG : IsConnectedReductive G) (hθ : FiniteGeometricOuterOrder θ) :
    movingDet (adjointDifferential θ p) ≠ 0 :=
  det_of_displacement _ (hp.ker_displacement hG hθ)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem TwistedSemisimple.sqrtDiscriminant_ne_zero (hp : TwistedSemisimple θ p)
    (hG : IsConnectedReductive G) (hθ : FiniteGeometricOuterOrder θ) :
    sqrtDiscriminant θ p ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    ((LocalField.residueNormalizedAbsoluteValue F).pos (hp.movingDet_ne_zero hG hθ))).ne'

theorem Source.discriminant_ne_zero [IsAffine G.X.left] (D : Source θ) (r : Regular θ) :
    sqrtDiscriminant θ r.val ≠ 0 :=
  (D.model r).semisimple.sqrtDiscriminant_ne_zero D.reductive D.finiteOrder

theorem Auxiliary.discriminant_ne_zero {J : GroupScheme (Spec (CommRingCat.of F))}
    {φ : J ≅ J} (E : Auxiliary θ φ) (r : Regular φ) :
    sqrtDiscriminant θ (E.project r.val) ≠ 0 :=
  (twistedSemisimple_project E r.val r.property.some.semisimple).sqrtDiscriminant_ne_zero
    E.downstairs.isConnectedReductive E.innerDown.finiteGeometricOuterOrder

end Langlands.Endoscopy.SimultaneousTransfer
