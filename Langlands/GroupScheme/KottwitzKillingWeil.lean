import Langlands.GroupScheme.KottwitzKillingWeilStatement
import Langlands.GroupScheme.WeilNormOneLie
import Langlands.GroupScheme.WeilNormOneComparison
import Langlands.GroupScheme.KottwitzKillingDivision
import Langlands.GroupScheme.LocalGroupIsoKilling
import Langlands.GroupScheme.Lie.Functoriality

/-! # Ambient Killing forms for matching Weil restrictions -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Opposite Module
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme
open CentralSimple CentralSimpleUnits GaloisCocycle KottwitzHilbert
open scoped Lie.FieldLie
namespace KottwitzKillingWeil

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

private abbrev test (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] :=
  (algSpec (CommRingCat.of k)).map
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k Ω (DualNumber Ω))).op

section Differential
variable {P Q : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom P.X.hom] [IsAffineHom Q.X.hom]
  [LocallyOfFiniteType P.X.hom] [LocallyOfFiniteType Q.X.hom]

local notation "B" => baseChange (algebraBaseMap k Ω)

private theorem differential (φ : LocalGroupIso P Q (cover k Ω)) :
    ∃ F : Ω ⊗[k] Additive (lieKernel P k) ≃ₗ⁅Ω⁆ Ω ⊗[k] Additive (lieKernel Q k),
      ∀ z, (Lie.kernelScalarExtension Q Ω (F z)).toMul.val =
        φ.toFun (test k Ω) (Lie.kernelScalarExtension P Ω z).toMul.val := by
  have : IsAffineHom ((B).obj P).X.hom := by
    change IsAffineHom (Limits.pullback.snd P.X.hom (algebraBaseMap k Ω))
    infer_instance
  have : IsAffineHom ((B).obj Q).X.hom := by
    change IsAffineHom (Limits.pullback.snd Q.X.hom (algebraBaseMap k Ω))
    infer_instance
  let e : (B).obj P ≅ (B).obj Q := φ.toBaseChangeIso
  let u := Lie.kernelBaseChangeLieEquiv k Ω P
  let v := Lie.kernelBaseChangeLieEquiv k Ω Q
  let s := Lie.kernelScalarExtensionLieEquiv P Ω
  let t := Lie.kernelScalarExtensionLieEquiv Q Ω
  let d := lieKernelLieEquivOfIso e Ω
  refine ⟨(((s.trans u.symm).trans d).trans v).trans t.symm, ?_⟩
  intro z
  change (t (t.symm (v (d (u.symm (s z)))))).toMul.val =
    φ.toFun (test k Ω) (s z).toMul.val
  rw [t.apply_symm_apply]
  generalize s z = x
  obtain ⟨y, rfl⟩ := u.surjective x
  change (v (d (u.symm (u y)))).toMul.val = φ.toFun (test k Ω) (u y).toMul.val
  rw [u.symm_apply_apply]
  let T := (algSpec (CommRingCat.of Ω)).obj (op (CommAlgCat.of Ω (DualNumber Ω)))
  let a := (Lie.affineBaseTestIso k Ω (DualNumber Ω)).inv
  change a ≫ baseChangePointsEquiv (cover k Ω).hom Q T
    (y.toMul.val ≫ φ.toBaseChangeIso.hom.hom.hom) =
    φ.toFun (test k Ω) (a ≫ baseChangePointsEquiv (cover k Ω).hom P T y.toMul.val)
  erw [φ.toBaseChangeIso_hom_points, ← φ.naturality]
  have ha : a ≫ LocalGroupIso.baseChangeTestPoint (U := cover k Ω) T = test k Ω := by
    apply Over.OverMorphism.ext
    exact Category.id_comp _
  erw [ha]

private theorem scalar_target (i : P ⟶ Q) (z : Ω ⊗[k] Additive (lieKernel P k)) :
    Lie.kernelScalarExtension Q Ω ((Lie.targetMapLinear i k).baseChange Ω z) =
      Lie.targetMapLinear i Ω (Lie.kernelScalarExtension P Ω z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a x => rw [LinearMap.baseChange_tmul, Lie.kernelScalarExtension_tmul,
      Lie.kernelScalarExtension_tmul, map_smul, lieKernelHomLinear_map]

end Differential

private theorem eps_injective {A : Type u} [Ring A] [Algebra k A] :
    Function.Injective (fun z : Ω ⊗[k] A => 1 + (DualNumber.eps : DualNumber Ω) •
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k Ω (DualNumber Ω)) (AlgHom.id k A) z) := by
  let π := TensorProduct.map ((TrivSqZeroExt.sndHom Ω Ω).restrictScalars k) (LinearMap.id (R := k) (M := A))
  have h (z : Ω ⊗[k] A) : π ((DualNumber.eps : DualNumber Ω) •
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k Ω (DualNumber Ω)) (AlgHom.id k A) z) = z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add]
      refine Eq.trans (congrArg π (smul_add (DualNumber.eps : DualNumber Ω) (_ : DualNumber Ω ⊗[k] A) _)) ?_
      rw [map_add, hx, hy]
    | tmul a x =>
      rw [Algebra.TensorProduct.map_tmul, TensorProduct.smul_tmul', TensorProduct.map_tmul]
      change TrivSqZeroExt.snd ((DualNumber.eps : DualNumber Ω) * algebraMap Ω (DualNumber Ω) a) ⊗ₜ[k] x = _
      change (0 * (0 : Ω) + 1 * a) ⊗ₜ[k] x = _
      rw [one_mul, zero_mul, zero_add]
  intro x y hxy
  exact (h x).symm.trans ((congrArg π (add_left_cancel hxy)).trans (h y))

section Matching
variable {P Q G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom P.X.hom] [IsAffineHom Q.X.hom]
  [LocallyOfFiniteType P.X.hom] [LocallyOfFiniteType Q.X.hom]
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

private theorem match_diff (i : Q ⟶ G) (j : P ⟶ H) (φ : LocalGroupIso P Q (cover k Ω))
    (ψ : LocalGroupIso H G (cover k Ω))
    (hm : ∀ {U : Over (Spec (CommRingCat.of k))} (a : U ⟶ cover k Ω) (x : U ⟶ P.X),
      φ.toFun a x ≫ i.hom.hom = ψ.toFun a (x ≫ j.hom.hom))
    (d : Ω ⊗[k] Additive (lieKernel P k) ≃ₗ⁅Ω⁆ Ω ⊗[k] Additive (lieKernel Q k))
    (hd : ∀ z, (Lie.kernelScalarExtension Q Ω (d z)).toMul.val =
      φ.toFun (test k Ω) (Lie.kernelScalarExtension P Ω z).toMul.val) :
    ∃ F : Ω ⊗[k] Additive (lieKernel H k) ≃ₗ⁅Ω⁆ Ω ⊗[k] Additive (lieKernel G k),
      ∀ z, (Lie.targetMapLinear i k).baseChange Ω (d z) =
        F ((Lie.targetMapLinear j k).baseChange Ω z) := by
  obtain ⟨F, hF⟩ := differential ψ
  refine ⟨F, fun z => ?_⟩
  apply (Lie.kernelScalarExtension G Ω).injective
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [hF, scalar_target, scalar_target, lieKernelHomLinear_val, lieKernelHomLinear_val, hd, hm]

end Matching

section Coordinates
variable {E A B : Type u} [Field E] [Algebra k E] [FiniteDimensional k E]
    [Ring A] [Algebra E A] [Algebra k A] [IsScalarTower k E A]
    [FiniteDimensional E A] [Algebra.IsCentral E A] [IsSimpleRing A]
    [Ring B] [Algebra E B] [Algebra k B] [IsScalarTower k E B]
    [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]

local notation "P" => AffineWeil.groupScheme k E (normOne E A)
local notation "Q" => AffineWeil.groupScheme k E (normOne E B)
local notation "S" => LinearMap.ker (reducedTraceLinear E B)
local notation "T" => LinearMap.ker (reducedTraceLinear E A)
local instance : IsAffineHom (P).X.hom := isAffineHom_of_isAffine _
local instance : IsAffineHom (Q).X.hom := isAffineHom_of_isAffine _

private theorem coordinates (e : Ω ⊗[k] A ≃ₐ[Ω] Ω ⊗[k] B)
    (φ : LocalGroupIso P Q (cover k Ω))
    (c : DualNumber Ω ⊗[k] A ≃ₐ[DualNumber Ω] DualNumber Ω ⊗[k] B)
    (hc : ∀ x : A, c (1 ⊗ₜ[k] x) = Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom k Ω (DualNumber Ω)) (AlgHom.id k B) (e (1 ⊗ₜ[k] x)))
    (hp : ∀ x, weilNormOneTensor k E B (DualNumber Ω) (φ.toFun (test k Ω) x) =
      c (weilNormOneTensor k E A (DualNumber Ω) x))
    (d : Ω ⊗[k] Additive (lieKernel P k) ≃ₗ⁅Ω⁆ Ω ⊗[k] Additive (lieKernel Q k))
    (hd : ∀ z, (Lie.kernelScalarExtension Q Ω (d z)).toMul.val =
      φ.toFun (test k Ω) (Lie.kernelScalarExtension P Ω z).toMul.val) :
    ∃ (a : Additive (lieKernel P k) ≃ₗ[k] T) (b : Additive (lieKernel Q k) ≃ₗ[k] S),
      (∀ x y, (b ⁅x, y⁆).val = (b x).val * (b y).val - (b y).val * (b x).val) ∧
      ∀ x, (((S).subtype.restrictScalars k).comp b.toLinearMap).baseChange Ω (d (1 ⊗ₜ[k] x)) =
        e (1 ⊗ₜ[k] (a x).val) := by
  obtain ⟨a, _, ha⟩ := weilNormOneLie k E A
  obtain ⟨b, hb, hb'⟩ := weilNormOneLie k E B
  refine ⟨a, b, hb, fun x => ?_⟩
  apply eps_injective
  dsimp only
  rw [← hb', hd, hp, ha]
  change c (1 + (DualNumber.eps : DualNumber Ω) • ((1 : DualNumber Ω) ⊗ₜ[k] (a x).val)) = _
  rw [map_add, map_one, map_smul c (DualNumber.eps : DualNumber Ω), hc]

end Coordinates

section Algebra
variable {E B V : Type u} [Field E] [Ring B] [Algebra E B] [FiniteDimensional E B]
    [Algebra.IsCentral E B] [IsSimpleRing B]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]

private theorem trace_zero_one (hn : reducedDegree E B = 1) :
    Subsingleton (LinearMap.ker (reducedTraceLinear E B)) := by
  have h : finrank E B = 1 := by rw [finrank_eq_reducedDegree_mul_self E B, hn, one_mul]
  have h1 : reducedTraceLinear E B 1 = 1 := by
    apply (algebraMap E (finiteGaloisSplittingField E B)).injective
    rw [algebraMap_reducedTraceLinear E B (finiteGaloisSplittingChart E B),
      ← Algebra.TensorProduct.one_def, map_one, Matrix.trace_one, Fintype.card_fin,
      hn, Nat.cast_one, map_one]
  have hz (x : LinearMap.ker (reducedTraceLinear E B)) : x.val = 0 := by
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (1 : B) one_ne_zero).mp h x.val
    have hx : reducedTraceLinear E B x.val = 0 := x.property
    rw [← ha, map_smul, h1, smul_eq_mul, mul_one] at hx
    rw [← ha, hx, zero_smul]
  exact ⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩

private theorem trace_equiv [CharZero E] (f : B ≃ₐ[E] End E V)
    (hn : finrank E V = reducedDegree E B) :
    ∃ r : LinearMap.ker (reducedTraceLinear E B) ≃ₗ[E] LinearMap.ker (LinearMap.trace E V),
      ∀ x, (r x).val = f x.val := by
  let g := (LinearMap.trace E V).comp f.toLinearMap
  have hg (x y : B) : g (x * y) = g (y * x) := by
    change LinearMap.trace E V (f (x * y)) = LinearMap.trace E V (f (y * x))
    rw [map_mul f, map_mul f, LinearMap.trace_mul_comm]
  have h1 : g 1 = (reducedDegree E B : E) := by
    change LinearMap.trace E V (f 1) = _
    rw [map_one, LinearMap.trace_one, hn]
  have ht (x : B) : LinearMap.trace E V (f x) = reducedTraceLinear E B x := by
    have he := reducedDegree_mul_eq_mul_reducedTrace E B g hg x
    rw [h1] at he
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (reducedDegree_pos E B).ne') he
  refine ⟨{ toFun := fun x => ⟨f x.val, (ht x.val).trans x.property⟩
            invFun := fun y => ⟨f.symm y.val, show reducedTraceLinear E B (f.symm y.val) = 0 by
              rw [← ht, f.apply_symm_apply]; exact y.property⟩
            left_inv := fun x => Subtype.ext (f.symm_apply_apply x.val)
            right_inv := fun y => Subtype.ext (f.apply_symm_apply y.val)
            map_add' := fun x y => Subtype.ext (map_add f x.val y.val)
            map_smul' := fun a x => Subtype.ext (map_smul f a x.val) }, fun _ => rfl⟩

end Algebra

private theorem zero_forms {X Y G H : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] [Subsingleton X] [Subsingleton Y]
    [LieRing G] [LieAlgebra k G] [LieRing H] [LieAlgebra k H]
    (i : X →ₗ[k] G) (j : Y →ₗ[k] H) :
    TraceDecomposition 0 (fun x => killingForm k G (i x) (i x))
      (fun y => killingForm k H (j y) (j y)) := by
  have hx : (fun x => killingForm k G (i x) (i x)) = fun _ : X => (0 : k) := by
    funext x
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  have hy : (fun y => killingForm k H (j y) (j y)) = fun _ : Y => (0 : k) := by
    funext y
    rw [Subsingleton.elim y 0, map_zero, map_zero]
  rw [hx, hy]
  exact (TraceDecomposition.same (fun _ : X => (0 : k))).change (LinearEquiv.refl k X)
    (LinearEquiv.ofSubsingleton Y X)

section Transfer
variable {E B D V X Y G H : Type u} [CharZero k] [Field E] [CharZero E] [Algebra k E]
    [FiniteDimensional k E] [Ring B] [Algebra E B] [Algebra k B] [IsScalarTower k E B]
    [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]
    [DivisionRing D] [Algebra E D] [Algebra k D] [IsScalarTower k E D]
    [FiniteDimensional E D] [Algebra.IsCentral E D]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module k V] [IsScalarTower k E V]
    [LieRing X] [LieAlgebra k X] [LieRing Y] [LieAlgebra k Y]
    [LieRing G] [LieAlgebra k G] [FiniteDimensional k G]
    [LieRing H] [LieAlgebra k H] [FiniteDimensional k H]

local notation "S" => LinearMap.ker (reducedTraceLinear E B)
local notation "T" => LinearMap.ker (reducedTraceLinear E D)
local notation "U" => LinearMap.ker (LinearMap.trace E V)

private theorem transfer (f : B ≃ₐ[E] End E V) (hn : finrank E V = reducedDegree E D)
    (hn' : reducedDegree E D = reducedDegree E B)
    (e : Ω ⊗[k] D ≃ₐ[Ω] Ω ⊗[k] B)
    (he : ∀ a : E, e (1 ⊗ₜ[k] algebraMap E D a) = 1 ⊗ₜ[k] algebraMap E B a)
    (a : Y ≃ₗ[k] T) (b : X ≃ₗ[k] S)
    (hb : ∀ x y, (b ⁅x, y⁆).val = (b x).val * (b y).val - (b y).val * (b x).val)
    (i : X →ₗ[k] G) (j : Y →ₗ[k] H) (hi : Function.Injective i)
    (hib : ∀ x y, i ⁅x, y⁆ = ⁅i x, i y⁆)
    (d : Ω ⊗[k] Y ≃ₗ⁅Ω⁆ Ω ⊗[k] X) (F : Ω ⊗[k] H ≃ₗ⁅Ω⁆ Ω ⊗[k] G)
    (hd : ∀ x, (((S).subtype.restrictScalars k).comp b.toLinearMap).baseChange Ω
      (d (1 ⊗ₜ[k] x)) = e (1 ⊗ₜ[k] (a x).val))
    (hF : ∀ z, i.baseChange Ω (d z) = F (j.baseChange Ω z)) :
    TraceDecomposition (reducedDegree E D - 1)
      (fun x => killingForm k G (i x) (i x)) (fun y => killingForm k H (j y) (j y)) := by
  by_cases h : reducedDegree E D = 1
  · have : Subsingleton (T) := trace_zero_one h
    have : Subsingleton (S) := trace_zero_one (hn'.symm.trans h)
    have : Subsingleton X := b.injective.subsingleton
    have : Subsingleton Y := a.injective.subsingleton
    rw [h]
    exact zero_forms i j
  have hv : 1 < finrank E V := by
    have := reducedDegree_pos E D
    omega
  obtain ⟨r, hr⟩ := trace_equiv f (hn.trans hn')
  let p : X ≃ₗ[k] U := b.trans (r.restrictScalars k)
  have hp (x : X) : (p x).val = f (b x).val := hr _
  let I := i.comp p.symm.toLinearMap
  let J := j.comp a.symm.toLinearMap
  have hi' : Function.Injective I := hi.comp p.symm.injective
  have hb' (x y z : U) (hz : z.val = x.val * y.val - y.val * x.val) : I z = ⁅I x, I y⁆ := by
    change i (p.symm z) = ⁅i (p.symm x), i (p.symm y)⁆
    rw [← hib]
    congr 1
    apply p.injective
    have hx (w : U) : f (b (p.symm w)).val = w.val := by rw [← hp, p.apply_symm_apply]
    apply Subtype.ext
    rw [p.apply_symm_apply, hp, hb, map_sub, map_mul f, map_mul f, hx, hx, hz]
  let g : Ω ⊗[k] B ≃ₐ[Ω] Ω ⊗[k] End E V :=
    Algebra.TensorProduct.congr AlgEquiv.refl (f.restrictScalars k)
  have hg (t : E) : (e.trans g) (1 ⊗ₜ[k] algebraMap E D t) = 1 ⊗ₜ[k] algebraMap E (End E V) t := by
    rw [AlgEquiv.trans_apply, he]
    change (1 : Ω) ⊗ₜ[k] f (algebraMap E B t) = _
    rw [f.commutes]
  let m := ((S).subtype.restrictScalars k).comp b.toLinearMap
  have h₁ (w : Ω ⊗[k] X) : ((U).subtype.restrictScalars k).baseChange Ω
      (p.toLinearMap.baseChange Ω w) = g (m.baseChange Ω w) := by
    induction w using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul t x =>
      change t ⊗ₜ[k] (p x).val = t ⊗ₜ[k] f (b x).val
      rw [hp]
  have h₂ (w : Ω ⊗[k] X) : I.baseChange Ω (p.toLinearMap.baseChange Ω w) = i.baseChange Ω w := by
    induction w using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul t x =>
      change t ⊗ₜ[k] i (p.symm (p x)) = t ⊗ₜ[k] i x
      rw [p.symm_apply_apply]
  have hz (x : T) : ∃ z : Ω ⊗[k] U,
      ((U).subtype.restrictScalars k).baseChange Ω z = (e.trans g) (1 ⊗ₜ[k] x.val) ∧
      I.baseChange Ω z = F (1 ⊗ₜ[k] J x) := by
    refine ⟨p.toLinearMap.baseChange Ω (d (1 ⊗ₜ[k] a.symm x)), ?_, ?_⟩
    · rw [h₁, show m.baseChange Ω (d (1 ⊗ₜ[k] a.symm x)) = _ from hd _, a.apply_symm_apply]
      rfl
    · rw [h₂, hF]
      rfl
  have ht := (kottwitzKillingDivision hn hv I J hi' hb' (e.trans g) F hg hz).change p a
  simpa only [Function.comp_def, I, J, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] using ht

end Transfer

end KottwitzKillingWeil
open KottwitzKillingWeil

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
/-- The center-preserving comparison realizes the transferred trace decomposition
on every matching pair of ambient maps with injective split differential. -/
theorem kottwitzKillingWeil : KottwitzKillingWeilStatement.{u} := by
  intro k E Ω D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n _ hn P Q
  have : IsAffineHom P.X.hom := isAffineHom_of_isAffine _
  have : IsAffineHom Q.X.hom := isAffineHom_of_isAffine _
  let B := Matrix (Fin n) (Fin n) E
  have hn' : reducedDegree E D = reducedDegree E B := by
    have h := finrank_eq_reducedDegree_mul_self E B
    rw [show finrank E B = n * n by simp [B, finrank_matrix]] at h
    exact hn.trans (Nat.mul_self_inj.mp h)
  obtain ⟨e, he⟩ := (relativeNormComparison (k := k) (Ω := Ω) hn').1
  obtain ⟨φ, hφ, ht⟩ := weilNormOneComparison hn' e he
  refine ⟨φ, hφ, ?_⟩
  obtain ⟨c, hc, hp⟩ := ht (DualNumber Ω) (IsScalarTower.toAlgHom k Ω (DualNumber Ω))
  obtain ⟨d, hd⟩ := differential φ
  obtain ⟨a, b, hb, h⟩ := coordinates e φ c hc hp d hd
  intro G H _ _ _ _ i j ψ hi hm
  obtain ⟨F, hF⟩ := match_diff i j φ ψ hm d hd
  let f : B ≃ₐ[E] End E (Fin n → E) := Matrix.toLinAlgEquiv'
  have hv : finrank E (Fin n → E) = reducedDegree E D := by simp [hn]
  have hres := transfer f hv hn' e he a b hb (Lie.targetMapLinear i k) (Lie.targetMapLinear j k)
    hi (Lie.targetMapLinear_lie i) d F h hF
  rw [hn] at hres
  exact hres

end Langlands.GroupScheme
