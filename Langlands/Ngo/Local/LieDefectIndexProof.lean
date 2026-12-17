import Langlands.Ngo.Local.LieDefect
import Langlands.Ngo.Local.CameralArcProof
import Langlands.Ngo.Local.CameralNormalization.Proof
import Langlands.LocalField.TameLaurentCoordinates
import Langlands.Ngo.ToralInvariantFormsBaseChangeProof
import Langlands.Ngo.ToralJacobianProof
import Langlands.Representation.RotationEvaluation
import Langlands.Representation.LatticeSelfDualityProof
import Langlands.CommutativeAlgebra.PowerSeriesIndexProof

/-! # The invariant Lie tensor index of a geometric cameral arc -/

noncomputable section
set_option autoImplicit false

universe u v z t

open scoped TensorProduct
open Module Langlands.Representation Langlands.CommutativeAlgebra
open Langlands.LocalField.TameLaurent
open Langlands.Representation.OrbitProjection

namespace Langlands.Ngo.Local
namespace LieIndex

set_option synthInstance.maxHeartbeats 150000

variable {K : Type u} [Field K] {G : Type t} [Group G]
  {ι : Type v} {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {a : toralInvariants K P →ₐ[K] PowerSeries K}
  {x : toralAlgebra K X →ₐ[K] GeometricClosure K}
  {h : HasFreeOrbit (LaurentSeries K) (toralAction K P) x}

local notation "R" => PowerSeries K
local notation "Ω" => GeometricClosure K
local notation "W" => P.weylGroup

section Branch

variable (π : Inertia K →* G)

/-- Embedding of the integers of the monodromy field in the geometric fibre. -/
def embed : branchIntegers π →ₐ[R] Ω where
  toFun z := branchValue z
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem embed_injective : Function.Injective (embed π) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

end Branch

section Rotation

variable {A N S : Type u} [AddCommGroup A] [Module (PowerSeries K) A]
    [AddCommGroup N] [Module (PowerSeries K) N] [CommRing S] [Algebra (PowerSeries K) S]

/-- A rotation of the parameter acts diagonally on the integral power basis. -/
theorem rotate [Module K N] [IsScalarTower K R N] [Algebra K S] [IsScalarTower K R S]
    {m : ℕ} (d : Basis (Fin m) R N) (j : N →ₗ[R] S) (u : S)
    (hd : ∀ i, j (d i) = u ^ i.val) (σ : S →ₐ[R] S) (ζ : K)
    (hσ : σ u = algebraMap K S ζ * u) :
    ∃ γ : Module.End R N, (∀ z, j (γ z) = σ (j z)) ∧
      ∀ i, γ (d i) = ζ ^ i.val • d i := by
  let γ := d.constr R (fun i => ζ ^ i.val • d i)
  have hb (i) : γ (d i) = ζ ^ i.val • d i := d.constr_basis _ _ i
  refine ⟨γ, ?_, hb⟩
  suffices he : j.comp γ = σ.toLinearMap.comp j from fun z => LinearMap.congr_fun he z
  apply d.ext
  intro i
  change j (γ (d i)) = σ (j (d i))
  rw [hb, LinearMap.map_smul_of_tower, hd, map_pow, hσ, mul_pow, Algebra.smul_def, map_pow]

/-- Descent on the branch is tested on one generator of the inertia image. -/
theorem cyclicProjection [Finite G] (π : Inertia K →* G)
    (ρ : _root_.Representation R G A) (q : A →ₗ[R] N) (j : N → Ω)
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hact : ∀ (τ : Inertia K) z, τ (j (q z)) = j (q (ρ (π τ) z)))
    (hdesc : ∀ F : G → N, (∀ (τ : Inertia K) w, τ (j (F w)) = j (F (π τ * w))) →
      ∃! z, ∀ w, q (ρ w z) = F w)
    (σ : Inertia K) (hs : Subgroup.zpowers (π σ) = π.range)
    (γ : Module.End R N) (hγ : ∀ z, j (γ z) = σ (j z)) :
    OrbitProjection ρ q (π σ) γ := by
  classical
  refine ⟨fun z => hj ((hγ (q z)).trans (hact σ z)), ?_⟩
  intro F hF
  apply hdesc F
  intro τ w
  have hm : π τ ∈ Subgroup.zpowers (π σ) := hs.symm ▸ (show π τ ∈ π.range from ⟨τ, rfl⟩)
  obtain ⟨n, -, hn⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hm)
  have he (z : N) : τ (j z) = (σ ^ n) (j z) := by
    obtain ⟨b, rfl⟩ := hq z
    rw [hact, hact, map_pow π, hn]
  have he' (m : ℕ) : (σ ^ m) (j (F w)) = j (F ((π σ) ^ m * w)) := by
    induction m with
    | zero => rw [pow_zero, pow_zero, one_mul]; rfl
    | succ m ih =>
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, ih, mul_assoc]
      exact (hγ _).symm.trans (congrArg j (hF _))
  exact (he (F w)).trans ((he' n).trans (by rw [hn]))

end Rotation

local instance closureModule (K : Type u) [Field K] : Module (PowerSeries K) (GeometricClosure K) :=
  Algebra.toModule

/-- The evaluation determinant on the invariant lattice squares to `D`
up to the image of a unit of the disc. -/
def HasDisc {A V : Type u} [AddCommGroup A] [Module R A] [Module K A] [IsScalarTower K R A]
    [AddCommGroup V] [Module K V] {n : ℕ}
    (ρ : _root_.Representation R G A) (δ : _root_.Representation K G V)
    (p : A →ₗ[R] Ω) (b : Basis (Fin n) K V) (D : R) : Prop :=
  ∃ (d : Basis (Fin n) R (diagonal ρ δ).invariants) (u : R), IsUnit u ∧
    (evaluationRows d ((tensorEvaluation p b).comp (diagonal ρ δ).invariants.subtype)).det ^ 2 =
      algebraMap R Ω (u * D)

section Target

variable {A V : Type u} [AddCommGroup A] [Module (PowerSeries K) A]
    [Module K A] [IsScalarTower K (PowerSeries K) A]
    [AddCommGroup V] [Module K V] {n : ℕ}

set_option maxHeartbeats 1000000 in
/-- Compute the discriminant of the invariant tensors after normalization,
using their evaluation at the chosen branch. -/
theorem normalizedDet [IsAlgClosed K] [Finite G] (hg : (Nat.card G : K) ≠ 0)
    (π : Inertia K →* G) (ho : IsOpen (π.ker : Set (Inertia K)))
    (ρ : _root_.Representation R G A) (q : A →ₗ[R] branchIntegers π) (hq : Function.Surjective q)
    (hact : ∀ (τ : Inertia K) z, τ (branchValue (q z)) = branchValue (q (ρ (π τ) z)))
    (hdesc : ∀ F : G → branchIntegers π,
      (∀ (τ : Inertia K) w, τ (branchValue (F w)) = branchValue (F (π τ * w))) →
      ∃! z, ∀ w, q (ρ w z) = F w)
    (δ : _root_.Representation K G V) (b : Basis (Fin n) K V)
    (B : V ≃ₗ[K] Dual K V) (hB : ∀ g x y, B (δ g x) (δ g y) = B x y)
    (m : ℕ) (hm : ∀ s, Subgroup.zpowers s = π.range →
      m = finrank K V - finrank K (δ s).fixedSubmodule) :
    HasDisc ρ δ ((embed π).toLinearMap.comp q) b (PowerSeries.X ^ m) := by
  obtain ⟨-, hn, hfin, hrank, -, -, -, hgen⟩ := tameFactorization K G hg π ho
  let e := finrank (LaurentSeries K) (monodromyField π)
  have he : (e : K) ≠ 0 := by unfold e; rwa [hrank]
  let : NeZero (e : K) := ⟨he⟩
  let : NeZero e := ⟨finrank_pos.ne'⟩
  obtain ⟨c⟩ := coordinates K (monodromyField π) he
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K e
  obtain ⟨σ, -, hσ, -⟩ := tameGenerator K e he ζ hζ
  have hrot : ActsBy K σ e ζ := by
    simpa only [Nat.div_self (NeZero.pos e), pow_one] using hσ e (dvd_refl e)
  have hs : Subgroup.zpowers (π σ) = π.range ∧ orderOf (π σ) = e := by
    rw [← hrank] at hgen
    exact hgen σ ζ hζ hrot
  have hp : δ (π σ) ^ e = 1 := by rw [← map_pow, ← hs.2, pow_orderOf_eq_one, map_one]
  obtain ⟨l⟩ := CyclicEigenbasis.nonempty b hζ he hp
  let : Algebra K (branchIntegers π) := Algebra.compHom _ (algebraMap K R)
  let : IsScalarTower K R (branchIntegers π) := IsScalarTower.of_algebraMap_eq' rfl
  have hu : c.u.val ^ e = parameter K := congrArg Subtype.val c.pow_eq
  have hd (i) : (embed π).toLinearMap (c.basis i) = c.u.val ^ i.val :=
    congrArg Subtype.val (c.basis_val i)
  obtain ⟨γ, hγ, hdiag⟩ := rotate c.basis (embed π).toLinearMap c.u.val hd
    (σ.restrictScalars R).toAlgHom ζ (hrot _ hu)
  have hq' := cyclicProjection π ρ q (embed π) (embed_injective π) hq hact hdesc σ hs.1 γ hγ
  rw [hm _ hs.1]
  exact ⟨_, hq'.det_invariantBasis_sq (τ := δ) l c.basis hζ hdiag (embed π).toLinearMap b
    c.u.val hd PowerSeries.X hu B (hB _)⟩

end Target

section Duality

/-- Self-duality for the lattice action identifies it with the Lie action,
and induces a perfect pairing on the Lie representation. -/
theorem duality [Finite W] [Module.Free ℤ X] [Module.Finite ℤ X]
    (hg : (Nat.card W : K) ≠ 0) :
    ∃ B : (K ⊗[ℤ] X) ≃ₗ[K] toralLie K X,
      (∀ w z, B (toralWeightAction K P w z) = toralLieRepresentation K P w (B z)) ∧
      (∀ w z y, B.symm.dualMap (toralLieRepresentation K P w z)
        (toralLieRepresentation K P w y) = B.symm.dualMap z y) := by
  obtain ⟨B, hB⟩ := latticeSelfDuality K W hg X (characterAction P)
  have he (w : W) (z : K ⊗[ℤ] X) :
      B (toralWeightAction K P w z) = toralLieRepresentation K P w (B z) := by
    apply LinearMap.ext
    intro y
    change _ = B z (toralWeightAction K P w⁻¹ y)
    have e : toralWeightAction K P w (toralWeightAction K P w⁻¹ y) = y := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    exact (congrArg (B (toralWeightAction K P w z)) e.symm).trans (hB w z _)
  refine ⟨B, he, ?_⟩
  intro w z y
  obtain ⟨z, rfl⟩ := B.surjective z
  obtain ⟨y, rfl⟩ := B.surjective y
  rw [← he, ← he]
  change B _ (B.symm (B _)) = B _ (B.symm (B _))
  rw [B.symm_apply_apply, B.symm_apply_apply]
  exact hB w z y

variable {M V T : Type u} [CommRing M] [Algebra K M] [Algebra (PowerSeries K) M]
  [IsScalarTower K (PowerSeries K) M] [AddCommGroup V] [Module K V] [AddCommGroup T] [Module K T]

open TensorProduct.AlgebraTensorModule in
/-- Transport fixed tensors along an isomorphism of the constant representations. -/
theorem fixedTransport (ρ : _root_.Representation R G M)
    (δ : _root_.Representation K G V) (τ : _root_.Representation K G T)
    (B : V ≃ₗ[K] T) (he : ∀ g z, B (δ g z) = τ g (B z)) :
    ∃ E : (diagonal ρ δ).invariants ≃ₗ[R] (diagonal ρ τ).invariants,
      ∀ z, (E z).val = TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R M) B z.val := by
  let f := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R M) B
  have hf (g : G) (z : M ⊗[K] V) : f (diagonal ρ δ g z) = diagonal ρ τ g (f z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a v =>
      change ρ g a ⊗ₜ[K] B (δ g v) = ρ g a ⊗ₜ[K] τ g (B v)
      rw [he]
    | add z t hz ht => simp only [map_add, hz, ht]
  have hq : Submodule.map f.toLinearMap (diagonal ρ δ).invariants =
      (diagonal ρ τ).invariants := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩ g
      exact (hf g y).symm.trans (congrArg f (hy g))
    · intro hz
      obtain ⟨y, rfl⟩ := f.surjective z
      exact ⟨y, fun g => f.injective ((hf g y).trans (hz g)), rfl⟩
  exact ⟨f.ofSubmodules _ _ hq, fun _ => rfl⟩

/-- Transporting both vectors and coordinates leaves the evaluation rows unchanged. -/
theorem eval_transport {S : Type u} [CommRing S] [Algebra K S] [Algebra R S]
    [IsScalarTower K R S] {n : ℕ} (b : Basis (Fin n) K V) (B : V ≃ₗ[K] T)
    (p : M →ₐ[R] S) (z : M ⊗[K] V) (j : Fin n) :
    tensorEvaluation p.toLinearMap (b.map B)
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R M) B z) j =
    p ((b.baseChange M).repr z j) := by
  induction z using TensorProduct.inductionOn with
  | tmul m v =>
    change tensorEvaluation p.toLinearMap (b.map B) (m ⊗ₜ[K] B v) j = _
    rw [tensorEvaluation_tmul, Basis.map_repr, LinearEquiv.trans_apply, B.symm_apply_apply,
      Basis.baseChange_repr_tmul, ← AlgHom.coe_toLinearMap, LinearMap.map_smul_of_tower,
      Algebra.smul_def, mul_comm]
  | add z y hz hy => simp only [map_add, Finsupp.add_apply, Pi.add_apply, hz, hy]

/-- A coordinate determinant for a fixed basis of forms gives a discriminant
for the transported fixed tensors. -/
theorem transportedDisc {n : ℕ} (ρ : _root_.Representation R G M)
    (δ : _root_.Representation K G V) (τ : _root_.Representation K G T)
    (B : V ≃ₗ[K] T) (he : ∀ g z, B (δ g z) = τ g (B z))
    (p : M →ₐ[R] Ω) (b : Basis (Fin n) K V) (D : R)
    (d : Basis (Fin n) R (diagonal ρ δ).invariants) (ω : Fin n → M ⊗[K] V)
    (hd : ∀ i, (d i).val = ω i) (u : R) (hu : IsUnit u)
    (h : ((Matrix.of fun i j => (b.baseChange M).repr (ω i) j).map p).det ^ 2 =
      algebraMap R Ω (u * D)) : HasDisc ρ τ p.toLinearMap (b.map B) D := by
  obtain ⟨E, hE⟩ := fixedTransport ρ δ τ B he
  refine ⟨d.map E, u, hu, ?_⟩
  rw [← h]
  congr 2
  apply Matrix.ext
  intro i j
  rw [evaluationRows, Matrix.of_apply, Basis.map_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, hE, eval_transport, hd]
  rfl

end Duality

variable [Finite ι] [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
  [P.IsReduced]

section Source

variable (B : (K ⊗[ℤ] X) ≃ₗ[K] toralLie K X)
    (L : Basis (Fin (finrank ℤ X)) ℤ X)

set_option maxHeartbeats 800000 in
/-- Evaluate the Jacobian identity at an arbitrary geometric lift. -/
theorem jacobian_sq (b : P.Base) (hb : GoodCharacteristic K b) (hx : IsCameralLift a x)
    (F : ToralGenerators K P) :
    ∃ u : R, IsUnit u ∧
      (x.comp (toralCoordinates K L).symm.toAlgHom (F.jacobian L)) ^ 2 =
      algebraMap R Ω (u * a (rootDiscriminant K P)) := by
  obtain ⟨c, hc⟩ := toralJacobian K ι X Y P b hb F L
  refine ⟨algebraMap K R c, c.isUnit.map _, ?_⟩
  let y := x.comp (toralCoordinates K L).symm.toAlgHom
  have hC : y (MvPolynomial.C (c : K)) = algebraMap K Ω c := y.commutes _
  change y _ ^ 2 = _
  rw [← map_pow, hc, map_mul, hC, map_mul, ← IsScalarTower.algebraMap_apply K R Ω]
  change algebraMap K Ω c * x ((toralCoordinates K L).symm
    (toralCoordinates K L (rootDiscriminant K P).val)) = _
  rw [AlgEquiv.symm_apply_apply, hx]
  rfl

set_option maxHeartbeats 1200000 in
/-- A basis of invariant Lie tensors on the pulled-back cover with squared
row determinant equal to the root discriminant up to a unit. -/
theorem sourceDet (b : P.Base) (hb : GoodCharacteristic K b)
    (hx : IsCameralLift a x)
    (he : ∀ w z, B (toralWeightAction K P w z) = toralLieRepresentation K P w (B z)) :
    HasDisc (coverRepresentation (cameralAction a)) (toralLieRepresentation K P)
      (toralLiftEval a x hx).toLinearMap ((L.baseChange K).map B) (a (rootDiscriminant K P)) := by
  obtain ⟨⟨F⟩, hF⟩ := toralInvariantFormsBaseChange.{u,v,u,z,u,u} K ι X Y P b hb
  obtain ⟨⟨d, hd⟩, hrow⟩ := hF F R a
  have hv := ((hrow L).2 Ω x hx).2
  obtain ⟨u, hu, hJ⟩ := jacobian_sq L b hb hx F
  exact transportedDisc (coverRepresentation (cameralAction a)) (toralWeightAction K P)
    (toralLieRepresentation K P) B he (toralLiftEval a x hx) (L.baseChange K) _ d
    (F.differentialAt a) hd u hu ((congrArg (fun z => z ^ 2) hv).trans hJ)

end Source

section Index

variable {A C V : Type u} [AddCommGroup A] [Module (PowerSeries K) A]
    [Module K A] [IsScalarTower K (PowerSeries K) A]
    [AddCommGroup C] [Module (PowerSeries K) C] [Module K C] [IsScalarTower K (PowerSeries K) C]
    [AddCommGroup V] [Module K V] {n : ℕ}

/-- The order of the determinant of the pullback gives the dimension of the defect. -/
theorem index_of_discs (ρ : _root_.Representation R G A) (σ : _root_.Representation R G C)
    (δ : _root_.Representation K G V) (f : A →ₗ[R] C) (hf : ∀ g z, f (ρ g z) = σ g (f z))
    (p : A →ₗ[R] Ω) (q : C →ₗ[R] Ω) (hcomp : q.comp f = p)
    (b : Basis (Fin n) K V) (D : R) (hD : D ≠ 0) (m : ℕ)
    (hs : HasDisc ρ δ p b D) (ht : HasDisc σ δ q b (PowerSeries.X ^ m))
    (E : Type u) [AddCommMonoid E] [Module R E] [Module K E] [IsScalarTower K R E]
    (e : ((diagonal σ δ).invariants ⧸ LinearMap.range (onFixedTensor ρ σ f δ hf)) ≃ₗ[R] E) :
    Module.Finite K E ∧ 2 * finrank K E + m = D.order.toNat := by
  obtain ⟨d, u, hu, hd⟩ := hs
  obtain ⟨l, v, hv, hl⟩ := ht
  let F := onFixedTensor ρ σ f δ hf
  let T := (tensorEvaluation q b).comp (diagonal σ δ).invariants.subtype
  have hc : T.comp F = (tensorEvaluation p b).comp (diagonal ρ δ).invariants.subtype := by
    rw [← hcomp, ← tensorEvaluation_comp]
    rfl
  have hi : Function.Injective (algebraMap R Ω) :=
    (algebraMap (LaurentSeries K) Ω).injective.comp (IsFractionRing.injective R (LaurentSeries K))
  obtain ⟨hinj, ho⟩ := order_of_evaluationRows d l F T hi hD hu hv (hc.symm ▸ hd) hl
  obtain ⟨hfin, -, hdet⟩ := powerSeriesIndex d l F hinj
  have h := e.restrictScalars K
  refine ⟨Module.Finite.equiv h, ?_⟩
  rw [← ho, hdet, ← h.finrank_eq, two_smul, ← Nat.cast_add, ← Nat.cast_add,
    ENat.toNat_natCast, two_mul]

end Index

variable [Module.Finite (PowerSeries K) (cameralAlgebra a)]
  {r : normalizedCameral a →ₐ[PowerSeries K] branchIntegers (cameralMonodromy P x h)}

omit [Finite ι] [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
  [RootPairing.IsReduced P] in
set_option maxHeartbeats 800000 in
/-- Evaluation at the chosen branch extends evaluation at the generic lift. -/
theorem branch_comp (hx : IsCameralLift a x) (hr : IsCameralBranch a x h r) :
    (((embed _).toLinearMap.comp r.toLinearMap).comp (normalizationMap a).toLinearMap) =
    (toralLiftEval a x hx).toLinearMap := by
  let π := cameralMonodromy P x h
  let g := ((embed π).comp r).comp (normalizationMap a)
  suffices hg : g = toralLiftEval a x hx from congrArg AlgHom.toLinearMap hg
  let _ := a.toRingHom.toAlgebra
  let _ := Algebra.compHom Ω a.toRingHom
  let : IsScalarTower (toralInvariants K P) R Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply Algebra.TensorProduct.ext («R» := toralInvariants K P) (A := R) (B := toralAlgebra K X)
  · exact AlgHom.ext fun t => (g.commutes t).trans ((toralLiftEval a x hx).commutes t).symm
  · exact AlgHom.ext fun f => (hr.2.1 f).trans (by
      change x f = algebraMap R Ω (1 : R) * x f
      rw [map_one, one_mul])

set_option maxHeartbeats 1600000 in
/-- Comparing the two evaluations on one normalized branch. -/
theorem at_branch [IsAlgClosed K] [Finite W]
    (b : P.Base) (hb : GoodCharacteristic K b)
    (hg : IsUnit (Nat.card W : K)) (ha : a (rootDiscriminant K P) ≠ 0)
    (hx : IsCameralLift a x) (hr : IsCameralBranch a x h r) :
    Module.Finite K (lieDefect a) ∧
      2 * lieDefectDimension a + cameralConductor P x h = discriminantOrder a := by
  let B := (duality (P := P) hg.ne_zero).choose
  have he := (duality (P := P) hg.ne_zero).choose_spec.1
  have hB := (duality (P := P) hg.ne_zero).choose_spec.2
  let L := Module.finBasis ℤ X
  have hs := sourceDet B L b hb hx he
  let π := cameralMonodromy P x h
  have hm (s : W) (hs : Subgroup.zpowers s = π.range) :
      cameralConductor P x h = finrank K (toralLie K X) -
        finrank K (toralLieRepresentation K P s).fixedSubmodule := by
    change conductor (lieAction K P) π = _
    rw [conductor, ← hs, fixedSpace_zpowers]
    rfl
  have ht := normalizedDet hg.ne_zero π (isOpen_ker_monodromy h)
    (coverRepresentation (normalizedAction a)) r.toLinearMap hr.1 hr.2.2.1 hr.2.2.2
    (toralLieRepresentation K P) ((L.baseChange K).map B) B.symm.dualMap hB _ hm
  exact index_of_discs (coverRepresentation (cameralAction a))
    (coverRepresentation (normalizedAction a)) (toralLieRepresentation K P)
    (normalizationMap a).toLinearMap (fun w z => (normalizedAction_map a w z).symm)
    _ _ (branch_comp hx hr) _ _ ha _ hs ht (lieDefect a) (lieDefectEquiv a hg)

end LieIndex

set_option maxHeartbeats 1200000 in
/-- The discriminant order equals twice the invariant defect dimension plus
the codimension of the inertia fixed space. -/
theorem lieDefectIndex : LieDefectIndexStatement.{u,v,z} := by
  intro K _ _ ι _ X Y _ _ _ _ _ _ P _ b hb a ha
  have hW := (weylOrderUnit K ι X Y P b hb).1
  have hg := (weylOrderUnit K ι X Y P b hb).2
  have hnorm := CameralNormalization.cameralNormalization K ι X Y P b hb a ha
  have hfin := hnorm.choose
  have hn := hnorm.choose_spec.2.2.2
  refine ⟨hfin, ?_⟩
  have aux (x) (hx : IsCameralLift a x) (h : HasFreeOrbit (LaurentSeries K) (toralAction K P) x) :
      Module.Finite K (lieDefect a) ∧
        2 * lieDefectDimension a + cameralConductor P x h = discriminantOrder a := by
    exact LieIndex.at_branch b hb hg ha hx (hn x hx h).choose_spec.choose_spec.1
  have hc := cameralMonodromyOfRegularArc K ι X Y P b hb a ha
  exact ⟨(aux hc.1.choose hc.1.choose_spec (hc.2 _ hc.1.choose_spec).choose).1,
    fun y hy h' => (aux y hy h').2⟩

end Langlands.Ngo.Local
