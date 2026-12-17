import Langlands.Ngo.Local.CameralNormalization.Orbit
import Langlands.Ngo.Local.MonodromyProof
import Langlands.Ngo.Local.TameFactorizationProof
import Langlands.Ngo.ToralRegularPointsProof
import Langlands.Ngo.ToralCoverFreeProof

/-! # Normalization of the local cameral algebra -/

set_option autoImplicit false
noncomputable section

open Langlands.CommutativeAlgebra
open Langlands.LocalField.TameLaurent
open scoped TensorProduct

namespace Langlands.Ngo.Local.CameralNormalization

universe u v z

variable {K : Type u} [Field K] {ι : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  (a : toralInvariants K P →ₐ[K] PowerSeries K)

local notation "R" => PowerSeries K
local notation "F" => LaurentSeries K
local notation "Ω" => GeometricClosure K
local notation "A" => LaurentSeries K ⊗[PowerSeries K] cameralAlgebra a
local notation "α" => NormalizedCover.genericAction (LaurentSeries K) (cameralAction a)

private theorem exists_lift [Finite ι] [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y]
    [Module.Finite ℤ Y] [P.IsReduced] (b : P.Base) (hk : GoodCharacteristic K b)
    (ha : a (rootDiscriminant K P) ≠ 0) :
    ∃ x, IsCameralLift a x ∧ HasFreeOrbit F (toralAction K P) x := by
  let y := (IsScalarTower.toAlgHom K R Ω).comp a
  have hy : y (rootDiscriminant K P) ≠ 0 := by
    change algebraMap F Ω (a (rootDiscriminant K P) : F) ≠ 0
    apply (map_ne_zero_iff _ (algebraMap F Ω).injective).mpr
    exact (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr ha
  obtain ⟨⟨x, hx⟩, h⟩ := toralRegularPoints K ι X Y P b hk Ω y hy
  refine ⟨x, fun f => DFunLike.congr_fun hx f, ?_⟩
  intro σ
  let x' : toralAlgebra K X →ₐ[K] Ω :=
    { σ.toRingEquiv.toRingHom.comp x.toRingHom with
      commutes' := fun k => by
        change σ (x (algebraMap K (toralAlgebra K X) k)) = _
        rw [x.commutes, inertia_constants] }
  have hx' : x'.comp (toralInvariants K P).val = y := by
    apply AlgHom.ext
    intro f
    change σ ((x.comp (toralInvariants K P).val) f) = y f
    rw [hx]
    exact σ.commutes (a f : F)
  obtain ⟨w, hw, hu⟩ := h x x' hx hx'
  exact ⟨w, fun f => (DFunLike.congr_fun hw f).symm,
    fun g hg => hu g (AlgHom.ext fun f => (hg f).symm)⟩

private theorem orbit_inj {k E S G : Type*} [Field k] [Field E] [Algebra k E]
    [CommRing S] [Algebra K S] [Algebra K E] [Group G] {ρ : G →* (S →ₐ[K] S)}
    {x : S →ₐ[K] E} (h : HasFreeOrbit k ρ x) {w v : G}
    (he : ∀ f, x (ρ w f) = x (ρ v f)) : w = v := by
  apply mul_inv_eq_one.mp
  refine (h 1).unique ?_ ?_
  · intro f
    rw [map_mul, AlgHom.mul_apply, he, ← AlgHom.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  · intro f
    rw [map_one]
    rfl

set_option maxHeartbeats 1500000 in
/-- On pure tensors the two scalar factors act on the given geometric lift. -/
private theorem exists_eval (x : toralAlgebra K X →ₐ[K] Ω) (hx : IsCameralLift a x)
    (h : HasFreeOrbit F (toralAction K P) x) :
    let π := cameralMonodromy P x h
    ∃ y : A →ₐ[F] Ω,
      (∀ f, y (1 ⊗ₜ[R] cameralFunction a f) = x f) ∧
      (∀ (σ : Inertia K) z, σ (y z) = y (α (π σ) z)) ∧
      Function.Injective (fun w => y.comp (α w)) := by
  intro π
  let _ := a.toRingHom.toAlgebra
  let _ := ((algebraMap R Ω).comp a.toRingHom).toAlgebra
  have : IsScalarTower (toralInvariants K P) R Ω :=
    IsScalarTower.of_algebraMap_eq' rfl
  let x' : toralAlgebra K X →ₐ[toralInvariants K P] Ω := { x.toRingHom with commutes' := hx }
  let y₀ := Algebra.TensorProduct.liftEquivRight (toralInvariants K P) R (toralAlgebra K X) Ω x'
  let y : A →ₐ[F] Ω := Algebra.TensorProduct.liftEquivRight R F (cameralAlgebra a) Ω y₀
  have hy (l : F) (r : R) (f : toralAlgebra K X) :
      y (l ⊗ₜ[R] (r ⊗ₜ[toralInvariants K P] f)) = algebraMap F Ω l * (algebraMap R Ω r * x f) := rfl
  have hf (f : toralAlgebra K X) : y (1 ⊗ₜ[R] cameralFunction a f) = x f := by
    rw [cameralFunction, hy, map_one, map_one, one_mul, one_mul]
  have hadd (s t : A) : y (s + t) = y s + y t := y.toRingHom.map_add' s t
  refine ⟨y, hf, ?_, ?_⟩
  · intro σ z
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => rw [hadd, map_add σ, map_add (α (π σ)), hadd, hz, hz']
    | tmul l c =>
      induction c using TensorProduct.inductionOn with
      | add c c' hc hc' => rw [TensorProduct.tmul_add, hadd, map_add σ, map_add (α (π σ)), hadd, hc, hc']
      | tmul r f =>
        change σ (y (l ⊗ₜ[R] (r ⊗ₜ[toralInvariants K P] f))) =
          y (l ⊗ₜ[R] (r ⊗ₜ[toralInvariants K P] toralAction K P (π σ) f))
        rw [hy, hy, map_mul, map_mul, σ.commutes, monodromy_spec F _ x h σ f]
        rw [show σ (algebraMap R Ω r) = algebraMap R Ω r from σ.commutes (r : F)]
  · intro w v hwe
    have he (f) : x (toralAction K P w f) = x (toralAction K P v f) := by
      rw [← hf, ← hf]
      exact DFunLike.congr_fun hwe (1 ⊗ₜ[R] cameralFunction a f)
    exact orbit_inj h he

private theorem galois_fixed {W : Type*} [Group W] (π : Inertia K →* W)
    (ho : IsOpen (π.ker : Set (Inertia K))) : IsGalois F (monodromyField π) := by
  apply (InfiniteGalois.normal_iff_isGalois (monodromyField π)).mp
  let H : ClosedSubgroup (Inertia K) := ⟨π.ker, Subgroup.isClosed_of_isOpen _ ho⟩
  have hH : (monodromyField π).fixingSubgroup = π.ker :=
    InfiniteGalois.fixingSubgroup_fixedField H
  rw [hH]
  infer_instance

set_option maxHeartbeats 2500000 in
/-- Evaluation in the field of monodromy, followed by restriction to the normalization. -/
private theorem branch [IsAlgClosed K] [Finite P.weylGroup]
    [Module.Finite R (cameralAlgebra a)]
    (hw : (Nat.card P.weylGroup : K) ≠ 0) (hd : Module.finrank F A = Nat.card P.weylGroup)
    (x : toralAlgebra K X →ₐ[K] Ω) (hx : IsCameralLift a x)
    (h : HasFreeOrbit F (toralAction K P) x) :
    let π := cameralMonodromy P x h
    letI := discResidue K
    ∃ (r : normalizedCameral a →ₐ[R] branchIntegers π) (s : branchIntegers π →ₐ[R] K),
      IsCameralBranch a x h r ∧ Function.Surjective s ∧
      (∀ w, (∀ z, s (r (normalizedAction a w z)) = s (r z)) ↔ w ∈ π.range) ∧
      (∀ q : normalizedCameral a →ₐ[R] K, ∃ w, ∀ z, q z = s (r (normalizedAction a w z))) := by
  intro π
  have ho : IsOpen (π.ker : Set (Inertia K)) := isOpen_ker_monodromy h
  have ht := tameFactorization K P.weylGroup hw π ho
  have hfin := ht.2.2.1
  have : IsGalois F (monodromyField π) := galois_fixed π ho
  obtain ⟨c⟩ := coordinates K (monodromyField π) (by rw [ht.2.2.2.1]; exact ht.2.1)
  obtain ⟨y, hf, hy, hi⟩ := exists_eval a x hx h
  obtain ⟨r, s, hv, hsur, he, horb, hres⟩ := orbit π (cameralAction a) c y hd hi hy
  refine ⟨r, s, ⟨hsur, ?_, he, horb⟩, hres⟩
  intro f
  exact (hv _).trans (hf f)

set_option maxHeartbeats 1500000 in
theorem cameralNormalization :
    CameralNormalizationStatement.{u,v,z} := by
  intro K _ _ ι _ X Y _ _ _ _ _ _ P _ b hk a ha
  obtain ⟨hfin, hw⟩ := weylOrderUnit K ι X Y P b hk
  obtain ⟨e⟩ := toralCoverFree K ι X Y P b hk
  let _ := a.toRingHom.toAlgebra
  let e' := e.baseChange (PowerSeries K)
  have : Module.Finite (PowerSeries K) (cameralAlgebra a) := Module.Finite.of_basis e'
  have : Module.Free (PowerSeries K) (cameralAlgebra a) := Module.Free.of_basis e'
  have hd : Module.finrank (PowerSeries K) (cameralAlgebra a) = Nat.card P.weylGroup :=
    (Module.finrank_eq_card_basis e').trans (Fintype.card_fin _)
  have hd' : Module.finrank (LaurentSeries K) (LaurentSeries K ⊗[PowerSeries K] cameralAlgebra a) =
      Nat.card P.weylGroup := by rw [Module.finrank_baseChange, hd]
  refine ⟨inferInstance, inferInstance, hd, ?_, branch a hw.ne_zero hd'⟩
  obtain ⟨x, hx, h⟩ := exists_lift a b hk ha
  obtain ⟨y, _, _, hi⟩ := exists_eval a x hx h
  exact etale_of_points _ hi hd'

end Langlands.Ngo.Local.CameralNormalization
