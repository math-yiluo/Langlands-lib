import Langlands.Endoscopy.Weighted.LieEnlargedAction
import Langlands.Endoscopy.Weighted.LieAuxiliaryConjugation
import Langlands.Ngo.Local.ImageDualProof

/-! # Geometric points of the two enlarged tori in character coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard ConnectedCentreDatum Multiplicative

universe u v

variable {Γ Δ : Type*} [Group Γ] [Group Δ] (π : Δ →* Γ) (K : Type*) [Field K]

section
variable {M : Type*} [AddCommGroup M] (ρ : Representation ℤ Γ M)

/-- Geometric points with the action on characters pulled back along `π`. -/
def LieLatticePoints {Γ Δ : Type*} [Group Γ] [Group Δ] (_π : Δ →* Γ)
    (K : Type*) [Field K] {M : Type*} [AddCommGroup M] (_ρ : Representation ℤ Γ M) :=
  Multiplicative M →* Kˣ

namespace LieLatticePoints

instance : CommGroup (LieLatticePoints π K ρ) :=
  inferInstanceAs (CommGroup (Multiplicative M →* Kˣ))

/-- Forget the Galois action. -/
def coords : LieLatticePoints π K ρ ≃* (Multiplicative M →* Kˣ) := MulEquiv.refl _

variable [MulDistribMulAction Δ Kˣ]

private def act (g : Δ) (a : LieLatticePoints π K ρ) : LieLatticePoints π K ρ :=
  (coords π K ρ).symm ((MulDistribMulAction.toMulEquiv Kˣ g).toMonoidHom.comp
    ((coords π K ρ a).comp (ρ (π g)⁻¹).toAddMonoidHom.toMultiplicative))

private theorem act_apply (g : Δ) (a : LieLatticePoints π K ρ) (x : M) :
    coords π K ρ (act π K ρ g a) (ofAdd x) = g • coords π K ρ a (ofAdd (ρ (π g)⁻¹ x)) := rfl

instance : MulDistribMulAction Δ (LieLatticePoints π K ρ) where
  smul := act π K ρ
  one_smul a := by
    apply (coords π K ρ).injective
    apply MonoidHom.ext
    intro x
    change coords π K ρ (act π K ρ 1 a) (ofAdd x.toAdd) = _
    rw [act_apply, map_one, inv_one, map_one, one_smul]
    rfl
  mul_smul g h a := by
    apply (coords π K ρ).injective
    apply MonoidHom.ext
    intro x
    change coords π K ρ (act π K ρ (g * h) a) (ofAdd x.toAdd) =
      coords π K ρ (act π K ρ g (act π K ρ h a)) (ofAdd x.toAdd)
    rw [act_apply, act_apply, act_apply, map_mul, mul_inv_rev, map_mul, mul_smul]
    rfl
  smul_one g := by
    apply (coords π K ρ).injective
    apply MonoidHom.ext
    intro x
    change coords π K ρ (act π K ρ g 1) (ofAdd x.toAdd) = _
    rw [act_apply, map_one, MonoidHom.one_apply, smul_one]
    rfl
  smul_mul g a b := by
    apply (coords π K ρ).injective
    apply MonoidHom.ext
    intro x
    change coords π K ρ (act π K ρ g (a * b)) (ofAdd x.toAdd) =
      coords π K ρ (act π K ρ g a * act π K ρ g b) (ofAdd x.toAdd)
    rw [act_apply, map_mul, map_mul, MonoidHom.mul_apply, MonoidHom.mul_apply,
      act_apply, act_apply, smul_mul']

theorem coords_smul (g : Δ) (a : LieLatticePoints π K ρ) (x : M) :
    coords π K ρ (g • a) (ofAdd x) = g • coords π K ρ a (ofAdd (ρ (π g)⁻¹ x)) := rfl

end LieLatticePoints
end

namespace LieTorusTwist

open LieLatticePoints
variable {D : BasedDatum.{u,v,v}} (A : LieTorusTwist D Γ)

/-- Character action on the original torus. -/
def weights : Representation ℤ Γ D.X where
  toFun g := (A.torus g).weightMap
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

/-- The original torus in the enlargement. -/
def incl : LieLatticePoints π K A.weights →* LieLatticePoints π K A.chars where
  toFun a := (coords π K A.chars).symm ((coords π K A.weights a).comp
    (restrict D).toAddMonoidHom.toMultiplicative)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The common auxiliary central torus, always with the pinned action. -/
def centre : LieLatticePoints π K A.pinned.weights →* LieLatticePoints π K A.chars where
  toFun a := (coords π K A.chars).symm ((coords π K A.pinned.weights a).comp
    (LinearMap.snd ℤ (Q D) D.X).toAddMonoidHom.toMultiplicative)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The quotient by the original torus. -/
def quotient : LieLatticePoints π K A.chars →* (Multiplicative (Q D) →* Kˣ) where
  toFun a := (coords π K A.chars a).comp (quotientChars D).toAddMonoidHom.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

theorem incl_coords (a : LieLatticePoints π K A.weights) (x : X D) :
    coords π K A.chars (A.incl π K a) (ofAdd x) =
      coords π K A.weights a (ofAdd (restrict D x)) := rfl

theorem centre_coords (a : LieLatticePoints π K A.pinned.weights) (x : X D) :
    coords π K A.chars (A.centre π K a) (ofAdd x) =
      coords π K A.pinned.weights a (ofAdd x.2) := rfl

theorem incl_injective : Function.Injective (A.incl π K) := by
  intro a b h
  apply (coords π K A.weights).injective
  apply MonoidHom.ext
  intro x
  obtain ⟨p, hp⟩ := restrict_surjective D x.toAdd
  have he := congrArg (fun z => coords π K A.chars z (ofAdd p)) h
  change coords π K A.weights a (ofAdd (restrict D p)) =
    coords π K A.weights b (ofAdd (restrict D p)) at he
  rw [hp] at he
  exact he

theorem quotient_ker : (A.quotient π K).ker = (A.incl π K).range := by
  ext z
  constructor
  · intro hz
    let f := coords π K A.chars z
    refine ⟨(coords π K A.weights).symm (f.comp
      (LinearMap.inr ℤ (Q D) D.X).toAddMonoidHom.toMultiplicative), ?_⟩
    apply (coords π K A.chars).injective
    apply MonoidHom.ext
    intro x
    let p := x.toAdd
    change f (ofAdd (0, restrict D p)) = f (ofAdd p)
    have hq : f (ofAdd (quotientChars D p.1)) = 1 :=
      DFunLike.congr_fun (MonoidHom.mem_ker.mp hz) (ofAdd p.1)
    have hp : (0, restrict D p) + quotientChars D p.1 = p := by
      apply Prod.ext
      · exact zero_add _
      · change p.1.val + p.2 + -p.1.val = p.2
        abel
    calc
      _ = f (ofAdd ((0, restrict D p) + quotientChars D p.1)) := by
        rw [ofAdd_add, map_mul, hq, mul_one]
      _ = _ := by rw [hp]
  · rintro ⟨a, rfl⟩
    apply MonoidHom.mem_ker.mpr
    apply MonoidHom.ext
    intro q
    change coords π K A.weights a (ofAdd (restrict D (quotientChars D q.toAdd))) = 1
    rw [restrict_quotientChars, ofAdd_zero, map_one]

theorem centre_cover [IsAlgClosed K] : Function.Surjective ((A.quotient π K).comp
    (A.centre π K)) := by
  intro κ
  let i := -(Q D).subtype.toAddMonoidHom
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (neg_injective h)
  obtain ⟨ψ, hψ⟩ := ((Ngo.Local.imageDual i).2.2 K κ).mp (by
    intro x hx
    rw [(map_eq_zero_iff i hi).mp hx, ofAdd_zero, map_one])
  exact ⟨(coords π K A.pinned.weights).symm ψ, hψ⟩

/-- The intersection of the original and central tori identifies the same
point in both copies of the original lattice, trivial on the roots. -/
theorem incl_eq_centre_iff (a : LieLatticePoints π K A.weights)
    (z : LieLatticePoints π K A.pinned.weights) :
    A.incl π K a = A.centre π K z ↔
      coords π K A.weights a = coords π K A.pinned.weights z ∧
      ∀ q : Q D, coords π K A.weights a (ofAdd q.val) = 1 := by
  constructor
  · intro h
    have he (x : X D) := DFunLike.congr_fun (congrArg (coords π K A.chars) h) (ofAdd x)
    constructor
    · apply MonoidHom.ext
      intro x
      have hx := he (0, x.toAdd)
      change coords π K A.weights a (ofAdd (0 + x.toAdd)) =
        coords π K A.pinned.weights z x at hx
      rw [zero_add] at hx
      exact hx
    · intro q
      have hq := he (q, 0)
      change coords π K A.weights a (ofAdd (q.val + 0)) =
        coords π K A.pinned.weights z (ofAdd 0) at hq
      rwa [add_zero, ofAdd_zero, map_one] at hq
  · rintro ⟨ha, hq⟩
    apply (coords π K A.chars).injective
    apply MonoidHom.ext
    intro x
    change coords π K A.weights a (ofAdd (x.toAdd.1.val + x.toAdd.2)) =
      coords π K A.pinned.weights z (ofAdd x.toAdd.2)
    rw [ofAdd_add, map_mul, hq, one_mul, ha]

variable [MulDistribMulAction Δ Kˣ]

theorem incl_smul (g : Δ) (a : LieLatticePoints π K A.weights) :
    A.incl π K (g • a) = g • A.incl π K a := by
  apply (coords π K A.chars).injective
  apply MonoidHom.ext
  intro x
  change coords π K A.chars _ (ofAdd x.toAdd) = coords π K A.chars _ (ofAdd x.toAdd)
  rw [incl_coords, coords_smul, coords_smul, incl_coords]
  exact congrArg (fun z => g • coords π K A.weights a (ofAdd z))
    (A.restrict_charMap (π g)⁻¹ x.toAdd).symm

theorem centre_smul (g : Δ) (a : LieLatticePoints π K A.pinned.weights) :
    A.centre π K (g • a) = g • A.centre π K a := by
  apply (coords π K A.chars).injective
  apply MonoidHom.ext
  intro x
  change coords π K A.chars _ (ofAdd x.toAdd) = coords π K A.chars _ (ofAdd x.toAdd)
  rw [centre_coords, coords_smul, coords_smul, centre_coords]
  rfl

variable [TopologicalSpace Δ]
  {S : Type*} [Group S] [MulDistribMulAction Δ S]
  {V : Type*} [MulAction Δ V] [MulAction S V] [SMulDistribClass Δ S V]
  {x : MulAction.fixedPoints Δ V} {B : Type*} [CommGroup B] [MulDistribMulAction Δ B]
  (d : LieOrbitFactor S x B) (hc : Subgroup.center S ≤ StableOrbit.isotropy S x)

/-- The geometric auxiliary tori from a matching centralizer chart and a
pinned embedding that agree on points trivial on the roots. -/
def auxiliaryTori [IsAlgClosed K]
    (pin : LieLatticePoints π K A.pinned.weights →* S)
    (hp : ∀ (g : Δ) u, pin (g • u) = g • pin u)
    (chart : B ≃* LieLatticePoints π K A.weights)
    (ht : ∀ (g : Δ) u, chart (g • u) = g • chart u)
    (agree : ∀ a, (∀ q : Q D, coords π K A.pinned.weights a (ofAdd q.val) = 1) →
      ∃ h : pin a ∈ Subgroup.center S,
        coords π K A.weights (chart (d.e ⟨pin a, hc h⟩)) = coords π K A.pinned.weights a) :
    LieAuxiliaryTori d hc (LieLatticePoints π K A.pinned.weights)
      (LieLatticePoints π K A.pinned.chars) (LieLatticePoints π K A.chars)
      (LieLatticePoints π K A.pinned.weights) (Multiplicative (Q D) →* Kˣ) where
  pin := pin
  pinEquivariant := hp
  i := A.pinned.incl π K
  j := (A.incl π K).comp chart.toMonoidHom
  jInjective := (A.incl_injective π K).comp chart.injective
  iEquivariant := A.pinned.incl_smul π K
  jEquivariant g u := by
    change A.incl π K (chart (g • u)) = g • A.incl π K (chart u)
    rw [ht, incl_smul]
  p := A.pinned.quotient π K
  q := A.quotient π K
  pKernel := A.pinned.quotient_ker π K
  qKernel := by
    rw [A.quotient_ker π K]
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨chart.symm a, congrArg (A.incl π K) (chart.apply_symm_apply a)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨chart a, rfl⟩
  zp := A.pinned.centre π K
  zq := A.centre π K
  zpEquivariant := A.pinned.centre_smul π K
  zqEquivariant := A.centre_smul π K
  common _ := rfl
  cover := A.pinned.centre_cover π K
  centre a z h := by
    obtain ⟨ha, hq⟩ := (A.pinned.incl_eq_centre_iff π K a z).mp h
    obtain ⟨hz, he⟩ := agree a hq
    refine ⟨hz, (A.incl_eq_centre_iff π K _ z).mpr ⟨he.trans ha, ?_⟩⟩
    intro q
    exact (DFunLike.congr_fun he (ofAdd q.val)).trans (hq q)

end LieTorusTwist
end Langlands.Endoscopy.Weighted
