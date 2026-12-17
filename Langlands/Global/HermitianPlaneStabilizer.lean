import Langlands.Global.HermitianPlaneExtension
import Mathlib.LinearAlgebra.Prod

/-! # The stabilizer of a plane vector of unit length in a diagonal extension -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Langlands.Shimura
namespace Langlands.Global.WeilSiegel

section Isometries
variable (R : Type*) {X D : Type*} [CommRing R] [AddCommGroup X] [Module R X]

/-- Base-linear automorphisms preserving a given pairing. -/
def pairingIsometries (P : X → X → D) : Subgroup (X ≃ₗ[R] X) where
  carrier := {g | ∀ x y, P (g x) (g y) = P x y}
  one_mem' := fun _ _ => rfl
  mul_mem' {g h} hg hh x y := (hg (h x) (h y)).trans (hh x y)
  inv_mem' {g} hg x y := by simpa using (hg (g.symm x) (g.symm y)).symm

/-- An automorphism of a product that preserves the last coordinate and
preserves a separating pairing on the first coordinate acts diagonally. -/
theorem exists_pairingIsometry_prod [AddCommGroup D] [Module R D] (P : X → X → D)
    (hP : ∀ x y, (∀ z, P z x = P z y) → x = y)
    (T : (X × D) ≃ₗ[R] (X × D)) (hs : ∀ x, (T x).2 = x.2)
    (hT : ∀ x y, P (T x).1 (T y).1 = P x.1 y.1) :
    ∃ g : pairingIsometries R P, ∀ x, T x = (g.val x.1, x.2) := by
  let f : X →ₗ[R] X := (LinearMap.fst R X D).comp
    (T.toLinearMap.comp (LinearMap.inl R X D))
  have hf (x : X × D) : T x = (f x.1, x.2) := by
    refine Prod.ext (hP _ _ ?_) (hs x)
    intro z
    obtain ⟨u,hu⟩ := T.surjective (z,0)
    have hz : z = (T u).1 := (congrArg Prod.fst hu).symm
    change P z (T x).1 = P z (T (x.1,0)).1
    rw [hz, hT, hT]
  have hbij : Function.Bijective f := by
    constructor
    · intro u v he
      have h : T (u,0) = T (v,0) := by rw [hf, hf]; exact Prod.ext he rfl
      exact congrArg Prod.fst (T.injective h)
    · intro u
      obtain ⟨v,hv⟩ := T.surjective (u,0)
      exact ⟨v.1,congrArg Prod.fst ((hf v).symm.trans hv)⟩
  exact ⟨⟨LinearEquiv.ofBijective f hbij,fun x y => hT (x,0) (y,0)⟩,hf⟩
end Isometries

variable {R D ι : Type*} [CommRing R] [Ring D] [Algebra R D]
    (σ : AlgebraInvolution R D) [Fintype ι] (c : ι → D)

/-- Test with columns supported at a single coordinate. -/
theorem diagonalPair_separates (hc : ∀ i, IsUnit (c i)) (x y : ι → D)
    (h : ∀ z, diagonalPair σ c z x = diagonalPair σ c z y) : x = y := by
  classical
  funext i
  apply (hc i).mul_right_inj.mp
  simpa [diagonalPair, apply_ite σ.linear, ite_mul] using h (fun j => if i = j then 1 else 0)

/-- Isometries of the extended frame fixing the specified vector. -/
def planeVectorStabilizer (b : D) : Subgroup (pairingIsometries R (extendedFramePair σ c)) where
  carrier := {g | g.val (planeLevelVector σ b) = planeLevelVector σ b}
  one_mem' := rfl
  mul_mem' {g _h} hg hh := (congrArg g.val hh).trans hg
  inv_mem' {g} hg := g.val.symm_apply_eq.mpr (Eq.symm hg)

variable (a : Dˣ) (b : D) (hb : b + σ b = a)
local notation "V" => ((ι → D) × D × D)
local notation "W" => (Option ι → D)
local notation "P" => diagonalPair σ (fun i : Option ι => Option.elim i (a : D) c)
local notation "E" => (planeDecomposition σ a b hb (ι := ι))

/-- Extend a diagonal isometry by the identity on the level vector's line. -/
def planeExtension (hb : b + σ b = a) :
    pairingIsometries R P →* planeVectorStabilizer σ c b where
  toFun g := by
    let e := planeDecomposition σ a b hb (ι := ι)
    let f := (e.symm.trans (g.val.prodCongr (LinearEquiv.refl R D))).trans e
    have hf (x : W × D) : f (e x) = e (g.val x.1,x.2) := by simp [f]
    have hp (x y : V) : extendedFramePair σ c (f x) (f y) = extendedFramePair σ c x y := by
      obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      rw [hf, hf]
      unfold e
      rw [extendedFramePair_decomposition, extendedFramePair_decomposition]
      exact congrArg (fun z => z - σ x.2 * a * y.2) (g.property x.1 y.1)
    refine ⟨⟨f,hp⟩,?_⟩
    change f (planeLevelVector σ b) = planeLevelVector σ b
    rw [← planeDecomposition_vector σ a b hb]
    change f (e (0,1)) = e (0,1)
    simp [hf]
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change (planeDecomposition σ a b hb) ((planeDecomposition σ a b hb).symm x) = x
    exact LinearEquiv.apply_symm_apply _ _
  map_mul' g h := by
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    let e := planeDecomposition σ a b hb (ι := ι)
    change e (g.val (h.val (e.symm x).1), (e.symm x).2) =
      e (g.val (e.symm (e (h.val (e.symm x).1, (e.symm x).2))).1,
        (e.symm (e (h.val (e.symm x).1, (e.symm x).2))).2)
    rw [e.symm_apply_apply]

include hb

theorem planeExtension_apply (g : pairingIsometries R P) (x : W × D) :
    (planeExtension σ c a b hb g).val.val (E x) = E (g.val x.1,x.2) := by
  change E (g.val ((E).symm (E x)).1, ((E).symm (E x)).2) = _
  rw [LinearEquiv.symm_apply_apply]

theorem planeExtension_bijective (hc : ∀ i, IsUnit (c i)) :
    Function.Bijective (planeExtension σ c a b hb) := by
  constructor
  · intro g h he
    apply Subtype.ext
    apply LinearEquiv.ext
    intro w
    have h' := congrArg (fun k : planeVectorStabilizer σ c b => k.val.val (E (w,0))) he
    rw [planeExtension_apply, planeExtension_apply] at h'
    exact congrArg Prod.fst ((E).injective h')
  · intro g
    let T := ((E).trans g.val.val).trans (E).symm
    have hE (x : W × D) : E (T x) = g.val.val (E x) := (E).apply_symm_apply _
    have hs (x : W × D) : (T x).2 = x.2 := by
      have hg := g.val.property (planeLevelVector σ b) (E x)
      have hv : g.val.val (planeLevelVector σ b) = planeLevelVector σ b := g.property
      rw [hv, ← hE, extendedFramePair_vector σ a b hb, extendedFramePair_vector σ a b hb] at hg
      exact a.isUnit.mul_right_inj.mp (neg_injective hg)
    have ht (x y : W × D) : P (T x).1 (T y).1 = P x.1 y.1 := by
      have hg := g.val.property (E x) (E y)
      rw [← hE, ← hE, extendedFramePair_decomposition, extendedFramePair_decomposition,
        hs, hs] at hg
      exact sub_left_inj.mp hg
    have hd : ∀ i : Option ι, IsUnit (i.elim (a : D) c) := by
      rintro (_|i)
      · exact a.isUnit
      · exact hc i
    obtain ⟨k,hk⟩ := exists_pairingIsometry_prod R P (diagonalPair_separates σ _ hd) T hs ht
    refine ⟨k,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    obtain ⟨x,rfl⟩ := (E).surjective v
    rw [planeExtension_apply, ← hk, hE]

/-- The full isometry group of the diagonal extension is the stabilizer of
its orthogonal plane vector. -/
def planeStabilizerEquiv (hb : b + σ b = a) (hc : ∀ i, IsUnit (c i)) :
    pairingIsometries R P ≃* planeVectorStabilizer σ c b :=
  MulEquiv.ofBijective (planeExtension σ c a b hb) (planeExtension_bijective σ c a b hb hc)

end Langlands.Global.WeilSiegel
