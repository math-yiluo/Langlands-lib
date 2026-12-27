import Langlands.Endoscopy.Weighted.DiagramVectorTransport

/-! # Simple pinning lines at a multipliable wall -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramAmbient.WallPairs
open Nonstandard DiagramRootSymmetry WeylCup Principal
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G} [Fintype D.I]
  (hb : T.θ.indexEquiv '' D.simple = D.simple) {r : Roots C} (p : C.WallPairs r)

def index (j : C.highestLifts r) (b : Bool) : C.lifts r :=
  ⟨p.leg j b,C.mem_lifts.mpr (p.restrict j b)⟩

/-- A choice of ordering in each pair identifies the two columns with
all the simple lifts. -/
def positions : (↥(C.highestLifts r) × Bool) ≃ ↥(C.lifts r) :=
  Equiv.ofBijective (fun t => p.index t.1 t.2) (by
    constructor
    · intro j k e
      exact Prod.ext_iff.mpr (p.leg_injective hb j.1 k.1 j.2 k.2 (congrArg Subtype.val e))
    · intro k
      obtain ⟨j,b,h⟩ := p.covers hb (C.mem_lifts.mp k.property)
      exact ⟨(j,b),Subtype.ext h.symm⟩)

def columns (K : Type) [CommGroup K] :
    (↥(C.lifts r) → K) ≃* ((C.highestLifts r → K) × (C.highestLifts r → K)) where
  toFun x := (fun j => x (p.index j false), fun j => x (p.index j true))
  invFun t k := if ((p.positions hb).symm k).2 then t.2 ((p.positions hb).symm k).1
    else t.1 ((p.positions hb).symm k).1
  left_inv x := by
    funext k
    obtain ⟨⟨j,b⟩,rfl⟩ := (p.positions hb).surjective k
    simp only [Equiv.symm_apply_apply]
    cases b <;> rfl
  right_inv t := by
    apply Prod.ext <;> funext j
    · change (if ((p.positions hb).symm (p.positions hb (j,false))).2 then _ else _) = _
      rw [Equiv.symm_apply_apply]
      change t.1 ((p.positions hb).symm (p.positions hb (j,false))).1 = _
      rw [Equiv.symm_apply_apply]
    · change (if ((p.positions hb).symm (p.positions hb (j,true))).2 then _ else _) = _
      rw [Equiv.symm_apply_apply]
      change t.2 ((p.positions hb).symm (p.positions hb (j,true))).1 = _
      rw [Equiv.symm_apply_apply]
  map_mul' _ _ := rfl

variable {K : Type} [Field K] {J V : Type*} [Group J] [AddCommGroup V]
  [DistribMulAction J V] {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {Q : RootDatum D.I X Y} {Λ M N : Type*} [Group Λ] [CommGroup M] [CommGroup N]
  {Z : TorusComplex Λ M N} {U : AbsoluteTorus Q Z Kˣ} {j : M →* J}
  (line : D.I → K →+ V)

def vectorSum (t : (C.highestLifts r → Kˣ) × (C.highestLifts r → Kˣ)) : V :=
  ∑ k : C.lifts r, line k.val (((p.columns hb Kˣ).symm t k : Kˣ) : K)

theorem vectorSum_tuple (c : D.I → Kˣ) :
    p.vectorSum hb line (p.tuple c) = ∑ k ∈ C.lifts r, line k (c k) := by
  have he : p.tuple c = p.columns hb Kˣ (fun k => c k.val) := rfl
  rw [vectorSum,he,MulEquiv.symm_apply_apply]
  exact Finset.sum_attach (C.lifts r) (fun k => line k (c k))

theorem vectorSum_injective
    (ind : ∀ f : D.I → K, (∑ k ∈ C.lifts r, line k (f k)) = 0 → ∀ k ∈ C.lifts r, f k = 0) :
    Function.Injective (p.vectorSum hb line) := by
  intro t u e
  let a := (p.columns hb Kˣ).symm t
  let b := (p.columns hb Kˣ).symm u
  let f := fun k => if hk : k ∈ C.lifts r then (a ⟨k,hk⟩ : K) - (b ⟨k,hk⟩ : K) else 0
  have hz : (∑ k ∈ C.lifts r, line k (f k)) = 0 := by
    rw [← Finset.sum_attach]
    simp only [f,dite_eq_left (Subtype.property _),map_sub,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr e
  apply (p.columns hb Kˣ).symm.injective
  funext k
  apply Units.ext
  apply sub_eq_zero.mp
  simpa only [f,dite_eq_left k.property] using ind f hz k.val k.property

variable {p} (d : p.InDatum Q) (q : U.Cover)
  (weight : ∀ u k, k ∈ C.lifts r → ∀ t, j u • line k t = line k ((U.root k (q.π u) : K) * t))

include weight in
theorem InDatum.vectorSum_smul (u : M) (t : (C.highestLifts r → Kˣ) × (C.highestLifts r → Kˣ)) :
    j u • p.vectorSum hb line t = p.vectorSum hb line ((d.sc q).roots u * t) := by
  have he : (d.sc q).roots u = p.columns hb Kˣ (fun k => U.root k.val (q.π u)) := rfl
  rw [vectorSum,vectorSum,Finset.smul_sum,he,map_mul,MulEquiv.symm_apply_apply]
  exact Finset.sum_congr rfl fun k _ => weight u k.val k.property _

include weight in
def InDatum.pinnedVector
    (ind : ∀ f : D.I → K, (∑ k ∈ C.lifts r, line k (f k)) = 0 → ∀ k ∈ C.lifts r, f k = 0) :
    (d.sc q).PinnedVector j V where
  family := p.vectorSum hb line
  inj := p.vectorSum_injective hb line ind
  weights u := by
    rw [d.vectorSum_smul hb line q weight u 1,mul_one]
    rfl

variable (p) (σ : Equiv.Perm (C.lifts r)) (δ : MulAut Kˣ)

private def onLines : MulAut (↥(C.lifts r) → Kˣ) where
  toFun x k := δ (x (σ k))
  invFun x k := δ.symm (x (σ.symm k))
  left_inv x := by funext k; simp
  right_inv x := by funext k; simp
  map_mul' _ _ := by funext k; simp

/-- Pull back along the permutation of simple roots and apply the scalar action. -/
def onColumns : MulAut ((C.highestLifts r → Kˣ) × (C.highestLifts r → Kˣ)) :=
  (p.columns hb Kˣ).symm.trans ((onLines σ δ).trans (p.columns hb Kˣ))

theorem onColumns_constant {z : Kˣ} (hz : δ z = z) :
    p.onColumns hb σ δ ((fun _ => z),(fun _ => z)) = ((fun _ => z),(fun _ => z)) := by
  change p.columns hb Kˣ (onLines σ δ ((p.columns hb Kˣ).symm (p.columns hb Kˣ (fun _ => z)))) =
    p.columns hb Kˣ (fun _ => z)
  rw [MulEquiv.symm_apply_apply]
  exact congrArg (p.columns hb Kˣ) (funext fun _ => hz)

theorem vectorSum_transport [DistribMulAction Λ V] {n : J} {b : Λ}
    (hp : ∀ k : C.lifts r, ∀ u : Kˣ, n • b • line (σ k).val u = line k.val (δ u))
    (t : (C.highestLifts r → Kˣ) × (C.highestLifts r → Kˣ)) :
    n • b • p.vectorSum hb line t = p.vectorSum hb line (p.onColumns hb σ δ t) := by
  let x := (p.columns hb Kˣ).symm t
  change n • b • p.vectorSum hb line t = p.vectorSum hb line (p.columns hb Kˣ (onLines σ δ x))
  rw [vectorSum,vectorSum,MulEquiv.symm_apply_apply,Finset.smul_sum,Finset.smul_sum]
  refine (Equiv.sum_comp σ (fun k => n • b • line k.val (x k))).symm.trans ?_
  exact Finset.sum_congr rfl fun k _ => hp k (x (σ k))

end Langlands.Endoscopy.Weighted.DiagramAmbient.WallPairs
