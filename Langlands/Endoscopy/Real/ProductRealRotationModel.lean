import Langlands.Endoscopy.Real.ProductRealRotationSeparation

/-! # The real normalizer in a compact rotation model -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle
open EvenOrthogonal (full special)
open RealReductive RealReductive.RealReductiveGroup
open scoped RealReductive
open private planeChange_special from Langlands.Endoscopy.Real.ProductRealFrameRepresentatives

variable {s : Shape} {m : ℕ} {d : ℝˣ} {z : PairSigns m} {e : Chart d z}
    {hn : s.NO = 2 * (m + 1)}

/-- An even signed permutation preserving the signature on each real plane. -/
def PreservesPlanes (hn : s.NO = 2 * (m + 1)) (z : PairSigns m) (p : Move s) : Prop :=
  flips p = 1 ∧ planeSigns hn p z = z

/-- Signed substitution on the circle coordinates. -/
def circleSubstitution (p : Move s) : Equiv.Perm (Torus s) where
  toFun a i := if p.2 i then (a (p.1 i))⁻¹ else a (p.1 i)
  invFun a j := if p.2 (p.1.symm j) then (a (p.1.symm j))⁻¹ else a (p.1.symm j)
  left_inv a := by funext i; simp only [Equiv.apply_symm_apply]; split <;> simp_all
  right_inv a := by funext i; simp only [Equiv.symm_apply_apply]; split <;> simp_all

theorem coords_circleSubstitution (p : Move s) (a : Torus s) :
    coords (circleSubstitution p a) = act p (coords a) := by
  funext i
  change Circle.toUnits (if p.2 i then (a (p.1 i))⁻¹ else a (p.1 i)) = _
  unfold act coords
  split
  · exact map_inv _ _
  · rfl

private theorem self_stable (E : ComplexChart e) : E.Stable E :=
  ⟨1,fun _ => (one_mul _).trans (mul_one _).symm⟩

private theorem rotation_injective (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e) :
    Function.Injective (chartRotation hn E) := by
  intro a b h
  funext i
  obtain ⟨j,rfl⟩ := (chamberOrder hn).surjective i
  exact congrFun (E.rotate_injective h) j

namespace Frame

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {hc : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  {F : Frame R 𝔥 P s}

local notation "H" => R.cartanSubgroup 𝔥
local notation "N" => Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)

/-- The group comparison is required to agree with the given frame on the Cartan. -/
structure RotationModel (F : Frame R 𝔥 P s) (hc : R.IsConnectedRealPoints)
    (ht : R.IsCompactCartan 𝔥) (hn : s.NO = 2 * (m + 1)) (e : Chart d z) where
  iso : R.zeroGroup ≃* special m d
  on_cartan : ∀ t : H, iso t.val = F.realRotation hc ht hn e t

namespace RotationModel

variable (M : F.RotationModel hc ht hn e) (hind : LinearIndependent ℝ F.form)
  (E : ComplexChart e)

private theorem intertwines (n : N) (g : full m (complexUnit d))
    (hg : ExtendsReal g (M.iso n.val).val) (t : H) :
    g * chartRotation hn E (F.values (R.cartanConj 𝔥 n t)) = chartRotation hn E (F.values t) * g := by
  have hreal : M.iso n.val * F.realRotation hc ht hn e (R.cartanConj 𝔥 n t) =
      F.realRotation hc ht hn e t * M.iso n.val := by
    rw [← M.on_cartan,← M.on_cartan,coe_cartanConj,map_mul,map_mul,map_inv,← mul_assoc,
      mul_inv_cancel_left]
  apply (hg.mul (F.extends_realRotation hc ht hn E _)).eq
  rw [show (M.iso n.val).val * _ = _ from congrArg Subtype.val hreal]
  exact (F.extends_realRotation hc ht hn E t).mul hg

include M hind E in
/-- A single move works simultaneously on the entire Cartan. -/
theorem exists_move (n : N) : ∃ p : Move s, PreservesPlanes hn z p ∧
    ∀ t : H, F.values (R.cartanConj 𝔥 n t) = act p (F.values t) := by
  obtain ⟨a,ha⟩ := (dense_regular s).nonempty
  obtain ⟨t,ht'⟩ := F.toTorus_surjective hc ht hind a
  let b := R.cartanConj 𝔥 n⁻¹ t
  have hb : R.cartanConj 𝔥 n b = t := by
    apply Subtype.ext
    simp only [b,coe_cartanConj,Subgroup.coe_inv,inv_inv]
    group
  have hr : StrongRotation (F.values (R.cartanConj 𝔥 n b)) := by
    rw [hb,← F.coords_toTorus hc ht,ht']
    exact Regular.strongRotation ha
  obtain ⟨g,hg⟩ := E.exists_extension (M.iso n.val).val
  have hi := M.intertwines E n g hg
  have hg' := hg.special_iff.mpr (M.iso n.val).property
  obtain ⟨p,hp,hp'⟩ := (soConjugate_iff_planeChange hn E E hr.1).mp ⟨⟨g,hg'⟩,hi b⟩
  refine ⟨p,⟨(planeChange_special (self_stable E) hn p).mp hp',
    planeSigns_eq_of_real hn E E hr.1 hp (hi b) hg⟩,fun t => ?_⟩
  let u := planeChange hn E E p
  let k : special m (complexUnit d) := ⟨u⁻¹ * g,
    (special m _).mul_mem ((special m _).inv_mem hp') hg'⟩
  have hk : u * k.val = g := mul_inv_cancel_left _ _
  have hq : u * chartRotation hn E (F.values (R.cartanConj 𝔥 n b)) =
      chartRotation hn E (F.values b) * u := planeChange_intertwines hn E E p hp
  have hc' := (rotation_centralizer_iff hn E hr k).mp (by
    apply mul_left_cancel (a := u)
    rw [← mul_assoc,hk,← mul_assoc,hq,mul_assoc,hk,hi])
  have hkt : k.val * chartRotation hn E (F.values (R.cartanConj 𝔥 n t)) =
      chartRotation hn E (F.values (R.cartanConj 𝔥 n t)) * k.val := by
    obtain ⟨x,hx⟩ := hc'
    rw [← hx,chartRotation,← map_mul,← map_mul,mul_comm]
  apply rotation_injective hn E
  apply mul_left_cancel (a := u)
  apply mul_right_cancel (b := k.val)
  rw [mul_assoc,← hkt,← mul_assoc,hk,hi,show u * chartRotation hn E (act p (F.values t)) =
    chartRotation hn E (F.values t) * u from planeChange_intertwines hn E E p rfl,mul_assoc,hk]

include M hind E in
/-- Every plane-preserving even signed move comes from a real normalizer element. -/
theorem exists_normalizer {p : Move s} (hp : PreservesPlanes hn z p) :
    ∃ n : N, ∀ t : H, F.values (R.cartanConj 𝔥 n t) = act p (F.values t) := by
  obtain ⟨a,ha⟩ := (planeChange_real_iff hn E E p 1).mpr ⟨hp.2,1,map_one _⟩
  rw [map_one,mul_one] at ha
  have hs := ha.special_iff.mp ((planeChange_special (self_stable E) hn p).mpr hp.1)
  obtain ⟨n,hn'⟩ := M.iso.surjective ⟨a,hs⟩
  have hn'' (t b : H) (h : F.values b = act p (F.values t)) : n⁻¹ * t.val * n = b.val := by
    rw [mul_assoc,inv_mul_eq_iff_eq_mul]
    apply M.iso.injective
    rw [map_mul,map_mul,hn',M.on_cartan,M.on_cartan]
    symm
    apply Subtype.ext
    apply (ha.mul (F.extends_realRotation hc ht hn E b)).unique
    rw [planeChange_intertwines hn E E p h]
    exact (F.extends_realRotation hc ht hn E t).mul ha
  have ex (t : H) : ∃ b : H, F.values b = act p (F.values t) := by
    obtain ⟨b,hb⟩ := F.toTorus_surjective hc ht hind (circleSubstitution p (F.toTorus hc ht t))
    exact ⟨b,by rw [← F.coords_toTorus hc ht,hb,coords_circleSubstitution,F.coords_toTorus]⟩
  have hmem : n ∈ N := by
    apply Subgroup.mem_normalizer_iff''.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨b,hb⟩ := ex ⟨x,hx⟩
      rw [show n⁻¹ * x * n = b.val from hn'' ⟨x,hx⟩ b hb]
      exact b.property
    · intro hx
      let b : H := ⟨_,hx⟩
      obtain ⟨t,ht'⟩ := F.toTorus_surjective hc ht hind
        ((circleSubstitution p).symm (F.toTorus hc ht b))
      have he := hn'' t b (by rw [← F.coords_toTorus hc ht t,ht',← coords_circleSubstitution,
        Equiv.apply_symm_apply,F.coords_toTorus])
      have he' : t.val = x := mul_left_cancel (mul_right_cancel he)
      exact he' ▸ t.property
  refine ⟨⟨n,hmem⟩,fun t => ?_⟩
  obtain ⟨b,hb⟩ := ex t
  rw [show R.cartanConj 𝔥 ⟨n,hmem⟩ t = b from Subtype.ext (hn'' t b hb),hb]

end RotationModel
end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
