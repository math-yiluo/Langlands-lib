import Langlands.Stabilization.Elliptic.OuterActionLift
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.PinnedSplitting
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.MatrixGroup
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.MatrixConjugation
import Langlands.GroupScheme.Reductive.SplitPinningExistenceProof
import Langlands.GroupScheme.Torus.StrictHenselianMaximalReduction
import Langlands.GroupScheme.Reductive.CharZeroSemisimplicityProof
import Langlands.GroupScheme.Reductive.SemisimpleIdentityComponent.RationalBridge
import Langlands.GroupScheme.Reductive.ToPseudoReductive

/-! # Proof of the continuous homomorphic lift of an outer action -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Elliptic

namespace QuasiSplitRealization

/-- A Zariski-closed subgroup of `GL_n(ℂ)`, connected in the classical topology and with no
nontrivial normal subgroup of unipotent matrices, is the image on complex points of a closed
embedding of a connected reductive complex group scheme. -/
theorem exists_matrixGroup_of_algebraic {n : ℕ} (H : Subgroup (ComplexGL n))
    (ha : StandardModel.Algebraic H) (hconn : IsConnected (H : Set (ComplexGL n)))
    (hu : ∀ N : Subgroup H, N.Normal → (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) :
    ∃ (G : GroupScheme (Spec (CommRingCat.of ℂ))) (ρ : MatrixRepresentation G (Fin n)),
      IsConnectedReductive G ∧ IsClosedSubgroup ρ ∧ ρ.rationalMatrix.range = H := by
  let L : MatrixLGroup Unit := ⟨n, H.prod ⊤, by
    convert hconn using 1
    ext g
    simp [Subgroup.mem_prod]⟩
  have hd : L.dual = H := by
    ext g
    simp [L, MatrixLGroup.dual, Subgroup.mem_prod]
  obtain ⟨G, ρ, hG, hρ, hr⟩ := exists_matrixGroup L (by
      intro x hx
      rw [hd] at hx ⊢
      exact ha x hx) (by rw [hd]; exact hu)
  exact ⟨G, ρ, hG, hρ, hr.trans hd⟩

variable {G : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom G.X.hom]
  {n : ℕ} (ρ : MatrixRepresentation G (Fin n))

/-- The outer action of the matrix normalizer of a closed embedding of a pinned connected
reductive group: a homomorphism to the based root-datum automorphisms which is trivial on
every normalizing matrix acting on the image like an element of the image, and such that the
pinned lift of the image of a normalizing matrix `x` is implemented by `ρ(g) x` for some
complex point `g`. -/
theorem exists_normalizerOuterAction (p : SplitPinning G) (hρ : IsClosedSubgroup ρ) :
    ∃ f : Subgroup.normalizer (ρ.rationalMatrix.range : Set (ComplexGL n)) →*
        p.basedRootDatumAut,
      (∀ x : Subgroup.normalizer (ρ.rationalMatrix.range : Set (ComplexGL n)),
        ∀ h ∈ ρ.rationalMatrix.range, (∀ y ∈ ρ.rationalMatrix.range,
          x.val * y * x.val⁻¹ = h * y * h⁻¹) → f x = 1) ∧
      ∀ x, ∃ g : rationalPoints G,
        Implements ρ (ρ.rationalMatrix g * x.val) (p.basedRootDatumAutLift (f x)) := by
  have hG := p.isConnectedReductive
  let N := Subgroup.normalizer (ρ.rationalMatrix.range : Set (ComplexGL n))
  have h : ∀ x : N, ∃ σ : CategoryTheory.Aut G, Implements ρ x.val σ := by
    intro x
    obtain ⟨e, he⟩ := exists_lift_conj ρ hρ hG x.val x.property
    exact ⟨Aut.of e, he⟩
  choose f hf using h
  let α : N →* CategoryTheory.Aut G := {
    toFun := f
    map_one' := implements_unique ρ hρ hG (hf 1) (implements_one ρ)
    map_mul' x y := implements_unique ρ hρ hG (hf (x * y))
      (implements_mul ρ (hf x) (hf y)) }
  obtain ⟨A, q, hq⟩ := adjointQuotientExistence ℂ G hG
  obtain ⟨inn, π, hinn, -, hker, hπ⟩ := pinnedAutomorphismGroup ℂ G A p q hq
  have hinner (g : rationalPoints G) : π (Aut.of (G.innerIso g)) = 1 := by
    change Aut.of (G.innerIso g) ∈ π.ker
    rw [hker]
    exact ⟨g ≫ q.hom.hom, (hinn _).trans (congrArg Aut.of
      (SplitPinning.innerAction_basePointIso_lift hq g))⟩
  refine ⟨π.comp α, fun x h hh hx => ?_, fun x => ?_⟩
  · obtain ⟨g, rfl⟩ := hh
    have h1 : Implements ρ (ρ.rationalMatrix g) (α x) := fun y =>
      (hf x y).trans (hx _ ⟨y, rfl⟩)
    have he : α x = Aut.of (G.innerIso g) :=
      implements_unique ρ hρ hG h1 (implements_inner ρ g)
    rw [MonoidHom.comp_apply, he, hinner]
  · have hm : p.basedRootDatumAutLift (π (α x)) * (α x)⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, hπ, map_inv, mul_inv_cancel]
    rw [hker] at hm
    obtain ⟨a, ha⟩ := hm
    obtain ⟨g, rfl⟩ := hq.exists_basePoint_lift a
    rw [hinn, SplitPinning.innerAction_basePointIso_lift hq g] at ha
    refine ⟨g, ?_⟩
    rw [MonoidHom.comp_apply, (eq_mul_inv_iff_mul_eq.mp ha).symm]
    exact implements_mul ρ (implements_inner ρ g) (hf x)

end QuasiSplitRealization

open QuasiSplitRealization

/-- The continuous homomorphic lift of an outer action on a reductive matrix group. -/
theorem outerActionLift : OuterActionLiftStatement := by
  intro W _ _ _ n H E ha hconn hu hfib hsurj hU
  obtain ⟨U, hUo, hU⟩ := hU
  obtain ⟨G, ρ, hG, hρ, hr⟩ := exists_matrixGroup_of_algebraic H ha hconn hu
  have := hG.isAffineHom
  have := hG.smooth
  have : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ G.X.hom
  have hss : ρ.IsSemisimple :=
    (ρ.isSemisimpleStable_iff_rationalRepresentation).2
      (reductiveCharZeroSemisimplicityStatement ℂ G hG.isPseudoReductive (Fin n) ρ)
  obtain ⟨T, i, hi, hT⟩ := exists_isMaximalTorus_isSplitTorus_of_isSepClosed G
  obtain ⟨p⟩ := splitPinningExistence ℂ G hG T hT i hi
  obtain ⟨f, hf1, hfimp⟩ := exists_normalizerOuterAction ρ p hρ
  obtain ⟨s, hs⟩ := exists_implementedAut_section ρ p hss
  -- Elements of `E` normalize `H`.
  have hconj : ∀ z ∈ E, ∀ y ∈ H, z.1 * y * z.1⁻¹ ∈ H := by
    intro z hz y hy
    rw [← hfib] at hy ⊢
    have hm := E.mul_mem (E.mul_mem hz hy) (E.inv_mem hz)
    convert hm using 1
    exact Prod.ext (by simp) (by simp)
  have hmemN : ∀ x ∈ E,
      x.1 ∈ Subgroup.normalizer (ρ.rationalMatrix.range : Set (ComplexGL n)) := by
    intro x hx
    rw [hr, Subgroup.mem_normalizer_iff]
    intro y
    refine ⟨hconj x hx y, fun hy => ?_⟩
    have hm := hconj x⁻¹ (E.inv_mem hx) _ hy
    simpa [mul_assoc] using hm
  let toN : E →* Subgroup.normalizer (ρ.rationalMatrix.range : Set (ComplexGL n)) :=
    { toFun := fun x => ⟨x.val.1, hmemN x.val x.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let F : E →* p.basedRootDatumAut := f.comp toN
  -- `F` only depends on the image in `W`.
  have hwd : ∀ x y : E, x.val.2 = y.val.2 → F x = F y := by
    intro x y hxy
    have h1 : (x * y⁻¹).val.2 = 1 := by
      change x.val.2 * (y.val.2)⁻¹ = 1
      rw [hxy, mul_inv_cancel]
    have h2 : (x * y⁻¹).val.1 ∈ H := by
      rw [← hfib]
      convert (x * y⁻¹).property using 1
      exact Prod.ext rfl h1.symm
    have h2' : (x * y⁻¹).val.1 ∈ ρ.rationalMatrix.range := by rw [hr]; exact h2
    have h3 : F (x * y⁻¹) = 1 := hf1 (toN (x * y⁻¹)) _ h2' (fun _ _ => rfl)
    rw [map_mul, map_inv, mul_inv_eq_one] at h3
    exact h3
  choose g hg using hsurj
  let a : W →* p.basedRootDatumAut :=
    { toFun := fun w => F ⟨(g w, w), hg w⟩
      map_one' := (hwd ⟨(g 1, 1), hg 1⟩ 1 rfl).trans (map_one F)
      map_mul' := fun v w => by
        rw [← map_mul]
        exact hwd _ _ rfl }
  have ha_eq : ∀ x : E, a x.val.2 = F x := fun x => hwd _ _ rfl
  have hmem : ∀ w, a w ∈ implementedAut ρ p := by
    intro w
    obtain ⟨g', hg'⟩ := hfimp (toN ⟨(g w, w), hg w⟩)
    exact ⟨_, hg'⟩
  let a' : W →* implementedAut ρ p := a.codRestrict (implementedAut ρ p) hmem
  let c : W →* ComplexGL n := s.comp a'
  have hc : ∀ w, Implements ρ (c w) (p.basedRootDatumAutLift (a w)) := fun w => hs (a' w)
  have ha1 : ∀ w ∈ U, a w = 1 := by
    intro w hw
    obtain ⟨h, hh, hh'⟩ := hU (g w, w) (hg w) hw
    have hh'' : ∀ y ∈ ρ.rationalMatrix.range, g w * y * (g w)⁻¹ = h * y * h⁻¹ := by
      rw [hr]; exact hh'
    exact hf1 (toN ⟨(g w, w), hg w⟩) h (by rw [hr]; exact hh) hh''
  have hc1 : ∀ w ∈ U, c w = 1 := by
    intro w hw
    have h1 : a' w = 1 := Subtype.ext (ha1 w hw)
    change s (a' w) = 1
    rw [h1, map_one]
  have hcont : Continuous c := by
    apply continuous_of_continuousAt_one c
    have hev : (fun _ : W => (1 : ComplexGL n)) =ᶠ[𝓝 1] c := by
      filter_upwards [hUo.mem_nhds U.one_mem] with w hw using (hc1 w hw).symm
    exact continuousAt_const.congr hev
  have hnorm : ∀ w, ∀ y ∈ H, c w * y * (c w)⁻¹ ∈ H := by
    intro w y hy
    rw [← hr] at hy ⊢
    obtain ⟨y', rfl⟩ := hy
    rw [← hc w y']
    exact ⟨_, rfl⟩
  refine ⟨c, hcont, hnorm, fun x hx => ?_⟩
  obtain ⟨g', hg'⟩ := hfimp (toN ⟨x, hx⟩)
  have hcx : Implements ρ (c x.2) (p.basedRootDatumAutLift (f (toN ⟨x, hx⟩))) := by
    have h1 := hc x.2
    rwa [show a x.2 = f (toN ⟨x, hx⟩) from ha_eq ⟨x, hx⟩] at h1
  set r := ρ.rationalMatrix g'
  refine ⟨(c x.2)⁻¹ * r⁻¹ * c x.2, ?_, ?_⟩
  · have hm := hnorm x.2⁻¹ r⁻¹ (by rw [← hr]; exact ⟨g'⁻¹, map_inv _ _⟩)
    have e1 : c x.2⁻¹ = (c x.2)⁻¹ := map_inv c x.2
    rw [e1, inv_inv] at hm
    exact hm
  · intro y hy
    rw [← hr] at hy
    obtain ⟨y', rfl⟩ := hy
    have e : r * x.1 * ρ.rationalMatrix y' * (r * x.1)⁻¹ =
        c x.2 * ρ.rationalMatrix y' * (c x.2)⁻¹ := (hg' y').symm.trans (hcx y')
    calc x.1 * ρ.rationalMatrix y' * x.1⁻¹
        = r⁻¹ * (r * x.1 * ρ.rationalMatrix y' * (r * x.1)⁻¹) * r := by group
      _ = r⁻¹ * (c x.2 * ρ.rationalMatrix y' * (c x.2)⁻¹) * r := by rw [e]
      _ = c x.2 * ((c x.2)⁻¹ * r⁻¹ * c x.2) * ρ.rationalMatrix y' *
            (c x.2 * ((c x.2)⁻¹ * r⁻¹ * c x.2))⁻¹ := by group

end Langlands.Stabilization.Elliptic
