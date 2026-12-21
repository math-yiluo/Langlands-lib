import Langlands.Endoscopy.Data.SL2CorootRestriction
import Langlands.Endoscopy.Data.TorusSplitting
import Langlands.Endoscopy.TransferFactor.EndoscopicGroup

/-! # The norm-one torus as the endoscopic group for SL₂ -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.Data.SL2EllipticTorus

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open GroupScheme.TorusPointsTensorGalois LocalDuality TransferFactor Parameter
open scoped _root_.CategoryTheory.MonObj

universe u v

/-- A torus exhausting the dual group leaves no nontrivial root homomorphism
for any weight detected by a torus point. -/
theorem eq_one_of_dualRootHom_of_range {Y : Type*} [AddCommGroup Y] {W : Type*} [Group W]
    {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
    (hr : ∀ g, (g, (1 : W)) ∈ grp → g ∈ j.range)
    {y : Y} {u : Multiplicative ℂ →* ComplexGL n} (hu : IsDualRootHom grp j y u)
    (t : Multiplicative Y →* ℂˣ) (ht : t (ofAdd y) ≠ 1) : u = 1 := by
  let z : ℂ := t (ofAdd y)
  have hz : z - 1 ≠ 0 := sub_ne_zero.mpr (fun h => ht (Units.ext h))
  refine MonoidHom.ext fun d => ?_
  let c := toAdd d / (z - 1)
  have hc : z * c = c + toAdd d := by
    dsimp [c]
    field_simp
    ring
  have hu' := hu.2 t (ofAdd c)
  have hcomm : j t * u (ofAdd c) = u (ofAdd c) * j t := by
    obtain ⟨s, hs⟩ := hr _ (hu.1 (ofAdd c))
    rw [← hs, ← map_mul, ← map_mul]
    apply congrArg j
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, mul_comm]
  change j t * u (ofAdd c) * (j t)⁻¹ = u (ofAdd (z * c)) at hu'
  rw [hcomm, mul_inv_cancel_right, hc, ofAdd_add, map_mul, ofAdd_toAdd] at hu'
  exact (mul_left_cancel (hu'.symm.trans (mul_one _).symm))

private theorem twoPow_ne_one {Y : Type*} [AddCommGroup Y] (e : Y ≃+ ℤ)
    {y : Y} (hy : y ≠ 0) :
    ((zpowersHom ℂˣ (Units.mk0 2 two_ne_zero)).comp e.toAddMonoidHom.toMultiplicative)
      (ofAdd y) ≠ 1 := by
  intro h
  change (Units.mk0 (2 : ℂ) two_ne_zero) ^ e y = 1 at h
  have hn := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) h
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow, Units.val_one, norm_one] at hn
  rw [show ‖(2 : ℂ)‖ = 2 by simp, zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)] at hn
  exact hy (e.injective (hn.trans (map_zero e).symm))

variable (F E K : Type u) [Field F] [CharZero F] [Field E] [Field K] [Algebra F E]
  [Algebra F K] [FiniteDimensional F E] [IsSepClosure F K]
  (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)
  {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  (q : W →ₜ* (K ≃ₐ[F] K)) (hq : DenseRange q)

local notation "H" => WeilGm.normOneCommGroupScheme (CommRingCat.of F) E
local notation "hH" => WeilGm.normOne_isTorus_of_finite_separable F E
local notation "D₀" => quadraticDatum τ q hq h₂
local notation "jH" => dualEmbedding F E K h₂ τ
local notation "WE" => weilStabilizer τ q
local notation "hWE" => Eq.trans (weilStabilizer_index τ q hq) h₂

local instance quadraticAffine : IsAffineHom (H).toGrp.X.hom :=
  (hH).isConnectedReductive_of_fieldSplitting.isAffineHom

local instance quadraticSmooth : Smooth (H).toGrp.X.hom := (hH).smooth

local notation "dH" => torusSplitting F K (H) (hH)

/-- The section of the endoscopic group in the Weyl representative coordinates. -/
def quadraticPinnedSection : W →* ComplexGL 3 := weylHom WE hWE

local notation "s₀" => quadraticPinnedSection F E K h₂ τ q hq

omit [CharZero F] in
theorem quadraticPinnedSection_mem (w : W) : (s₀ w, w) ∈ (D₀).group := by
  change (weylHom WE hWE w, w) ∈ endoscopicGroup WE hWE
  rw [mem_endoscopicGroup]
  simp

omit [IsTopologicalGroup W] in
theorem quadraticPinnedSection_action (w : W) (t : PinnedDualTorus (dH)) :
    s₀ w * jH t * (s₀ w)⁻¹ =
      jH (dualAct q.toMonoidHom (torusAction F K (H)) w t) :=
  (dualEmbedding_action F E K h₂ τ WE hWE q.toMonoidHom
    (mem_weilStabilizer τ q) w t).symm

/-- The connected dual of the elliptic datum, with its Weil action, is the
dual group of the norm-one torus with the identity splitting. -/
theorem quadratic_isEndoscopicGroup :
    IsEndoscopicGroup (D₀) (dH) q.toMonoidHom (jH) (fun _ => 1) := by
  have he := torusSplitting_isEmpty F K (H) (hH)
  have hr : ∀ g, (g, (1 : W)) ∈ (D₀).group → g ∈ (jH).range :=
    fun _ hg => (dualEmbedding_range_datum F E K h₂ τ WE hWE (weilStabilizer_isOpen τ q)).ge hg
  refine
    { rational := torusSplitting_isRational F K (H) (hH)
      torus_mem := fun t => (quadraticDualTorus F E K h₂ τ q hq).le_dual ⟨t, rfl⟩
      injective := dualEmbedding_injective F E K h₂ τ
      centralizer_le := fun g hg _ => hr g hg
      roots_eq := ?_
      root_hom := fun j => (he.false j).elim
      root_injective := fun j => (he.false j).elim
      galois := fun w => ⟨s₀ w, quadraticPinnedSection_mem F E K h₂ τ q hq w,
        quadraticPinnedSection_action F E K h₂ τ q hq w, fun j => (he.false j).elim⟩ }
  intro y hy
  constructor
  · rintro ⟨u, hne, hu⟩
    exact (hne (eq_one_of_dualRootHom_of_range hr hu _
      (twoPow_ne_one (quadraticCoordinate F E K h₂ τ) hy))).elim
  · rintro ⟨j, _⟩
    exact (he.false j).elim

theorem quadratic_isLGroupSplitting :
    IsLGroupSplitting (D₀).group (dH) q.toMonoidHom (jH) (fun _ => 1) (s₀) := by
  have hd := quadratic_isEndoscopicGroup F E K h₂ τ q hq
  have ha := quadraticPinnedSection_action F E K h₂ τ q hq
  have he := torusSplitting_isEmpty F K (H) (hH)
  refine ⟨hd, ?_, ha⟩
  exact
    { torus_mem := hd.torus_mem
      injective := hd.injective
      centralizer_le := hd.centralizer_le
      roots_eq := hd.roots_eq
      root_hom := hd.root_hom
      root_injective := hd.root_injective
      section_mem := quadraticPinnedSection_mem F E K h₂ τ q hq
      section_mul := map_mul (s₀)
      section_torus := fun w t => ⟨_, ha w t⟩
      section_root := fun _ j => (he.false j).elim }

theorem quadratic_isAdmissibleDualEmbedding
    {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)
    (i : a.torus ≅ H) :
    IsAdmissibleDualEmbedding (D := D₀) (TH := H) (T := a.torus)
      (dH) (jH) (Iso.refl _) i.inv
      (quadraticMatchedTorus F E K h₂ τ q hq a i) := by
  intro t
  apply congrArg (jH)
  apply MonoidHom.ext
  intro y
  change t (ofAdd (y.toAdd ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map i.inv)) =
    t (ofAdd (y.toAdd ≫ (𝟙 _ ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map i.inv)))
  rw [Category.id_comp]

end Langlands.Endoscopy.Data.SL2EllipticTorus
