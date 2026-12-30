import Langlands.Endoscopy.Weighted.FacetMotionRestriction
import Langlands.Endoscopy.Weighted.FacetOriginGaloisLifts
import Langlands.Endoscopy.Weighted.FacetOriginFrobeniusCoords
import Langlands.GroupScheme.SplitExistence.LieMatrix

/-! # Comparing chart reductions across full-rank inclusions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable OriginCoords
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 120000

variable {D : BasedDatum.{i,x,y}} {I R R₀ : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {C₀ : Chart R₀ P} {S : SplitChart R k} {S₀ : SplitChart R₀ k}
    {h : R ⊆ R₀} {j : C.G ⟶ C₀.G} {f : S.G ⟶ S₀.G}

local notation "K" => SeparableClosure F
local notation "Ω" => AlgebraicClosure k
local notation "O" => sepClosureIntegers F

/-- A point fixing the whole toral tangent space pointwise is toral. -/
def OriginToralRigidityStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {W : Words I} {S : SplitChart R k}, S.NormalizedBy W → S.Rational →
  ∀ d : GeometricLie.Points (AlgebraicClosure k) S.G,
    (∀ v, GroupScheme.adjoint S.G (AlgebraicClosure k) d (S.expand (v, 0)) = S.expand (v, 0)) →
    ∃ t, S.point t = d

/-- Compatibility of integrality under the inclusion, together with the
weaker requirement that the smaller reduction kernel map to elements of
$p$-power order after ambient reduction. -/
def OriginSectionRestrictionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {W : Words I} {h : R ⊆ R₀} {C : Chart R P} {C₀ : Chart R₀ P} {j : C.G ⟶ C₀.G}
    {S : SplitChart R k} {S₀ : SplitChart R₀ k},
    C₀.NormalizedBy W → C₀.Restricts C h j →
  ∀ (M : C.OriginModel S) (M₀ : C₀.OriginModel S₀)
    (x : GeometricLie.Points (SeparableClosure F) C.G),
    ((∃ z, M.ReducesPoint x z) ↔ ∃ z, M₀.ReducesPoint (x ≫ j.hom.hom) z) ∧
    (M.ReducesPoint x 1 → ∀ z, M₀.ReducesPoint (x ≫ j.hom.hom) z →
      ∃ n : ℕ, z ^ (ringChar k ^ n) = 1)

namespace Chart.OriginModel

variable (M : C.OriginModel S) (M₀ : C₀.OriginModel S₀)
    (hj : C₀.Restricts C h j) (hf : S₀.Restricts S h f)

private theorem coords_insert {X : Additive (lieKernel C.G K)} {z : Residues R k}
    (hj : C₀.Restricts C h j) (hx : B.ReducesCoords (C.expand.symm X) z) :
    B.ReducesCoords (C₀.expand.symm (Lie.targetMapLinear j K X)) (z.1, insertRoots h z.2) := by
  obtain ⟨⟨t, v⟩, rfl⟩ := C.expand.surjective X
  rw [LinearEquiv.symm_apply_apply] at hx
  rw [hj.expand, LinearEquiv.symm_apply_apply]
  refine ⟨hx.1, fun a => ?_⟩
  by_cases ha : a.val ∈ R
  · simpa only [insertRoots, dite_eq_left ha] using hx.2 ⟨a, ha⟩
  · simp only [insertRoots, dite_eq_right ha]
    exact ⟨zero_mem _, map_zero B.integerResidue⟩

include hj hf in
/-- Adjoint actions on the reduced Lie algebra of the smaller group agree
after applying its differential inclusion. -/
theorem adjoint_restrict {x : GeometricLie.Points K C.G} {y : GeometricLie.Points Ω S.G}
    {z : GeometricLie.Points Ω S₀.G} (hx : M.ReducesPoint x y)
    (hx₀ : M₀.ReducesPoint (x ≫ j.hom.hom) z) (Y : Additive (lieKernel S.G Ω)) :
    GroupScheme.adjoint S₀.G Ω z (Lie.targetMapLinear f Ω Y) = Lie.targetMapLinear f Ω (GroupScheme.adjoint S.G Ω y Y) := by
  obtain ⟨s, rfl, rfl⟩ := hx
  obtain ⟨s₀, hs₀, rfl⟩ := hx₀
  obtain ⟨⟨v, c⟩, rfl⟩ := S.expand.surjective Y
  obtain ⟨X, hX⟩ := lift_coords C (v, c)
  let g := (sectionsEquiv C.G).symm (M.model.integralPointMap s)
  have hi : M.model.integralPointMap s ∈ M.model.integralPoints := ⟨s, rfl⟩
  have hX' : C.splitBound 0 0 (GroupScheme.adjoint C.G K g X) :=
    (((M.mem_integralPoints _).mp hi).2 X).mpr ((bound_iff C X).mpr ⟨_, hX⟩)
  obtain ⟨⟨v', c'⟩, hY⟩ := (bound_iff C _).mp hX'
  have he := M.adjoint s X (v, c) (v', c') hX hY
  change _ = GroupScheme.adjoint S.G Ω (M.reduce s) _ at he
  rw [← he, hf.expand, hf.expand]
  symm
  apply M₀.adjoint s₀ (Lie.targetMapLinear j K X) _ _ (coords_insert hj hX)
  rw [hs₀, ← SplitExistence.targetMapLinear_adjoint]
  exact coords_insert hj hY

private theorem residue_units (B : TameFrame A) :
    Function.Surjective (Units.map B.integerResidue.toMonoidHom).toAdditive := by
  intro u
  have hs : Function.Surjective B.integerResidue :=
    B.extensionIntegersResidue.surjective.comp IsLocalRing.residue_surjective
  obtain ⟨x, hx⟩ := hs (u.toMul : Ω)
  have hu : IsUnit x := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit x).mp
    intro h
    apply u.toMul.ne_zero
    rw [← hx]
    change B.extensionIntegersResidue (IsLocalRing.residue O x) = 0
    rw [h, map_zero]
  exact ⟨Additive.ofMul hu.unit, Additive.toMul.injective (Units.ext hx)⟩

/-- Lift a smaller residue torus point using the common character labels in
the ambient generic chart. -/
private theorem lift_labels (C₀ : Chart R₀ P) (S : SplitChart R k)
    (z : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp Ω) :
    ∃ a : Lie.AffinePoints C₀.p.toSplitPinning.torus.toGrp K, ∀ χ : D.X,
      B.ReducesTo (Lie.characterValue (C₀.L.weight χ) a : K)
        (Lie.characterValue (S.L.weight χ) z : Ω) := by
  let φ : D.X →+ Additive Ωˣ :=
    { toFun := fun χ => Additive.ofMul (Lie.characterValue (S.L.weight χ) z)
      map_zero' := by rw [map_zero, Lie.characterValue_zero]; rfl
      map_add' := fun χ ψ => by
        change Additive.ofMul _ = Additive.ofMul
          (Lie.characterValue (S.L.weight χ) z * Lie.characterValue (S.L.weight ψ) z)
        apply congrArg Additive.ofMul
        rw [map_add]
        unfold Lie.characterValue
        rw [← map_mul]
        exact congrArg _ (comp_groupHom_add z _ _) }
  obtain ⟨g, hg⟩ := Module.projective_lifting_property
    (Units.map B.integerResidue.toMonoidHom).toAdditive.toIntLinearMap φ.toIntLinearMap
    (residue_units B)
  let inc := (Units.map (sepClosureIntegers F).subtype.toMonoidHom).toAdditive
  let ψ := inc.comp (g.comp C₀.L.weight.symm.toLinearMap).toAddMonoidHom
  obtain ⟨a, ha⟩ := EquivariantCharacterValueDescent.exists_characterValue_eq C₀.p.isSplitTorus ψ
  refine ⟨a, fun χ => ?_⟩
  rw [ha]
  change B.ReducesTo ((g (C₀.L.weight.symm (C₀.L.weight χ))).toMul.val.val : K) _
  rw [LinearEquiv.symm_apply_apply]
  exact ⟨(g χ).toMul.val.property, congrArg (fun u : Additive Ωˣ => (u.toMul : Ω))
    (LinearMap.congr_fun hg χ)⟩

include hj hf in
theorem torus_restrict (t : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp Ω) :
    ∃ x, M.ReducesPoint x (S.point t) ∧
      M₀.ReducesPoint (x ≫ j.hom.hom) (S.point t ≫ f.hom.hom) := by
  obtain ⟨a, ha⟩ := lift_labels C₀ S t
  obtain ⟨s₀, t₀, hs₀, ht₀, hr₀⟩ := M₀.torus a fun χ => (ha χ).choose
  obtain ⟨t', he, ht'⟩ := hf.torus t₀
  have het : t' = t := S.torus_ext fun χ => (ht' χ).trans
    (Units.ext ((ht₀ χ).choose_spec.symm.trans (ha χ).choose_spec))
  subst t'
  obtain ⟨b, hb, hv⟩ := hj.torus a
  have hc (χ : D.X) : B.ReducesTo (Lie.characterValue (C.L.weight χ) b : K)
      (Lie.characterValue (S.L.weight χ) t : Ω) := by rw [hv]; exact ha χ
  obtain ⟨s, t', hs, ht', hr⟩ := M.torus b fun χ => (hc χ).choose
  have het : t' = t := S.torus_ext fun χ => Units.ext
    ((ht' χ).choose_spec.symm.trans (hc χ).choose_spec)
  subst t'
  refine ⟨C.point b, ⟨s, (MulEquiv.symm_apply_eq _).mpr hs, hr⟩, ?_⟩
  rw [hb, he]
  exact ⟨s₀, (MulEquiv.symm_apply_eq _).mpr hs₀, hr₀⟩

private theorem reduction_mul {x x' : GeometricLie.Points K C.G} {y y' : GeometricLie.Points Ω S.G}
    (hx : M.ReducesPoint x y) (hx' : M.ReducesPoint x' y') : M.ReducesPoint (x * x') (y * y') := by
  obtain ⟨s, rfl, rfl⟩ := hx
  obtain ⟨t, rfl, rfl⟩ := hx'
  exact ⟨s * t, by rw [map_mul, map_mul], map_mul _ _ _⟩

variable (hrig : ∀ d : GeometricLie.Points (AlgebraicClosure k) S₀.G,
    (∀ v, GroupScheme.adjoint S₀.G (AlgebraicClosure k) d (S₀.expand (v, 0)) = S₀.expand (v, 0)) → ∃ t, S₀.point t = d)

include hj hf hrig in
private theorem reduction_in_range {x : GeometricLie.Points K C.G} {y : GeometricLie.Points Ω S.G}
    {z : GeometricLie.Points Ω S₀.G} (hx : M.ReducesPoint x y)
    (hz : M₀.ReducesPoint (x ≫ j.hom.hom) z) :
    ∃ w : GeometricLie.Points Ω S.G, w ≫ f.hom.hom = z := by
  let d := (y ≫ f.hom.hom)⁻¹ * z
  have had (v : ToralPoint D Ω) :
      GroupScheme.adjoint S₀.G Ω d (S₀.expand (v, 0)) = S₀.expand (v, 0) := by
    have he := adjoint_restrict M M₀ hj hf hx hz (S.expand (v, 0))
    rw [SplitExistence.targetMapLinear_adjoint, hf.expand, insertRoots_zero] at he
    unfold d
    rw [map_mul, Module.End.mul_apply,
      he, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  obtain ⟨t, ht⟩ := hrig d had
  obtain ⟨t', ht', _⟩ := hf.torus t
  refine ⟨y * S.point t', ?_⟩
  rw [MonObj.mul_comp, ht', ht]
  exact mul_inv_cancel_left _ _

variable (hsec : ∀ x : GeometricLie.Points (SeparableClosure F) C.G,
    ((∃ z, M.ReducesPoint x z) ↔ ∃ z, M₀.ReducesPoint (x ≫ j.hom.hom) z) ∧
    (M.ReducesPoint x 1 → ∀ z, M₀.ReducesPoint (x ≫ j.hom.hom) z →
      ∃ n : ℕ, z ^ (ringChar k ^ n) = 1))

include hj hf hrig hsec in
/-- With integrality and kernel control, the map on reductions is determined
by its adjoint on the subsystem and its values on the full torus. -/
theorem restriction_of_sections (x : GeometricLie.Points K C.G) (z : GeometricLie.Points Ω S₀.G) :
    M₀.ReducesPoint (x ≫ j.hom.hom) z ↔ ∃ y, M.ReducesPoint x y ∧ y ≫ f.hom.hom = z := by
  let : Mono f.hom.hom := hf.closed.mono_overHom
  let g : M.model.integralSections →* GeometricLie.Points K C.G :=
    (sectionsEquiv C.G).symm.toMonoidHom.comp M.model.integralPointMap
  have hg (s) : M.ReducesPoint (g s) (M.reduce s) := ⟨s, rfl, rfl⟩
  have hm (s) : ∃ y : GeometricLie.Points Ω S.G,
      M₀.ReducesPoint (g s ≫ j.hom.hom) (y ≫ f.hom.hom) := by
    obtain ⟨y₀, hy₀⟩ := (hsec (g s)).1.mp ⟨_, hg s⟩
    obtain ⟨y, rfl⟩ := reduction_in_range M M₀ hj hf hrig (hg s) hy₀
    exact ⟨y, hy₀⟩
  choose ρ hρ using hm
  have hmul (s t) : ρ (s * t) = ρ s * ρ t := by
    apply (cancel_mono f.hom.hom).mp
    have h := hρ (s * t)
    rw [map_mul, MonObj.mul_comp] at h
    rw [MonObj.mul_comp]
    exact M₀.reducesPoint_unique h (M₀.reduction_mul (hρ s) (hρ t))
  let p := MonoidHom.mk' ρ hmul
  have had (s) : GroupScheme.adjoint S.G Ω (p s) = GroupScheme.adjoint S.G Ω (M.reduce s) := by
    apply LinearMap.ext
    intro Y
    apply Lie.targetMapLinear_injective f Ω
    rw [SplitExistence.targetMapLinear_adjoint]
    exact adjoint_restrict M M₀ hj hf (hg s) (hρ s) Y
  have hker : M.reduce.ker ≤ p.ker := by
    intro s hs
    change M.reduce s = 1 at hs
    have hs' := hg s
    rw [hs] at hs'
    obtain ⟨n, hn⟩ := (hsec (g s)).2 hs' _ (hρ s)
    refine S.eq_one_of_adjoint_of_pow (p s) ?_ n ?_
    · rw [had, hs, map_one]
    · apply (cancel_mono f.hom.hom).mp
      rw [MonObj.pow_comp, MonObj.one_comp]
      exact hn
  let q := M.reduce.liftOfSurjective M.reduce_surjective ⟨p, hker⟩
  have hq (s) : q (M.reduce s) = p s := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have he : q = MonoidHom.id _ := by
    apply S.hom_ext_of_adjoint
    · intro y
      obtain ⟨s, rfl⟩ := M.reduce_surjective y
      rw [hq, had, MonoidHom.id_apply]
    · intro t
      obtain ⟨a, ⟨s, hs, hs'⟩, ha⟩ := torus_restrict M M₀ hj hf t
      change g s = a at hs
      have hb := hρ s
      rw [hs] at hb
      rw [← hs', hq, MonoidHom.id_apply, hs']
      exact (cancel_mono f.hom.hom).mp (M₀.reducesPoint_unique hb ha)
  have hmap (y) (hy : M.ReducesPoint x y) : M₀.ReducesPoint (x ≫ j.hom.hom) (y ≫ f.hom.hom) := by
    obtain ⟨s, rfl, rfl⟩ := hy
    have h := hq s
    rw [he, MonoidHom.id_apply] at h
    exact h.symm ▸ (show M₀.ReducesPoint (g s ≫ j.hom.hom) (p s ≫ f.hom.hom) from hρ s)
  constructor
  · intro hz
    obtain ⟨y, hy⟩ := (hsec x).1.mpr ⟨z, hz⟩
    exact ⟨y, hy, M₀.reducesPoint_unique (hmap y hy) hz⟩
  · rintro ⟨y, hy, rfl⟩
    exact hmap y hy

end Chart.OriginModel

theorem originRestriction_of_sections (ht : OriginToralRigidityStatement.{i,x,y,r})
    (hs : OriginSectionRestrictionStatement.{i,x,y,r,u}) : OriginRestrictionStatement.{i,x,y,r,u} := by
  intro D I R R₀ k _ _ N hp hr F _ _ _ _ A B P W h C C₀ j S S₀ f hn hj hn' hr' hf M M₀
  exact Chart.OriginModel.restriction_of_sections M M₀ hj hf (ht hp hr hn' hr') (hs hp hr hn hj M M₀)

end Langlands.Endoscopy.Weighted.Facet
