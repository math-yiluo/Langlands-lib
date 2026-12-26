import Langlands.Endoscopy.Weighted.FacetHeightCosets
import Langlands.Endoscopy.Weighted.FacetFibreLawReduction
import Langlands.Endoscopy.Weighted.FacetSpecialTameProof
import Langlands.Endoscopy.Weighted.FacetPairedReduction
import Langlands.Endoscopy.Weighted.FacetFixerImage
import Langlands.Endoscopy.Weighted.FacetModelTame

/-! # From grade kernels and fibre laws to the height law -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

/-- The untranslated joint law of the height and the permutation of one
enclosing grade. This isolates the third clause of `HeightLawStatement`
without the volume and translation comparisons. Finiteness of the two
grades can be recovered by `finiteGrade`. -/
def OuterMassStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k} {t₀ : Transport R₀ k}
    {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v →
    t₀.Invariant e → t₀.Position v₀ → t₀.Position v →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      {Y₀ : Inherited t₀ S W v₀ e P} {Y₀' : Inherited t₀ S W v₀ e P'}
      {Z : Residual t v} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀} {U₀' : Y₀'.At Z₀}
      (U : Y.At Z) (U' : Y'.At Z) (j : U.Inclusion U₀) (j' : U'.Inclusion U₀')
      (J : Y.Parabolic T q) (J' : Y'.Parabolic T q) (H : t.flat e T) (σ : Equiv.Perm (t₀.grade v d)),
    J.outerMass U j d H σ = J'.outerMass U' j' d H σ

theorem HeightLawStatement.outerMass (h : HeightLawStatement.{i,x,y,r,u,u',w}) :
    OuterMassStatement.{i,x,y,r,u,u',w} := by
  intro D I R R₀ S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t t₀ v₀ v d N
    hp hr he h₀ hv he₁ h₁ hv₁ Y Y' Y₀ Y₀' Z Z₀ U₀ U₀' U U' j j' J J'
  exact ((h (T := T) (q := q) hp hr he h₀ hv (finiteGrade t v d) U U').2 J J').2.1
    j j' he₁ h₁ hv₁ (finiteGrade t₀ v d)

namespace CosetAverage

variable {G Γ : Type*} [Group G] [Group Γ] {K : Subgroup G}

private theorem mem_kernel (ρ : K →* Γ) (g : K) :
    g.val ∈ ρ.ker.map K.subtype ↔ ρ g = 1 := by
  constructor
  · rintro ⟨b, hb, he⟩
    exact K.subtype_injective he ▸ hb
  · exact fun hg => ⟨g, hg, rfl⟩

private theorem representatives (ρ : K →* Γ) (A : Subgroup Γ) (hr : ρ.range = A) :
    ∃ x : A → K, (∀ a, ρ (x a) = a.val) ∧
      ∀ g ∈ K, ∃! a, (x a).val⁻¹ * g ∈ ρ.ker.map K.subtype := by
  have h (a : A) : ∃ g, ρ g = a.val := hr.ge a.property
  choose x hx using h
  exact ⟨x, hx, transversal ρ (mem_kernel ρ) A hr x hx⟩

variable [TopologicalSpace G]

private theorem isOpen_kernel (ho : IsOpen (K : Set G)) (ρ : K →* Γ)
    (hc : IsLocallyConstant ρ) : IsOpen (ρ.ker.map K.subtype : Set G) :=
  ho.isOpenMap_subtype_val _ (hc.isOpen_fiber 1)

private theorem finite_image (hk : IsCompact (K : Set G)) (ρ : K →* Γ)
    (hc : IsLocallyConstant ρ) : Finite ρ.range := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  exact hc.range_finite.to_subtype

end CosetAverage

namespace Inherited

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
  {P' : TameGrading B'} {Y' : Inherited t S W v₀ e P'}

private local instance pt {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    MeasurableSpace (rationalPoints G) := borel _

namespace At

variable (U : Y.At Z)

theorem locallyConstant_gradePerm : IsLocallyConstant U.gradePerm :=
  U.locallyConstant_red.comp Z.gradePerm

theorem range_gradePerm : U.gradePerm.range = Z.gradePerm.range := by
  ext σ
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨U.compact.red g, rfl⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨g, rfl⟩ := U.compact.onto a
    exact ⟨g, rfl⟩

theorem Inclusion.locallyConstant_jointPerm {R₀ : Set D.I} {t₀ : Transport R₀ k}
    {Y₀ : Inherited t₀ S W v₀ e P} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀}
    {U : Y.At Z} (j : U.Inclusion U₀) (d : ℚ) : IsLocallyConstant (j.jointPerm d) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp U.locallyConstant_gradePerm g,
    (IsLocallyConstant.iff_eventually_eq _).mp (j.locallyConstant_action d) g] with b hb hb'
  exact Prod.ext hb hb'

/-- The volume formula with a residual group at each of the two positions.
The special compact has mass one. -/
theorem volume_mul_card (hK : GradeKernelVolumeStatement.{i,x,y,r,u})
    (hG : GradeKernelOpenStatement.{i,x,y,r,u}) {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (h₀ : t.Position v₀) (hv : t.Position v) {M : Residual t v₀} (L : Y.f.Reduction M) :
    U.volume * (Nat.card M.gradePerm.range * Real.sqrt (Nat.card (t.grade v 0))) =
      Nat.card Z.gradePerm.range * Real.sqrt (Nat.card (t.grade v₀ 0)) := by
  have h := fixer_volume_mul hK hG hp hr Y.words Y.realizes h₀ Y.base
    Y.f h₀ hv Y.base.model Y.base.points
  have red : Y.f.Reduction Z := Compact.Full.reduction (U := U.compact) U.full
  rw [L.range_gradePerm, red.range_gradePerm] at h
  have he : (U.compact.K : Set (rationalPoints Y.C.G)) = {g | Y.C.Fixes v g} :=
    Set.ext U.full
  rw [volume, he]
  exact h

/-- The base position is tame, so a common reduction there suffices for
the normalization. At `v` the two reductions are already given. -/
theorem volume_eq_of_gradeKernelVolume
    (hK : GradeKernelVolumeStatement.{i,x,y,r,u}) (hK' : GradeKernelVolumeStatement.{i,x,y,r,u'})
    (hG : GradeKernelOpenStatement.{i,x,y,r,u}) (hG' : GradeKernelOpenStatement.{i,x,y,r,u'})
    {K : TameCompatibility.{i,x,y,r,u}} {K' : TameCompatibility.{i,x,y,r,u'}}
    (hD : TameDescentStatement K K') {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (h₀ : t.Position v₀) (hv : t.Position v) (U' : Y'.At Z) :
    U.volume = U'.volume := by
  have ht := specialTameStatement hp hr Y.words Y.realizes h₀ Y.base.special
  obtain ⟨M, _, L, L', _⟩ := hD hp hr Y.words Y'.words Y.realizes Y'.realizes h₀ ht Y.f Y'.f
  have hn := Y.f.card_range_ne_zero (fun d => Y.realizes.leading_range d h₀ Y.f)
    (hG hp hr Y.words Y.realizes Y.f h₀)
    (fullFixerTopology hp hr Y.words Y.realizes h₀).2
  rw [L.range_gradePerm] at hn
  have : Finite (t.grade v 0) := finiteGrade t v 0
  have hs : 0 < (Nat.card (t.grade v 0) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  exact mul_right_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hn) (Real.sqrt_ne_zero'.mpr hs))
    ((U.volume_mul_card hK hG hp hr h₀ hv L).trans (U'.volume_mul_card hK' hG' hp hr h₀ hv L').symm)

end At

namespace Parabolic

open CosetAverage

/-- A joint law is determined by the image of an action and the height
probabilities on its fibres. The homomorphism `π` selects the visible action. -/
theorem joint_eq_of_fibreLaw {Γ Ω : Type*} [Group Γ] [Group Ω]
    (U : Y.At Z) (U' : Y'.At Z) (J : Y.Parabolic T q) (J' : Y'.Parabolic T q)
    (ρ : U.compact.K →* Γ) (ρ' : U'.compact.K →* Γ)
    (hc : IsLocallyConstant ρ) (hc' : IsLocallyConstant ρ') (hr : ρ.range = ρ'.range)
    (m : rationalPoints Y.C.G) (m' : rationalPoints Y'.C.G) (H : t.flat e T)
    (hf : ∀ (g : U.compact.K) (g' : U'.compact.K), ρ g = ρ' g' →
      J.fibreLaw (ρ.ker.map U.compact.K.subtype) (m * g.val) H =
        J'.fibreLaw (ρ'.ker.map U'.compact.K.subtype) (m' * g'.val) H)
    (π : Γ →* Ω) (σ : Ω) :
    J.Q.jointHeightMass U.compact.K m (π.comp ρ) (J.L.eval t e H) σ =
      J'.Q.jointHeightMass U'.compact.K m' (π.comp ρ') (J'.L.eval t e H) σ := by
  classical
  let := finite_image U.compact.isCompact ρ hc
  let := Fintype.ofFinite ρ.range
  obtain ⟨a, ha, hcos⟩ := representatives ρ ρ.range rfl
  obtain ⟨a', ha', hcos'⟩ := representatives ρ' ρ.range hr.symm
  rw [J.jointHeightMass_cosets U _ (Subgroup.map_subtype_le _)
    (isOpen_kernel U.compact.isOpen ρ hc) a hcos (π.comp ρ) (hc.comp π)
    (fun b hb => by rw [MonoidHom.comp_apply, (mem_kernel ρ b).mp hb, map_one]) m H σ,
    J'.jointHeightMass_cosets U' _ (Subgroup.map_subtype_le _)
    (isOpen_kernel U'.compact.isOpen ρ' hc') a' hcos' (π.comp ρ') (hc'.comp π)
    (fun b hb => by rw [MonoidHom.comp_apply, (mem_kernel ρ' b).mp hb, map_one]) m' H σ]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ha, ha']
  split
  · exact hf _ _ ((ha b).trans (ha' b).symm)
  · rfl

variable [FiniteDimensional ℝ V] {N : ℕ}

/-- Matched elements of the two compacts are themselves graded translations
with common grade maps and zero central height. -/
theorem fibreLaw_eq_of_gradePerm (hF : FibreLawStatement.{i,x,y,r,u,u',w})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (h₀ : t.Position v₀) (hv : t.Position v)
    (U : Y.At Z) (U' : Y'.At Z) (J : Y.Parabolic T q) (J' : Y'.Parabolic T q)
    (g : U.compact.K) (g' : U'.compact.K) (hg : U.gradePerm g = U'.gradePerm g')
    (H : t.flat e T) :
    J.fibreLaw U.gradeKernel g.val H = J'.fibreLaw U'.gradeKernel g'.val H := by
  have ha : U.gradeMap g = U'.gradeMap g' := by
    funext d
    refine AddEquiv.ext fun z => ?_
    rw [At.gradeMap_eq_gradePerm, At.gradeMap_eq_gradePerm, hg]
  exact (fibreLawStatement_iff.mp hF) hp hr he h₀ hv hv U U' J J' 0 (U.gradeMap g)
    g.val g'.val (U.gradedTranslation g) (by rw [ha]; exact U'.gradedTranslation g')
    (by rw [map_zero, U.valuationHeight_eq_zero])
    (by rw [map_zero, U'.valuationHeight_eq_zero]) H

/-- Retaining the enclosing permutation amounts to projecting the joint
image to its second factor. Refinement compares the conditional laws
on the joint kernel with those on the grade kernel. -/
theorem outerMass_eq_of_inputs (hR : KernelRefinementStatement.{i,x,y,r,u,w})
    (hR' : KernelRefinementStatement.{i,x,y,r,u',w})
    (hF : FibreLawStatement.{i,x,y,r,u,u',w}) (hI : InclusionImageStatement.{i,x,y,r,u,u',w})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (h₀ : t.Position v₀) (hv : t.Position v)
    (U : Y.At Z) (U' : Y'.At Z) (J : Y.Parabolic T q) (J' : Y'.Parabolic T q)
    {R₀ : Set D.I} {t₀ : Transport R₀ k}
    {Y₀ : Inherited t₀ S W v₀ e P} {Y₀' : Inherited t₀ S W v₀ e P'}
    {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀} {U₀' : Y₀'.At Z₀}
    (j : U.Inclusion U₀) (j' : U'.Inclusion U₀') (he₁ : t₀.Invariant e)
    (h₁ : t₀.Position v₀) (hv₁ : t₀.Position v)
    (d : ℚ) (H : t.flat e T) (σ : Equiv.Perm (t₀.grade v d)) :
    J.outerMass U j d H σ = J'.outerMass U' j' d H σ := by
  have hi := hI (d := d) hp hr he h₀ hv he₁ h₁ hv₁ j j'
  refine joint_eq_of_fibreLaw U U' J J' (j.jointPerm d) (j'.jointPerm d)
    (j.locallyConstant_jointPerm d) (j'.locallyConstant_jointPerm d) hi
    1 1 H ?_ (MonoidHom.snd _ _) σ
  intro g g' hg
  rw [one_mul, one_mul]
  exact (hR (d := d) hp hr he h₀ hv he₁ h₁ hv₁ j J g.val H).trans
    ((fibreLaw_eq_of_gradePerm hF hp hr he h₀ hv U U' J J' g g' (congrArg Prod.fst hg) H).trans
      (hR' (d := d) hp hr he h₀ hv he₁ h₁ hv₁ j' J' g'.val H).symm)

omit [FiniteDimensional ℝ V] in
private theorem mass_of_same_coset (U : Y.At Z) (J : Y.Parabolic T q)
    {v' : ToralPoint D ℚ} {n m : rationalPoints Y.C.G}
    (hn : Y.C.CarriesBounds v v' n) (hm : Y.C.CarriesBounds v v' m)
    (he : valuationHeight Y.C.G m = valuationHeight Y.C.G n) (H : t.flat e T) :
    J.mass U n H = J.mass U m H := by
  have ha := (U.coset_iff hn m).mpr ⟨hm, he⟩
  simpa only [mass, mul_inv_cancel_left] using
    (J.Q.heightMass_mul_of_mem U.compact.K n ha (J.L.eval t e H)).symm

/-- For the translated law, replace the translating elements within their
cosets by lifts with common grade maps and forget the action after comparing
the conditional laws. -/
theorem mass_eq_of_inputs (hF : FibreLawStatement.{i,x,y,r,u,u',w})
    (hC : CommonTranslationStatement.{i,x,y,r,u,u',w})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (h₀ : t.Position v₀) (hv : t.Position v)
    (U : Y.At Z) (U' : Y'.At Z) (J : Y.Parabolic T q) (J' : Y'.Parabolic T q)
    (v' : ToralPoint D ℚ) (b : t.flat e R) (n : rationalPoints Y.C.G) (n' : rationalPoints Y'.C.G)
    (hv' : t.Position v') (hn : Y.C.CarriesBounds v v' n) (hn' : Y'.C.CarriesBounds v v' n')
    (hb : valuationHeight Y.C.G n = Y.C.eval t e b)
    (hb' : valuationHeight Y'.C.G n' = Y'.C.eval t e b)
    (H : t.flat e T) : J.mass U n H = J'.mass U' n' H := by
  obtain ⟨τ, m, m', hm, hm', ha, ha'⟩ :=
    hC (Y := Y) (Y' := Y') hp hr he h₀ hv hv' b n n' hn hn' hb hb'
  rw [mass_of_same_coset U J hn hm.bounds (ha.trans hb.symm),
    mass_of_same_coset U' J' hn' hm'.bounds (ha'.trans hb'.symm)]
  have h := joint_eq_of_fibreLaw U U' J J' U.gradePerm U'.gradePerm
    U.locallyConstant_gradePerm U'.locallyConstant_gradePerm
    (U.range_gradePerm.trans U'.range_gradePerm.symm) m m' H
    (fun g g' hg => hF hp hr he h₀ hv hv' U U' J J' b τ m m' hm hm' ha ha' g g' hg H)
    (1 : _ →* Equiv.Perm Unit) 1
  simpa only [LocalParabolic.jointHeightMass, MonoidHom.comp_apply, MonoidHom.one_apply,
    and_true, exists_prop, mass, LocalParabolic.heightMass] using h

end Parabolic
end Inherited

open Inherited

/-- The comparison of joint probabilities is independent of the choice of
Haar normalization and of the existence of common lifts of translations. -/
theorem outerMass_of_inputs
    (hR : KernelRefinementStatement.{i,x,y,r,u,w}) (hR' : KernelRefinementStatement.{i,x,y,r,u',w})
    (hF : FibreLawStatement.{i,x,y,r,u,u',w}) (hI : InclusionImageStatement.{i,x,y,r,u,u',w}) :
    OuterMassStatement.{i,x,y,r,u,u',w} := by
  intro D I R R₀ S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t t₀ v₀ v d N
    hp hr he h₀ hv he₁ h₁ hv₁ Y Y' Y₀ Y₀' Z Z₀ U₀ U₀' U U' j j' J J'
  exact Parabolic.outerMass_eq_of_inputs hR hR' hF hI hp hr he h₀ hv U U' J J'
    j j' he₁ h₁ hv₁ d

/-- Assembly of the volume, the joint height laws and the translated height
law, using tame descent at the special base only. -/
theorem heightLaw_of_outerMass
    (hO : OuterMassStatement.{i,x,y,r,u,u',w})
    (hK : GradeKernelVolumeStatement.{i,x,y,r,u}) (hK' : GradeKernelVolumeStatement.{i,x,y,r,u'})
    (hG : GradeKernelOpenStatement.{i,x,y,r,u}) (hG' : GradeKernelOpenStatement.{i,x,y,r,u'})
    {K : TameCompatibility.{i,x,y,r,u}} {K' : TameCompatibility.{i,x,y,r,u'}}
    (hD : TameDescentStatement K K') (hF : FibreLawStatement.{i,x,y,r,u,u',w})
    (hC : CommonTranslationStatement.{i,x,y,r,u,u',w}) :
    HeightLawStatement.{i,x,y,r,u,u',w} := by
  intro D I R S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ v d N
    hp hr he h₀ hv _ Y Y' Z U U'
  refine ⟨U.volume_eq_of_gradeKernelVolume hK hK' hG hG' hD hp hr h₀ hv U', fun J J' => ?_⟩
  refine ⟨?_, ?_, Parabolic.mass_eq_of_inputs hF hC hp hr he h₀ hv U U' J J'⟩
  · intro H σ
    rw [← J.outerMass_refl, ← J'.outerMass_refl]
    exact hO hp hr he h₀ hv he h₀ hv U U' (At.Inclusion.refl U) (At.Inclusion.refl U') J J' H σ
  · intro R₀ t₀ Y₀ Y₀' Z₀ U₀ U₀' j j' he₁ h₁ hv₁ _
    exact hO (d := d) hp hr he h₀ hv he₁ h₁ hv₁ U U' j j' J J'

/-- The grade kernel, image and translation inputs of `FacetHeightLawInputs`,
with openness of the grade kernels and a tame reduction at the special
position, give all four comparisons. -/
theorem heightLaw_of_inputs
    (hK : GradeKernelVolumeStatement.{i,x,y,r,u}) (hK' : GradeKernelVolumeStatement.{i,x,y,r,u'})
    (hG : GradeKernelOpenStatement.{i,x,y,r,u}) (hG' : GradeKernelOpenStatement.{i,x,y,r,u'})
    (hT : TameReductionStatement.{i,x,y,r,u,u'})
    (hR : KernelRefinementStatement.{i,x,y,r,u,w}) (hR' : KernelRefinementStatement.{i,x,y,r,u',w})
    (hF : FibreLawStatement.{i,x,y,r,u,u',w}) (hI : InclusionImageStatement.{i,x,y,r,u,u',w})
    (hC : CommonTranslationStatement.{i,x,y,r,u,u',w}) :
    HeightLawStatement.{i,x,y,r,u,u',w} :=
  heightLaw_of_outerMass (outerMass_of_inputs hR hR' hF hI) hK hK' hG hG'
    (tameDescent_of_tameReduction hT) hF hC

end Langlands.Endoscopy.Weighted.Facet
