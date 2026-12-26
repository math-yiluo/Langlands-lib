import Langlands.Endoscopy.Weighted.FacetOriginKernelPower
import Langlands.Endoscopy.Weighted.FacetFixedGradeProof
import Langlands.Endoscopy.Weighted.FacetRadicalProof
import Langlands.Endoscopy.Weighted.TameGradingProof
import Langlands.GroupScheme.SplitExistence.LieMatrix

/-! # Frobenius on the coordinates and adjoint action at the origin -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois LocalGalois.Separable Henniart.Laumon
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {v : ToralPoint D ℚ} {t : Transport R k} {w : Words W}

local notation "K" => SeparableClosure F
local notation "kbar" => AlgebraicClosure k

namespace OriginCoords

/-- An absolute Galois lift induces the prescribed residue action on every integer. -/
theorem reduces_galois {τ : TameOperator k} {σ : Gal(K/F)} (hσ : τ.RealizedBy B σ)
    {x : K} {z : kbar} (hx : B.ReducesTo x z) : B.ReducesTo (σ x) (τ.gamma z) := by
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  obtain ⟨ρ, hρ, he⟩ := hσ
  have hγ := ((B.realizes_iff τ ρ σ (fun y => (he y).symm)).mp hρ).1
  obtain ⟨hx, rfl⟩ := hx
  let X : sepClosureIntegers F := ⟨x, hx⟩
  refine ⟨(integerAut F K σ X).property, ?_⟩
  rw [← hγ]
  change B.extensionIntegersResidue (IsLocalRing.residue _ (integerAut F K σ X)) =
    B.extensionIntegersResidue (residueHom F K σ
      (B.extensionIntegersResidue.symm (B.extensionIntegersResidue (IsLocalRing.residue _ X))))
  rw [RingEquiv.symm_apply_apply]
  rfl

theorem reduces_mul {x y : K} {z w : kbar} (hx : B.ReducesTo x z) (hy : B.ReducesTo y w) :
    B.ReducesTo (x * y) (z * w) := by
  obtain ⟨hx, rfl⟩ := hx
  obtain ⟨hy, rfl⟩ := hy
  exact ⟨mul_mem hx hy, map_mul B.integerResidue ⟨x, hx⟩ ⟨y, hy⟩⟩

/-- The lift with trivial inertia coordinate fixes the chosen rational powers. -/
theorem fixes_power {σ : Gal(K/F)} (hσ : (frobeniusOperator k).RealizedBy B σ)
    {d : ℚ} (hd : ¬ ringChar k ∣ d.den) : σ (B.power d hd) = B.power d hd := by
  obtain ⟨ρ, hρ, he⟩ := hσ
  have hz := ((B.realizes_iff _ ρ σ (fun y => (he y).symm)).mp hρ).2
  have hratio (e : TameIndex (ringChar k)) : B.galRootRatio σ e = 1 := by
    apply B.eq_of_residue_eq (B.galRootRatio_pow σ e) (one_pow _)
    rw [hz, map_one, map_one]
    rfl
  unfold TameFrame.power
  rw [map_zpow₀, B.apply_root_eq_mul σ, hratio]
  change (1 * B.root _ : K) ^ d.num = _
  rw [one_mul]

/-- Normalization of a root multiplier at its own depth. -/
theorem reduces_normalized (P : TameGrading B) {d : ℚ} (hd : ¬ ringChar k ∣ d.den)
    (c : P.graded.piece d) : B.ReducesTo (c.val.val / B.power d hd) (P.graded.reduce d c) := by
  obtain ⟨hc, he⟩ := P.reduce_eq d hd c
  refine ⟨hc, ?_⟩
  change B.extensionIntegersResidue (IsLocalRing.residue (sepClosureIntegers F) _) = _
  rw [he]
  change B.residue ((fixedFieldResidueEquiv F).symm
    (fixedFieldResidueEquiv F (B.residue.symm _))) = _
  rw [RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]

/-- The shift before and after Frobenius cancels the depth of the multiplier. -/
theorem reduces_root {σ : Gal(K/F)} (hσ : (frobeniusOperator k).RealizedBy B σ)
    {d s e : ℚ} (hd : ¬ ringChar k ∣ d.den) (he : ¬ ringChar k ∣ e.den) (h : e + s = d)
    (c : P.graded.piece s) {x : K} {z : kbar} (hx : B.ReducesTo x z) :
    B.ReducesTo (B.power e he * (σ (x / B.power d hd) * c.val.val))
      (P.graded.reduce s c * arithmeticFrobenius k z) := by
  have hs : ¬ ringChar k ∣ s.den := by
    rw [show s = d + -e by rw [← h]; abel]
    exact not_dvd_den_add hd (by simpa using he)
  have hp : B.power d hd = B.power e he * B.power s hs := by
    rw [← B.power_add he hs]
    congr 1
    exact h.symm
  rw [map_div₀, fixes_power hσ, hp,
    show B.power e he * (σ x / (B.power e he * B.power s hs) * c.val.val) =
      c.val.val / B.power s hs * σ x by
        have hne := B.power_ne_zero e he
        have hns := B.power_ne_zero s hs
        field_simp]
  exact reduces_mul (reduces_normalized P hs c) (reduces_galois hσ hx)

theorem adjoint_shift (H : GeometricLie.Points K C.G) (σ : Gal(K/F))
    (Y : Additive (lieKernel C.G K)) :
    adjoint C.G K (H * (σ • H)⁻¹) (σ • adjoint C.G K H Y) =
      adjoint C.G K H (σ • Y) := by
  have he : σ • adjoint C.G K H Y = adjoint C.G K (σ • H) (σ • Y) :=
    adjoint_naturality C.G σ.toAlgHom H Y
  rw [he, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]

/-- Shift back to the original apartment, apply Frobenius and shift to the
origin again. Reduction of the result is Frobenius on all split coordinates. -/
theorem reduces_frobenius (ht : C.Realizes t) (hv : t.Position v)
    {σ : Gal(K/F)} (hσ : (frobeniusOperator k).RealizedBy B σ)
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K} (hh : C.Shift v h)
    {X : Additive (lieKernel C.G K)} {z : Residues R k} (hx : B.ReducesCoords (C.expand.symm X) z) :
    B.ReducesCoords (C.expand.symm (adjoint C.G K (C.point h * (σ • C.point h)⁻¹) (σ • X)))
      (t.frobenius (frobeniusOperator k) z) := by
  obtain ⟨⟨T, f⟩, rfl⟩ := C.expand.surjective X
  rw [LinearEquiv.symm_apply_apply] at hx
  let g : R → K := fun a => f a / (Lie.characterValue (C.L.weight (D.datum.root a)) h : K)
  have he : adjoint C.G K (C.point h) (C.expand (T, g)) = C.expand (T, f) := by
    rw [C.adjoint_point_expand]
    congr 2
    funext a
    exact mul_div_cancel₀ _ (Units.ne_zero _)
  choose c hc hc' using ht.multiplier _ _ hσ
  rw [← he, adjoint_shift, C.smul_expand ht hσ (fun a => (c a).val.val) hc',
    C.adjoint_point_expand, LinearEquiv.symm_apply_apply]
  refine ⟨fun χ => reduces_galois hσ (hx.1 ((t.weight (frobeniusOperator k)).symm χ)), ?_⟩
  intro b
  let τ := frobeniusOperator k
  obtain ⟨a, rfl⟩ := (t.index τ).surjective b
  change B.ReducesTo ((Lie.characterValue (C.L.weight (D.datum.root (t.index τ a))) h : K) *
      (σ (g ((t.index τ).symm (t.index τ a))) * (c ((t.index τ).symm (t.index τ a))).val.val))
    ((t.residue τ ((t.index τ).symm (t.index τ a)) : kbar) *
      arithmeticFrobenius k (z.2 ((t.index τ).symm (t.index τ a))))
  obtain ⟨hd, hed⟩ := hh a
  obtain ⟨he', hee⟩ := hh (t.index τ a)
  rw [Equiv.symm_apply_apply, hee, show g a = _ from congrArg (f a / ·) hed]
  have hred := reduces_root (P := P) hσ hd he' (hv τ a) (c a) (hx.2 a)
  rw [hc] at hred
  exact hred

/-- Every tuple of residue coordinates lifts to a vector at the origin. -/
theorem lift_coords (C : Chart R P) (z : Residues R k) :
    ∃ X, B.ReducesCoords (C.expand.symm X) z := by
  have hsurj : Function.Surjective B.integerResidue :=
    B.extensionIntegersResidue.surjective.comp IsLocalRing.residue_surjective
  obtain ⟨T, hT⟩ := Module.projective_lifting_property B.integerResidue.toAddMonoidHom.toIntLinearMap
    z.1 hsurj
  choose g hg using fun a => hsurj (z.2 a)
  refine ⟨C.expand (((sepClosureIntegers F).subtype.toAddMonoidHom.toIntLinearMap.comp T),
      fun a => (g a).val), ?_⟩
  rw [LinearEquiv.symm_apply_apply]
  exact ⟨fun χ => ⟨(T χ).property, LinearMap.congr_fun hT χ⟩, fun a => ⟨(g a).property, hg a⟩⟩

theorem bound_iff (C : Chart R P) (X : Additive (lieKernel C.G K)) :
    C.splitBound 0 0 X ↔ ∃ z, B.ReducesCoords (C.expand.symm X) z := by
  have he : C.splitBound 0 0 X ↔
      (∀ χ, (C.expand.symm X).1 χ ∈ sepClosureIntegers F) ∧
      ∀ a, (C.expand.symm X).2 a ∈ sepClosureIntegers F := by
    simp only [mem_sepClosureIntegers_iff_addValuation]
    simp [Chart.splitBound, rootDepth]
  rw [he]
  constructor
  · rintro ⟨hT, hf⟩
    let T : D.X →ₗ[ℤ] sepClosureIntegers F :=
      { toFun := fun χ => ⟨(C.expand.symm X).1 χ, hT χ⟩
        map_add' := fun χ ψ => Subtype.ext (map_add (C.expand.symm X).1 χ ψ)
        map_smul' := fun n χ => Subtype.ext (map_smul (C.expand.symm X).1 n χ) }
    refine ⟨(B.integerResidue.toAddMonoidHom.toIntLinearMap.comp T,
      fun a => B.integerResidue ⟨_, hf a⟩), fun χ => ⟨hT χ, rfl⟩, fun a => ⟨hf a, rfl⟩⟩
  · rintro ⟨z, hT, hf⟩
    exact ⟨fun χ => (hT χ).choose, fun a => (hf a).choose⟩

omit [Finite k] in
theorem frobenius_surjective (t : Transport R k) (τ : TameOperator k) :
    Function.Surjective (t.frobenius τ) := by
  intro z
  refine ⟨((τ.gamma.symm.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap.comp z.1).comp
    (t.weight τ).toLinearMap, fun a => τ.gamma.symm (z.2 (t.index τ a) / (t.residue τ a : kbar))),
    Prod.ext ?_ ?_⟩
  · apply LinearMap.ext
    intro χ
    change τ.gamma (τ.gamma.symm (z.1 (t.weight τ ((t.weight τ).symm χ)))) = z.1 χ
    rw [AlgEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · funext b
    obtain ⟨a, rfl⟩ := (t.index τ).surjective b
    simp only [Transport.frobenius, Equiv.symm_apply_apply, AlgEquiv.apply_symm_apply]
    exact mul_div_cancel₀ _ (Units.ne_zero _)

local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

local instance affineBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

omit [Finite k] in
/-- The tangent map of a geometric automorphism intertwines the adjoint actions. -/
theorem autLie_adjoint (S : SplitChart R k) (α : CategoryTheory.Aut (extG S.G))
    (g : GeometricLie.Points kbar S.G) (Y : Additive (lieKernel S.G kbar)) :
    S.autLie α (adjoint S.G kbar g Y) =
      adjoint S.G kbar (S.autPoints α g) (S.autLie α Y) := by
  obtain ⟨x, rfl⟩ := (Lie.affineBaseChangeEquiv k kbar S.G kbar).surjective g
  obtain ⟨X, rfl⟩ := (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).surjective Y
  simp only [← Lie.kernelBaseChangeLinearEquiv_adjoint, SplitChart.autLie,
    SplitChart.autPoints, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  rw [SplitExistence.targetMapLinear_adjoint, Lie.kernelBaseChangeLinearEquiv_adjoint]

theorem conj_adjoint {L : Type*} [Field L] (G : GroupScheme (Spec (CommRingCat.of L)))
    [IsAffineHom G.X.hom] {E : Type _} [Field E] [Algebra L E] (a g : GeometricLie.Points E G)
    (Y : Additive (lieKernel G E)) :
    adjoint G E (a * g * a⁻¹) (adjoint G E a Y) = adjoint G E a (adjoint G E g Y) := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply]

/-- The Frobenius coordinates intertwine the adjoint action with its twist. -/
theorem twist_adjoint (Γ : GeometricGrading t v w) (g : GeometricLie.Points kbar Γ.S.G)
    (z z' : Residues R k) (he : Γ.S.expand z' = adjoint Γ.S.G kbar g (Γ.S.expand z)) :
    Γ.S.expand (t.frobenius (frobeniusOperator k) z') =
      adjoint Γ.S.G kbar (Γ.twistPoints (arithmeticFrobenius k • g))
        (Γ.S.expand (t.frobenius (frobeniusOperator k) z)) := by
  have hn : arithmeticFrobenius k • adjoint Γ.S.G kbar g (Γ.S.expand z) =
      adjoint Γ.S.G kbar (arithmeticFrobenius k • g) (arithmeticFrobenius k • Γ.S.expand z) :=
    adjoint_naturality Γ.S.G (arithmeticFrobenius k).toAlgHom g _
  rw [← Γ.frobeniusLie, ← Γ.frobeniusLie, he, hn, ← conj_adjoint Γ.S.G Γ.conj,
    autLie_adjoint]
  rfl

end OriginCoords

/-- The conjugator correcting Galois action after the shift by `h` to the origin. -/
def Chart.originCorrection (C : Chart R P)
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) (σ : Gal(K/F)) :
    GeometricLie.Points K C.G := C.point h * (σ • C.point h)⁻¹

/-- A shifted rational fixer supplies an integral section fixed by corrected Galois action. -/
theorem Chart.OriginModel.exists_fixer_section_corrected {S : SplitChart R k} (M : C.OriginModel S)
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K} (hle : C.fixer v ≤ M.integral h)
    (g : C.fixer v) (σ : Gal(K/F)) :
    ∃ x : M.model.integralSections, M.reduce x = M.fixerReduction h hle g ∧
      (sectionsEquiv C.G).symm (M.model.integralPointMap x) = C.originCorrection h σ *
        (σ • (sectionsEquiv C.G).symm (M.model.integralPointMap x)) * (C.originCorrection h σ)⁻¹ := by
  let y := (Chart.OriginModel.conjugate (C.point h)).subgroupComap M.model.integralPoints (Subgroup.inclusion hle g)
  let x := (MonoidHom.ofInjective M.model.integralPointMap_injective).symm y
  have hx : (sectionsEquiv C.G).symm (M.model.integralPointMap x) =
      C.point h * geometricPoint C.G g.val * (C.point h)⁻¹ := by
    unfold x
    rw [MonoidHom.apply_ofInjective_symm]
    exact (sectionsEquiv C.G).symm_apply_apply _
  refine ⟨x, rfl, ?_⟩
  have hg : Lie.affineMap C.G σ.toAlgHom (geometricPoint C.G g.val) = geometricPoint C.G g.val := by
    change Lie.affineMap C.G σ.toAlgHom (Lie.affineMap C.G (Algebra.ofId F K) _) = _
    rw [← Lie.affineMap_comp,
      show σ.toAlgHom.comp (Algebra.ofId F K) = Algebra.ofId F K from Subsingleton.elim _ _]
    rfl
  rw [hx]
  change _ = (C.point h * (Lie.affineMap C.G σ.toAlgHom (C.point h))⁻¹) *
    Lie.affineMap C.G σ.toAlgHom (C.point h * geometricPoint C.G g.val * (C.point h)⁻¹) *
      (C.point h * (Lie.affineMap C.G σ.toAlgHom (C.point h))⁻¹)⁻¹
  rw [map_mul, map_mul, map_inv, hg]
  group

section

open OriginCoords

variable {Γ : GeometricGrading t v w} (M : C.OriginModel Γ.S)

/-- Corrected Galois conjugation on integral sections induces the twisted
Frobenius on their reduced adjoint actions. -/
theorem Chart.OriginModel.adjoint_reduce_conj_frobenius (ht : C.Realizes t) (hv : t.Position v)
    {σ : Gal(K/F)} (hσ : (frobeniusOperator k).RealizedBy B σ)
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K} (hh : C.Shift v h)
    (x y : M.model.integralSections)
    (hy : (sectionsEquiv C.G).symm (M.model.integralPointMap y) =
      (C.originCorrection h σ) *
      (σ • (sectionsEquiv C.G).symm (M.model.integralPointMap x)) *
      (C.originCorrection h σ)⁻¹) :
    GroupScheme.adjoint Γ.S.G kbar (M.reduce y) =
      GroupScheme.adjoint Γ.S.G kbar (Γ.twistPoints (arithmeticFrobenius k • M.reduce x)) := by
  apply LinearMap.ext
  intro Z
  obtain ⟨z, rfl⟩ := Γ.S.expand.surjective Z
  obtain ⟨z, rfl⟩ := frobenius_surjective t (frobeniusOperator k) z
  obtain ⟨X, hX⟩ := lift_coords C z
  let g := (sectionsEquiv C.G).symm (M.model.integralPointMap x)
  have hi : M.model.integralPointMap x ∈ M.model.integralPoints := ⟨x, rfl⟩
  have hX' : C.splitBound 0 0 (GroupScheme.adjoint C.G K g X) :=
    (((M.mem_integralPoints _).mp hi).2 X).mpr ((bound_iff C X).mpr ⟨z, hX⟩)
  obtain ⟨z', hX'⟩ := (bound_iff C _).mp hX'
  have he := twist_adjoint Γ (M.reduce x) z z' (M.adjoint x X z z' hX hX')
  refine Eq.trans (Eq.symm ?_) he
  apply M.adjoint y _ _ _ (reduces_frobenius ht hv hσ hh hX)
  have hn : σ • GroupScheme.adjoint C.G K g X = GroupScheme.adjoint C.G K (σ • g) (σ • X) :=
    adjoint_naturality C.G σ.toAlgHom g X
  rw [hy, Chart.originCorrection, conj_adjoint]
  have hred := reduces_frobenius ht hv hσ hh hX'
  rw [hn] at hred
  exact hred

/-- The adjoint action of the reduction of a fixer is fixed by twisted Frobenius. -/
theorem Chart.OriginModel.adjoint_fixer_frobenius (ht : C.Realizes t) (hv : t.Position v)
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K} (hh : C.Shift v h)
    (hle : C.fixer v ≤ M.integral h) (g : C.fixer v) :
    GroupScheme.adjoint Γ.S.G kbar (M.fixerReduction h hle g) =
      GroupScheme.adjoint Γ.S.G kbar (Γ.twistPoints (arithmeticFrobenius k • M.fixerReduction h hle g)) := by
  obtain ⟨σ, hσ⟩ := TameOperator.exists_realizedBy B (frobeniusOperator k)
  obtain ⟨x, hx, hy⟩ := M.exists_fixer_section_corrected hle g σ
  rw [← hx]
  exact M.adjoint_reduce_conj_frobenius ht hv hσ hh x x hy

end
end Langlands.Endoscopy.Weighted.Facet
