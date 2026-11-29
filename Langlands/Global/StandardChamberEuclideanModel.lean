import Langlands.Global.LocalWavePacketMainTermChamberStatement
import Langlands.Global.GMFamilyFieldDescentAssembly
import Langlands.Global.ArthurParabolicSpacesProof
import Langlands.GroupScheme.Rational.RelativeRealCorootProof
import Langlands.GroupScheme.Rational.RelativeWeylCoxeterProof
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof
import Langlands.Geometry.Building.ReflectionRealizationUniqueness
import Langlands.LinearAlgebra.GMFamilyRootBasis

/-! # The relative Weyl group, roots and coroots in a Euclidean model of `𝔞_0` -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces Langlands.GMFamily Langlands.Aubert.General.RationalPointFamily

section Isometry

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (eV : V T ≃ₗ[ℝ] E)
  (hW : ∀ (w : relativeWeylGroup i) (x y : V T),
    ⟪eV (relativeWeylRealAction i w x), eV (relativeWeylRealAction i w y)⟫ = ⟪eV x, eV y⟫)

/-- The relative Weyl group acting on the Euclidean model `E` of `𝔞_0` by isometries: `w` acts
by `eV ∘ w ∘ eV⁻¹`. -/
def weylIsometry : relativeWeylGroup i →* (E ≃ₗᵢ[ℝ] E) where
  toFun w := ((eV.symm.trans (relativeWeylRealAction i w)).trans eV).isometryOfInner
    fun e e' => by
      have h := hW w (eV.symm e) (eV.symm e')
      simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using h
  map_one' := by
    ext e
    change eV (relativeWeylRealAction i 1 (eV.symm e)) = e
    rw [map_one]
    exact eV.apply_symm_apply e
  map_mul' w z := by
    ext e
    change eV (relativeWeylRealAction i (w * z) (eV.symm e)) =
      eV (relativeWeylRealAction i w (eV.symm (eV (relativeWeylRealAction i z (eV.symm e)))))
    rw [map_mul, LinearEquiv.mul_apply, eV.symm_apply_apply]

theorem weylIsometry_apply (w : relativeWeylGroup i) (x : V T) :
    weylIsometry i eV hW w (eV x) = eV (relativeWeylRealAction i w x) := by
  change eV (relativeWeylRealAction i w (eV.symm (eV x))) = _
  rw [eV.symm_apply_apply]

omit [Mono i.hom.hom.left] in
/-- The character action is contragredient to the cocharacter action:
`⟨wχ, wx⟩ = ⟨χ, x⟩`. -/
theorem eval_relativeWeylCharacterAction [Mono i.hom.hom.left] (w : relativeWeylGroup i)
    (χ : characterLattice T) (x : V T) :
    eval T (relativeWeylCharacterAction i w χ) (relativeWeylRealAction i w x) = eval T χ x := by
  rw [eval_eq_pair, eval_eq_pair, ← relativeWeylRealCharacterAction_tmul, RealTorusSpace.pair_relativeWeyl]

variable [FiniteDimensional ℝ E]

/-- The Riesz vector map `χ ↦ rootVectorIn eV χ` is additive. -/
theorem rootVectorIn_add (χ ψ : characterLattice T) :
    rootVectorIn eV (χ + ψ) = rootVectorIn eV χ + rootVectorIn eV ψ := by
  apply ext_inner_right ℝ
  intro e
  rw [inner_add_left, inner_rootVectorIn, inner_rootVectorIn, inner_rootVectorIn,
    eval_eq_pair, eval_eq_pair, eval_eq_pair, TensorProduct.tmul_add, map_add,
    LinearMap.add_apply]

/-- The Riesz vector map as an additive homomorphism. -/
def rootVectorInHom : characterLattice T →+ E :=
  AddMonoidHom.mk' (rootVectorIn eV) (rootVectorIn_add eV)

theorem rootVectorIn_sub_zsmul (χ ψ : characterLattice T) (n : ℤ) :
    rootVectorIn eV (χ - n • ψ) = rootVectorIn eV χ - (n : ℝ) • rootVectorIn eV ψ := by
  have h := (rootVectorInHom eV).map_sub χ (n • ψ)
  rw [map_zsmul (rootVectorInHom eV) n ψ] at h
  change rootVectorIn eV (χ - n • ψ) = rootVectorIn eV χ - n • rootVectorIn eV ψ at h
  rw [h, Int.cast_smul_eq_zsmul]

/-- The Riesz vector of `wχ` is the image under `w` of the Riesz vector of `χ`. -/
theorem rootVectorIn_relativeWeylCharacterAction (w : relativeWeylGroup i)
    (χ : characterLattice T) :
    rootVectorIn eV (relativeWeylCharacterAction i w χ) =
      weylIsometry i eV hW w (rootVectorIn eV χ) := by
  apply ext_inner_right ℝ
  intro e
  obtain ⟨x, rfl⟩ : ∃ x, eV (relativeWeylRealAction i w x) = e :=
    ⟨(relativeWeylRealAction i w).symm (eV.symm e), by simp⟩
  have h1 : ⟪rootVectorIn eV (relativeWeylCharacterAction i w χ),
      eV (relativeWeylRealAction i w x)⟫ = eval T χ x := by
    rw [inner_rootVectorIn, eV.symm_apply_apply, eval_relativeWeylCharacterAction]
  have h2 : ⟪weylIsometry i eV hW w (rootVectorIn eV χ),
      eV (relativeWeylRealAction i w x)⟫ = eval T χ x := by
    rw [← weylIsometry_apply i eV hW, LinearIsometryEquiv.inner_map_map, inner_rootVectorIn,
      eV.symm_apply_apply]
  rw [h1, h2]

omit [Mono i.hom.hom.left] in
/-- For a split torus the Riesz vectors of the characters span `E`. -/
theorem span_range_rootVectorIn (hT : IsSplitTorus T.toGrp) :
    Submodule.span ℝ (Set.range (rootVectorIn (A := T) eV)) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro e he
  have h : ∀ χ : characterLattice T, eval T χ (eV.symm e) = 0 := fun χ => by
    rw [← inner_rootVectorIn]
    exact (Submodule.mem_orthogonal _ _).mp he _ (Submodule.subset_span ⟨χ, rfl⟩)
  have h0 : eV.symm e = 0 := Langlands.Geometry.Building.eq_zero_of_forall_eval_eq_zero hT h
  simpa using congrArg eV h0

/-- **The reflection lemma.** If `w` acts on characters by `χ ↦ χ - f(χ) α` with `f(α) = 2` and
`α ≠ 0`, then `w` acts on `E` as the orthogonal reflection in the Riesz vector `r_α` of `α`:
`w e = e - (2⟪r_α, e⟫/⟪r_α, r_α⟫) r_α`. -/
theorem weylIsometry_eq_reflection (hT : IsSplitTorus T.toGrp) (w : relativeWeylGroup i)
    {α : characterLattice T} (hα : α ≠ 0) (f : characterLattice T → ℤ) (hfα : f α = 2)
    (hf : ∀ χ, relativeWeylCharacterAction i w χ = χ - f χ • α) (e : E) :
    weylIsometry i eV hW w e = e - (2 * ⟪rootVectorIn eV α, e⟫ /
      ⟪rootVectorIn eV α, rootVectorIn eV α⟫) • rootVectorIn eV α := by
  set r := rootVectorIn eV α with hr
  set s := weylIsometry i eV hW w with hs
  have hsχ : ∀ χ, s (rootVectorIn eV χ) = rootVectorIn eV χ - (f χ : ℝ) • r := by
    intro χ
    rw [hs, ← rootVectorIn_relativeWeylCharacterAction, hf, rootVectorIn_sub_zsmul]
  have hsr : s r = -r := by
    rw [hsχ, hfα, Int.cast_ofNat, two_smul]
    abel
  have hline : s e - e ∈ ℝ ∙ r := by
    have he : e ∈ Submodule.span ℝ (Set.range (rootVectorIn (A := T) eV)) := by
      rw [span_range_rootVectorIn eV hT]
      trivial
    induction he using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨χ, rfl⟩ := hx
      rw [hsχ, sub_sub_cancel_left]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self r))
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [map_smul, ← smul_sub]
      exact Submodule.smul_mem _ a hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hline
  have hc' : s e = e + c • r := by rw [hc]; abel
  have hr0 : r ≠ 0 := by rwa [hr, Ne, rootVectorIn_eq_zero_iff hT]
  have hrr : ⟪r, r⟫ ≠ 0 := inner_self_ne_zero.mpr hr0
  have hinner : ⟪s e, s r⟫ = ⟪e, r⟫ := LinearIsometryEquiv.inner_map_map s e r
  rw [hc', hsr, inner_neg_right, inner_add_left, real_inner_smul_left] at hinner
  have hcval : c = -(2 * ⟪r, e⟫ / ⟪r, r⟫) := by
    rw [real_inner_comm e r]
    field_simp
    linarith
  rw [hc', hcval, neg_smul, ← sub_eq_add_neg]

include hW in
/-- Under the hypotheses of the reflection lemma, `f(χ) = 2⟪r_α, r_χ⟫/⟪r_α, r_α⟫`. -/
theorem intCast_eq_of_reflection (hT : IsSplitTorus T.toGrp) (w : relativeWeylGroup i)
    {α : characterLattice T} (hα : α ≠ 0) (f : characterLattice T → ℤ) (hfα : f α = 2)
    (hf : ∀ χ, relativeWeylCharacterAction i w χ = χ - f χ • α) (χ : characterLattice T) :
    (f χ : ℝ) = 2 * ⟪rootVectorIn eV α, rootVectorIn eV χ⟫ /
      ⟪rootVectorIn eV α, rootVectorIn eV α⟫ := by
  have h := weylIsometry_eq_reflection i eV hW hT w hα f hfα hf (rootVectorIn eV χ)
  rw [← rootVectorIn_relativeWeylCharacterAction, hf, rootVectorIn_sub_zsmul] at h
  have hr0 : rootVectorIn eV α ≠ 0 := by rwa [Ne, rootVectorIn_eq_zero_iff hT]
  exact smul_left_injective ℝ hr0 (sub_right_injective h)

end Isometry

section Standard

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
  (ν : cocharacterLattice T)
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (eV : V T ≃ₗ[ℝ] E)
  (hW : ∀ (w : relativeWeylGroup i) (x y : V T),
    ⟪eV (relativeWeylRealAction i w x), eV (relativeWeylRealAction i w y)⟫ = ⟪eV x, eV y⟫)

omit [Mono i.hom.hom.left] in
theorem ne_zero_of_mem_relativeRoots {α : characterLattice T} (hα : α ∈ relativeRoots i) :
    α ≠ 0 :=
  (mem_relativeRoots.mp hα).1

omit [Mono i.hom.hom.left] in
theorem mem_relativeRoots_of_mem_simple {α : characterLattice T}
    (hα : α ∈ simpleRelativeRoots i ν) : α ∈ relativeRoots i :=
  (positiveRelativeRoots_subset_relativeRoots i ν) (simpleRelativeRoots_subset_positive i ν hα)

include hi hW in
/-- **The roots form a root set.** For a maximal split torus with reflection data `D`, the
Riesz vectors of the relative roots form a root set: they omit `0`, are stable under the
orthogonal reflections, and their Cartan numbers `2⟪β, α⟫/⟪α, α⟫` are integers. -/
theorem isRootSet_of_eq (D : RelativeRootReflectionData i) {R : Finset E}
    (hR : (R : Set E) = rootVectorIn eV '' relativeRoots i) : IsRootSet R := by
  have hT := hi.isSplitSubtorus.1
  have hmem : ∀ {x : E}, x ∈ R ↔ ∃ α ∈ relativeRoots i, rootVectorIn eV α = x :=
    fun {x} => by rw [← Finset.mem_coe, hR]; rfl
  refine ⟨fun h0 => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨α, hα, h⟩ := hmem.mp h0
    exact ne_zero_of_mem_relativeRoots i hα ((rootVectorIn_eq_zero_iff hT eV).mp h)
  · obtain ⟨α, hα, rfl⟩ := hmem.mp hx
    obtain ⟨β, hβ, rfl⟩ := hmem.mp hy
    have h := weylIsometry_eq_reflection i eV hW hT
      (QuotientGroup.mk (D.representative ⟨α, hα⟩)) (ne_zero_of_mem_relativeRoots i hα)
      (fun χ => latticePairing T χ (D.coroot ⟨α, hα⟩)) (D.pair_self ⟨α, hα⟩)
      (D.action ⟨α, hα⟩) (rootVectorIn eV β)
    rw [← rootVectorIn_relativeWeylCharacterAction,
      real_inner_comm (rootVectorIn eV β) (rootVectorIn eV α)] at h
    rw [← h]
    exact hmem.mpr ⟨_, weylAction_mapsTo_relativeRoots i _ hβ, rfl⟩
  · obtain ⟨α, hα, rfl⟩ := hmem.mp hx
    obtain ⟨β, hβ, rfl⟩ := hmem.mp hy
    refine ⟨latticePairing T β (D.coroot ⟨α, hα⟩), ?_⟩
    rw [real_inner_comm (rootVectorIn eV α) (rootVectorIn eV β)]
    exact (intCast_eq_of_reflection i eV hW hT
      (QuotientGroup.mk (D.representative ⟨α, hα⟩)) (ne_zero_of_mem_relativeRoots i hα)
      (fun χ => latticePairing T χ (D.coroot ⟨α, hα⟩)) (D.pair_self ⟨α, hα⟩)
      (D.action ⟨α, hα⟩) β).symm

include hi hW in
/-- **The coroots in the Euclidean model.** The coroot of a relative root `α` is
`eV(α^∨) = (2/‖r_α‖²) r_α`, `r_α` the Riesz vector of `α`. -/
theorem eV_corootVector (D : RelativeRootReflectionData i) {α : characterLattice T}
    (hα : α ∈ relativeRoots i) :
    eV (corootVector D α) = (2 / ‖rootVectorIn eV α‖ ^ 2) • rootVectorIn eV α := by
  have hT := hi.isSplitSubtorus.1
  set r := rootVectorIn eV α with hr
  have hr0 : r ≠ 0 := by
    rw [hr, Ne, rootVectorIn_eq_zero_iff hT]
    exact ne_zero_of_mem_relativeRoots i hα
  have hrr : ⟪r, r⟫ ≠ 0 := inner_self_ne_zero.mpr hr0
  let s := weylIsometry i eV hW (QuotientGroup.mk (D.representative ⟨α, hα⟩))
  have hrefl : s r = r - (2 * ⟪r, r⟫ / ⟪r, r⟫) • r :=
    weylIsometry_eq_reflection i eV hW hT _ (ne_zero_of_mem_relativeRoots i hα)
      (fun χ => latticePairing T χ (D.coroot ⟨α, hα⟩)) (D.pair_self ⟨α, hα⟩)
      (D.action ⟨α, hα⟩) r
  have hco : s r = r - ⟪r, r⟫ • eV (corootVector D α) := by
    have h := weylIsometry_apply i eV hW (QuotientGroup.mk (D.representative ⟨α, hα⟩))
      (eV.symm r)
    rw [eV.apply_symm_apply] at h
    change weylIsometry i eV hW (QuotientGroup.mk (D.representative ⟨α, hα⟩)) r = _
    rw [h, D.real_coreflection hT, map_sub, map_smul, eV.apply_symm_apply, ← eval_eq_pair,
      ← inner_rootVectorIn, corootVector, dite_eq_left hα]
  have h2 : ⟪r, r⟫ • eV (corootVector D α) = (2 * ⟪r, r⟫ / ⟪r, r⟫) • r :=
    sub_right_injective (hco.symm.trans hrefl)
  rw [← real_inner_self_eq_norm_sq]
  calc eV (corootVector D α) = ⟪r, r⟫⁻¹ • (⟪r, r⟫ • eV (corootVector D α)) := by
        rw [smul_smul, inv_mul_cancel₀ hrr, one_smul]
    _ = ⟪r, r⟫⁻¹ • ((2 * ⟪r, r⟫ / ⟪r, r⟫) • r) := by rw [h2]
    _ = (2 / ⟪r, r⟫) • r := by
        rw [smul_smul]
        congr 1
        field_simp

/-- The point `eV(1 ⊗ ν)` of `E` given by the generic cocharacter `ν`. -/
def genericPoint : E :=
  eV ((1 : ℝ) ⊗ₜ[ℤ] ν)

omit [Mono i.hom.hom.left] in
theorem inner_rootVectorIn_genericPoint (χ : characterLattice T) :
    ⟪rootVectorIn eV χ, genericPoint ν eV⟫ = (latticePairing T χ ν : ℝ) := by
  rw [inner_rootVectorIn, genericPoint, eV.symm_apply_apply, eval_tmul, one_mul]

omit [Mono i.hom.hom.left] in
include hν in
/-- No root vanishes at the generic point. -/
theorem inner_genericPoint_ne_zero {R : Finset E}
    (hR : (R : Set E) = rootVectorIn eV '' relativeRoots i) :
    ∀ x ∈ R, ⟪x, genericPoint ν eV⟫ ≠ 0 := by
  intro x hx
  rw [← Finset.mem_coe, hR] at hx
  obtain ⟨α, hα, rfl⟩ := hx
  rw [inner_rootVectorIn_genericPoint]
  exact_mod_cast hν α hα

omit [Mono i.hom.hom.left] in
/-- The roots positive at the generic point are the Riesz vectors of the positive relative
roots. -/
theorem coe_posSet_genericPoint {R : Finset E}
    (hR : (R : Set E) = rootVectorIn eV '' relativeRoots i) :
    (posSet R (genericPoint ν eV) : Set E) = rootVectorIn eV '' positiveRelativeRoots i ν := by
  ext x
  rw [Finset.mem_coe, mem_posSet_iff, ← Finset.mem_coe, hR]
  constructor
  · rintro ⟨⟨α, hα, rfl⟩, hpos⟩
    rw [inner_rootVectorIn_genericPoint] at hpos
    exact ⟨α, ⟨hα, by exact_mod_cast hpos⟩, rfl⟩
  · rintro ⟨α, ⟨hα, hpos⟩, rfl⟩
    refine ⟨⟨α, hα, rfl⟩, ?_⟩
    rw [inner_rootVectorIn_genericPoint]
    exact_mod_cast hpos

omit [Mono i.hom.hom.left] in
include hi in
/-- The indecomposable roots positive at the generic point are the Riesz vectors of the simple
relative roots. -/
theorem coe_positiveSimpleRoots_genericPoint {R : Finset E}
    (hR : (R : Set E) = rootVectorIn eV '' relativeRoots i) :
    (positiveSimpleRoots R (genericPoint ν eV) : Set E) =
      rootVectorIn eV '' simpleRelativeRoots i ν := by
  have hT := hi.isSplitSubtorus.1
  have hP : ∀ y : E, y ∈ posSet R (genericPoint ν eV) ↔
      y ∈ rootVectorIn eV '' positiveRelativeRoots i ν := fun y => by
    rw [← Finset.mem_coe, coe_posSet_genericPoint i ν eV hR]
  ext x
  simp only [Finset.mem_coe, positiveSimpleRoots, Finset.mem_filter, hP]
  constructor
  · rintro ⟨⟨α, hα, rfl⟩, hns⟩
    refine ⟨α, ⟨hα, ?_⟩, rfl⟩
    rintro ⟨β, hβ, c, hc, rfl⟩
    exact hns ⟨_, ⟨β, hβ, rfl⟩, _, ⟨c, hc, rfl⟩, rootVectorIn_add eV β c⟩
  · rintro ⟨α, ⟨hα, hns⟩, rfl⟩
    refine ⟨⟨α, hα, rfl⟩, ?_⟩
    rintro ⟨_, ⟨β, hβ, rfl⟩, _, ⟨c, hc, rfl⟩, h⟩
    exact hns ⟨β, hβ, c, hc,
      rootVectorIn_injective hT eV (h.trans (rootVectorIn_add eV β c).symm)⟩

include hG hi hν in
/-- **The Coxeter model.** The relative Weyl group is finite and carries a Coxeter system
labelled by the simple relative roots such that, in `E`: the simple roots are positive at the
generic point, the simple reflection of `a` is the orthogonal reflection in `r_a`,
`ℓ(w s_a) > ℓ(w)` exactly when `w r_a` is positive at the generic point, and every
indecomposable positive root is some `r_a`. -/
theorem exists_weylIsometry_coxeterSystem {R : Finset E}
    (hR : (R : Set E) = rootVectorIn eV '' relativeRoots i) :
    Finite (relativeWeylGroup i) ∧
      ∃ (M : CoxeterMatrix (SimpleRoot i ν)) (cs : CoxeterSystem M (relativeWeylGroup i)),
        (∀ a : SimpleRoot i ν, rootVectorIn eV a.1 ∈ posSet R (genericPoint ν eV)) ∧
        (∀ (a : SimpleRoot i ν) (e : E), weylIsometry i eV hW (cs.simple a) e =
          e - (2 * ⟪rootVectorIn eV a.1, e⟫ /
            ⟪rootVectorIn eV a.1, rootVectorIn eV a.1⟫) • rootVectorIn eV a.1) ∧
        (∀ (w : relativeWeylGroup i) (a : SimpleRoot i ν),
          cs.length w < cs.length (w * cs.simple a) ↔
            weylIsometry i eV hW w (rootVectorIn eV a.1) ∈ posSet R (genericPoint ν eV)) ∧
        (∀ b ∈ positiveSimpleRoots R (genericPoint ν eV),
          ∃ a : SimpleRoot i ν, rootVectorIn eV a.1 = b) := by
  have hT := hi.isSplitSubtorus.1
  obtain ⟨hfin, -, M, cs, h1, -, h3, -, -⟩ := relativeWeylCoxeter F G hG T i hi ν hν
  refine ⟨hfin, M, cs, fun a => ?_, fun a e => ?_, fun w a => ?_, fun b hb => ?_⟩
  · rw [← Finset.mem_coe, coe_posSet_genericPoint i ν eV hR]
    exact ⟨a.1, simpleRelativeRoots_subset_positive i ν a.2, rfl⟩
  · obtain ⟨f, hf2, hf⟩ := h1 a
    exact weylIsometry_eq_reflection i eV hW hT _
      (ne_zero_of_mem_relativeRoots i (mem_relativeRoots_of_mem_simple i ν a.2)) f hf2 hf e
  · rw [h3, ← rootVectorIn_relativeWeylCharacterAction, ← Finset.mem_coe,
      coe_posSet_genericPoint i ν eV hR, (rootVectorIn_injective hT eV).mem_set_image]
    rfl
  · rw [← Finset.mem_coe, coe_positiveSimpleRoots_genericPoint i ν hi eV hR] at hb
    obtain ⟨α, hα, rfl⟩ := hb
    exact ⟨⟨α, hα⟩, rfl⟩

include hG hi hν hW in
/-- The restriction to `T` of a real character of `P_J` vanishes on the Riesz vectors of the
roots in `J`: `⟨y|_T, eV⁻¹ r_α⟩ = 0` for `α ∈ J`. -/
theorem pair_restrictToTorus_rootVectorIn (D : RelativeRootReflectionData i)
    {J : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν)
    (y : RealCharacterParameter F (Standard.parabolicScheme i ν J)) {α : characterLattice T}
    (hα : α ∈ J) :
    pair T (restrictToTorus F i ν J y) (eV.symm (rootVectorIn eV α)) = 0 := by
  have hαR : α ∈ relativeRoots i := mem_relativeRoots_of_mem_simple i ν (hJ hα)
  obtain ⟨-, hrange, -⟩ := parabolicSpacesComparison F G hG T i hi ν hν D J hJ
  have hy : restrictToTorus F i ν J y ∈ corootAnnihilator i D J := by
    rw [← hrange]
    exact LinearMap.mem_range_self _ y
  have hc := (mem_corootAnnihilator i D J _).mp hy ⟨α, hαR⟩ hα
  have hcor := eV_corootVector i hi eV hW D hαR
  have hr0 : rootVectorIn eV α ≠ 0 := by
    rw [Ne, rootVectorIn_eq_zero_iff hi.isSplitSubtorus.1]
    exact ne_zero_of_mem_relativeRoots i hαR
  have hn : ‖rootVectorIn eV α‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hr0)
  have hsymm : eV.symm (rootVectorIn eV α) =
      (‖rootVectorIn eV α‖ ^ 2 / 2) • corootVector D α := by
    apply eV.injective
    rw [eV.apply_symm_apply, map_smul, hcor, smul_smul, div_mul_div_comm, mul_comm 2,
      div_self (mul_ne_zero hn two_ne_zero), one_smul]
  rw [hsymm, map_smul, smul_eq_mul, corootVector, dite_eq_left hαR]
  change _ * pair T _ ((1 : ℝ) ⊗ₜ[ℤ] D.coroot ⟨α, hαR⟩) = 0
  rw [hc, mul_zero]

omit [Mono i.hom.hom.left] [FiniteDimensional ℝ E] in
include hG hi hν in
/-- Points of `𝔞_J = standardChamberSpace eV J` are determined by their pairings with the
restrictions to `T` of the real characters of `P_J`. -/
theorem eq_of_forall_pair_restrictToTorus_eq {J : Set (characterLattice T)}
    (hJ : J ⊆ simpleRelativeRoots i ν) {x x' : E} (hx : x ∈ standardChamberSpace eV J)
    (hx' : x' ∈ standardChamberSpace eV J)
    (h : ∀ y, pair T (restrictToTorus F i ν J y) (eV.symm x) =
      pair T (restrictToTorus F i ν J y) (eV.symm x')) : x = x' := by
  obtain ⟨D, -⟩ := relativeRootReflectionExistence F G hG T i hi
  obtain ⟨-, -, -, -, hbij⟩ := parabolicSpacesComparison F G hG T i hi ν hν D J hJ
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨v', hv', rfl⟩ := Submodule.mem_map.mp hx'
  have hvv : (⟨v, hv⟩ : rootAnnihilator T J) = ⟨v', hv'⟩ := by
    apply hbij.1
    rw [LinearMap.domRestrict_apply, LinearMap.domRestrict_apply]
    refine DFunLike.ext _ _ fun χ => ?_
    rw [toCharacterDual_apply, toCharacterDual_apply]
    simpa using h ((1 : ℝ) ⊗ₜ[ℤ] χ)
  rw [show v = v' from congrArg Subtype.val hvv]

end Standard

end Langlands.Global
